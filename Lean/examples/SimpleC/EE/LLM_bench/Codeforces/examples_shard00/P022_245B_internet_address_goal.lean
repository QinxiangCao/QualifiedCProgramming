import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.stddef_h_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib
import SimpleC.stdlib.string_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.stddef_h_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P022_245B_internet_address_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (retval : Int) ,
forall (PreH1 : ((Znth (0 : Int) ( SimpleC.stdlib.string_lib.c_string  (plain)) (0 : Int)) = 104)) (PreH2 : (retval = ( SimpleC.stdlib.string_lib.string_length  (plain)))) (PreH3 : (1 <= ((@Zlength Int) (plain)))) (PreH4 : (((@Zlength Int) (plain)) <= 50)) (PreH5 : (Pre plain)) (PreH6 : ( SimpleC.stdlib.string_lib.valid_string  plain)) (PreH7 : (( SimpleC.stdlib.string_lib.string_length  (plain)) = ((@Zlength Int) (plain)))) (PreH8 : (( SimpleC.stdlib.string_lib.string_length  (plain)) < INT_MAX)) ,
  ((( &( "k" ) )) # Int |->_)
  ** ((( &( "ru" ) )) # Int |-> ((-1)))
  ** ((( &( "p" ) )) # Int |-> (4))
  ** ( SimpleC.stdlib.string_lib.store_string  s plain)
  ** ((( &( "n" ) )) # Int |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.undef_full out 72)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (retval : Int) ,
forall (PreH1 : ((Znth (0 : Int) ( SimpleC.stdlib.string_lib.c_string  (plain)) (0 : Int)) ≠ 104)) (PreH2 : (retval = ( SimpleC.stdlib.string_lib.string_length  (plain)))) (PreH3 : (1 <= ((@Zlength Int) (plain)))) (PreH4 : (((@Zlength Int) (plain)) <= 50)) (PreH5 : (Pre plain)) (PreH6 : ( SimpleC.stdlib.string_lib.valid_string  plain)) (PreH7 : (( SimpleC.stdlib.string_lib.string_length  (plain)) = ((@Zlength Int) (plain)))) (PreH8 : (( SimpleC.stdlib.string_lib.string_length  (plain)) < INT_MAX)) ,
  ((( &( "k" ) )) # Int |->_)
  ** ((( &( "ru" ) )) # Int |-> ((-1)))
  ** ((( &( "p" ) )) # Int |-> (3))
  ** ( SimpleC.stdlib.string_lib.store_string  s plain)
  ** ((( &( "n" ) )) # Int |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.undef_full out 72)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (retval : Int) ,
forall (PreH1 : ((Znth (0 : Int) ( SimpleC.stdlib.string_lib.c_string  (plain)) (0 : Int)) = 104)) (PreH2 : (retval = ( SimpleC.stdlib.string_lib.string_length  (plain)))) (PreH3 : (1 <= ((@Zlength Int) (plain)))) (PreH4 : (((@Zlength Int) (plain)) <= 50)) (PreH5 : (Pre plain)) (PreH6 : ( SimpleC.stdlib.string_lib.valid_string  plain)) (PreH7 : (( SimpleC.stdlib.string_lib.string_length  (plain)) = ((@Zlength Int) (plain)))) (PreH8 : (( SimpleC.stdlib.string_lib.string_length  (plain)) < INT_MAX)) ,
  ((( &( "ru" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |-> (4))
  ** ( SimpleC.stdlib.string_lib.store_string  s plain)
  ** ((( &( "n" ) )) # Int |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.undef_full out 72)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (retval : Int) ,
forall (PreH1 : ((Znth (0 : Int) ( SimpleC.stdlib.string_lib.c_string  (plain)) (0 : Int)) = 104)) (PreH2 : (retval = ( SimpleC.stdlib.string_lib.string_length  (plain)))) (PreH3 : (1 <= ((@Zlength Int) (plain)))) (PreH4 : (((@Zlength Int) (plain)) <= 50)) (PreH5 : (Pre plain)) (PreH6 : ( SimpleC.stdlib.string_lib.valid_string  plain)) (PreH7 : (( SimpleC.stdlib.string_lib.string_length  (plain)) = ((@Zlength Int) (plain)))) (PreH8 : (( SimpleC.stdlib.string_lib.string_length  (plain)) < INT_MAX)) ,
  ((( &( "ru" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |-> (4))
  ** ( SimpleC.stdlib.string_lib.store_string  s plain)
  ** ((( &( "n" ) )) # Int |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.undef_full out 72)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (retval : Int) ,
forall (PreH1 : ((Znth (0 : Int) ( SimpleC.stdlib.string_lib.c_string  (plain)) (0 : Int)) ≠ 104)) (PreH2 : (retval = ( SimpleC.stdlib.string_lib.string_length  (plain)))) (PreH3 : (1 <= ((@Zlength Int) (plain)))) (PreH4 : (((@Zlength Int) (plain)) <= 50)) (PreH5 : (Pre plain)) (PreH6 : ( SimpleC.stdlib.string_lib.valid_string  plain)) (PreH7 : (( SimpleC.stdlib.string_lib.string_length  (plain)) = ((@Zlength Int) (plain)))) (PreH8 : (( SimpleC.stdlib.string_lib.string_length  (plain)) < INT_MAX)) ,
  ((( &( "ru" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |-> (3))
  ** ( SimpleC.stdlib.string_lib.store_string  s plain)
  ** ((( &( "n" ) )) # Int |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.undef_full out 72)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (retval : Int) ,
forall (PreH1 : ((Znth (0 : Int) ( SimpleC.stdlib.string_lib.c_string  (plain)) (0 : Int)) ≠ 104)) (PreH2 : (retval = ( SimpleC.stdlib.string_lib.string_length  (plain)))) (PreH3 : (1 <= ((@Zlength Int) (plain)))) (PreH4 : (((@Zlength Int) (plain)) <= 50)) (PreH5 : (Pre plain)) (PreH6 : ( SimpleC.stdlib.string_lib.valid_string  plain)) (PreH7 : (( SimpleC.stdlib.string_lib.string_length  (plain)) = ((@Zlength Int) (plain)))) (PreH8 : (( SimpleC.stdlib.string_lib.string_length  (plain)) < INT_MAX)) ,
  ((( &( "ru" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |-> (3))
  ** ( SimpleC.stdlib.string_lib.store_string  s plain)
  ** ((( &( "n" ) )) # Int |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.undef_full out 72)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (retval : Int) ,
forall (PreH1 : (retval = ( SimpleC.stdlib.string_lib.string_length  (plain)))) (PreH2 : (1 <= ((@Zlength Int) (plain)))) (PreH3 : (((@Zlength Int) (plain)) <= 50)) (PreH4 : (Pre plain)) (PreH5 : ( SimpleC.stdlib.string_lib.valid_string  plain)) (PreH6 : (( SimpleC.stdlib.string_lib.string_length  (plain)) = ((@Zlength Int) (plain)))) (PreH7 : (( SimpleC.stdlib.string_lib.string_length  (plain)) < INT_MAX)) ,
  ((( &( "p" ) )) # Int |->_)
  ** ( SimpleC.stdlib.string_lib.store_string  s plain)
  ** ((( &( "n" ) )) # Int |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.undef_full out 72)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (retval : Int) ,
forall (PreH1 : (retval = ( SimpleC.stdlib.string_lib.string_length  (plain)))) (PreH2 : (1 <= ((@Zlength Int) (plain)))) (PreH3 : (((@Zlength Int) (plain)) <= 50)) (PreH4 : (Pre plain)) (PreH5 : ( SimpleC.stdlib.string_lib.valid_string  plain)) (PreH6 : (( SimpleC.stdlib.string_lib.string_length  (plain)) = ((@Zlength Int) (plain)))) (PreH7 : (( SimpleC.stdlib.string_lib.string_length  (plain)) < INT_MAX)) ,
  ((( &( "p" ) )) # Int |->_)
  ** ( SimpleC.stdlib.string_lib.store_string  s plain)
  ** ((( &( "n" ) )) # Int |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.undef_full out 72)
|--
  “ (104 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 104) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (retval : Int) ,
forall (PreH1 : ((Znth (0 : Int) ( SimpleC.stdlib.string_lib.c_string  (plain)) (0 : Int)) = 104)) (PreH2 : (retval = ( SimpleC.stdlib.string_lib.string_length  (plain)))) (PreH3 : (1 <= ((@Zlength Int) (plain)))) (PreH4 : (((@Zlength Int) (plain)) <= 50)) (PreH5 : (Pre plain)) (PreH6 : ( SimpleC.stdlib.string_lib.valid_string  plain)) (PreH7 : (( SimpleC.stdlib.string_lib.string_length  (plain)) = ((@Zlength Int) (plain)))) (PreH8 : (( SimpleC.stdlib.string_lib.string_length  (plain)) < INT_MAX)) ,
  ((( &( "p" ) )) # Int |->_)
  ** ( SimpleC.stdlib.string_lib.store_string  s plain)
  ** ((( &( "n" ) )) # Int |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.undef_full out 72)
|--
  “ (4 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 4) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (retval : Int) ,
forall (PreH1 : ((Znth (0 : Int) ( SimpleC.stdlib.string_lib.c_string  (plain)) (0 : Int)) ≠ 104)) (PreH2 : (retval = ( SimpleC.stdlib.string_lib.string_length  (plain)))) (PreH3 : (1 <= ((@Zlength Int) (plain)))) (PreH4 : (((@Zlength Int) (plain)) <= 50)) (PreH5 : (Pre plain)) (PreH6 : ( SimpleC.stdlib.string_lib.valid_string  plain)) (PreH7 : (( SimpleC.stdlib.string_lib.string_length  (plain)) = ((@Zlength Int) (plain)))) (PreH8 : (( SimpleC.stdlib.string_lib.string_length  (plain)) < INT_MAX)) ,
  ((( &( "p" ) )) # Int |->_)
  ** ( SimpleC.stdlib.string_lib.store_string  s plain)
  ** ((( &( "n" ) )) # Int |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.undef_full out 72)
|--
  “ (3 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 3) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (retval : Int) ,
forall (PreH1 : ((Znth (0 : Int) ( SimpleC.stdlib.string_lib.c_string  (plain)) (0 : Int)) = 104)) (PreH2 : (retval = ( SimpleC.stdlib.string_lib.string_length  (plain)))) (PreH3 : (1 <= ((@Zlength Int) (plain)))) (PreH4 : (((@Zlength Int) (plain)) <= 50)) (PreH5 : (Pre plain)) (PreH6 : ( SimpleC.stdlib.string_lib.valid_string  plain)) (PreH7 : (( SimpleC.stdlib.string_lib.string_length  (plain)) = ((@Zlength Int) (plain)))) (PreH8 : (( SimpleC.stdlib.string_lib.string_length  (plain)) < INT_MAX)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "k" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ru" ) )) # Int |-> ((-1)))
  ** ((( &( "p" ) )) # Int |-> (4))
  ** ( SimpleC.stdlib.string_lib.store_string  s plain)
  ** ((( &( "n" ) )) # Int |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.undef_full out 72)
|--
  “ ((4 + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (4 + 1)) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (retval : Int) ,
forall (PreH1 : ((Znth (0 : Int) ( SimpleC.stdlib.string_lib.c_string  (plain)) (0 : Int)) = 104)) (PreH2 : (retval = ( SimpleC.stdlib.string_lib.string_length  (plain)))) (PreH3 : (1 <= ((@Zlength Int) (plain)))) (PreH4 : (((@Zlength Int) (plain)) <= 50)) (PreH5 : (Pre plain)) (PreH6 : ( SimpleC.stdlib.string_lib.valid_string  plain)) (PreH7 : (( SimpleC.stdlib.string_lib.string_length  (plain)) = ((@Zlength Int) (plain)))) (PreH8 : (( SimpleC.stdlib.string_lib.string_length  (plain)) < INT_MAX)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "k" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ru" ) )) # Int |-> ((-1)))
  ** ((( &( "p" ) )) # Int |-> (4))
  ** ( SimpleC.stdlib.string_lib.store_string  s plain)
  ** ((( &( "n" ) )) # Int |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.undef_full out 72)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (retval : Int) ,
forall (PreH1 : ((Znth (0 : Int) ( SimpleC.stdlib.string_lib.c_string  (plain)) (0 : Int)) ≠ 104)) (PreH2 : (retval = ( SimpleC.stdlib.string_lib.string_length  (plain)))) (PreH3 : (1 <= ((@Zlength Int) (plain)))) (PreH4 : (((@Zlength Int) (plain)) <= 50)) (PreH5 : (Pre plain)) (PreH6 : ( SimpleC.stdlib.string_lib.valid_string  plain)) (PreH7 : (( SimpleC.stdlib.string_lib.string_length  (plain)) = ((@Zlength Int) (plain)))) (PreH8 : (( SimpleC.stdlib.string_lib.string_length  (plain)) < INT_MAX)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "k" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ru" ) )) # Int |-> ((-1)))
  ** ((( &( "p" ) )) # Int |-> (3))
  ** ( SimpleC.stdlib.string_lib.store_string  s plain)
  ** ((( &( "n" ) )) # Int |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.undef_full out 72)
|--
  “ ((3 + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (3 + 1)) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (retval : Int) ,
forall (PreH1 : ((Znth (0 : Int) ( SimpleC.stdlib.string_lib.c_string  (plain)) (0 : Int)) ≠ 104)) (PreH2 : (retval = ( SimpleC.stdlib.string_lib.string_length  (plain)))) (PreH3 : (1 <= ((@Zlength Int) (plain)))) (PreH4 : (((@Zlength Int) (plain)) <= 50)) (PreH5 : (Pre plain)) (PreH6 : ( SimpleC.stdlib.string_lib.valid_string  plain)) (PreH7 : (( SimpleC.stdlib.string_lib.string_length  (plain)) = ((@Zlength Int) (plain)))) (PreH8 : (( SimpleC.stdlib.string_lib.string_length  (plain)) < INT_MAX)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "k" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ru" ) )) # Int |-> ((-1)))
  ** ((( &( "p" ) )) # Int |-> (3))
  ** ( SimpleC.stdlib.string_lib.store_string  s plain)
  ** ((( &( "n" ) )) # Int |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.undef_full out 72)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 4)) (PreH6 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH7 : ((p + 1) <= i)) (PreH8 : (i <= marker)) (PreH9 : ((marker + 1) < n)) (PreH10 : ((Znth marker plain (0 : Int)) = 114)) (PreH11 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH12 : (ru = (-1))) (PreH13 : (k = (0 : Int))) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 3)) (PreH6 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH7 : ((p + 1) <= i)) (PreH8 : (i <= marker)) (PreH9 : ((marker + 1) < n)) (PreH10 : ((Znth marker plain (0 : Int)) = 114)) (PreH11 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH12 : (ru = (-1))) (PreH13 : (k = (0 : Int))) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 3)) (PreH6 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH7 : ((p + 1) <= i)) (PreH8 : (i <= marker)) (PreH9 : ((marker + 1) < n)) (PreH10 : ((Znth marker plain (0 : Int)) = 114)) (PreH11 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH12 : (ru = (-1))) (PreH13 : (k = (0 : Int))) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 4)) (PreH6 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH7 : ((p + 1) <= i)) (PreH8 : (i <= marker)) (PreH9 : ((marker + 1) < n)) (PreH10 : ((Znth marker plain (0 : Int)) = 114)) (PreH11 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH12 : (ru = (-1))) (PreH13 : (k = (0 : Int))) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((i + 1) >= n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= i)) (PreH9 : (i <= marker)) (PreH10 : ((marker + 1) < n)) (PreH11 : ((Znth marker plain (0 : Int)) = 114)) (PreH12 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH13 : (ru = (-1))) (PreH14 : (k = (0 : Int))) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
|--
  “ False ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((i + 1) >= n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= i)) (PreH9 : (i <= marker)) (PreH10 : ((marker + 1) < n)) (PreH11 : ((Znth marker plain (0 : Int)) = 114)) (PreH12 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH13 : (ru = (-1))) (PreH14 : (k = (0 : Int))) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
|--
  “ False ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= i)) (PreH9 : (i <= marker)) (PreH10 : ((marker + 1) < n)) (PreH11 : ((Znth marker plain (0 : Int)) = 114)) (PreH12 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH13 : (ru = (-1))) (PreH14 : (k = (0 : Int))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.undef_full out 72)
|--
  “ (114 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 114) ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= i)) (PreH9 : (i <= marker)) (PreH10 : ((marker + 1) < n)) (PreH11 : ((Znth marker plain (0 : Int)) = 114)) (PreH12 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH13 : (ru = (-1))) (PreH14 : (k = (0 : Int))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.undef_full out 72)
|--
  “ (114 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 114) ”

noncomputable def solver_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 114)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength Int) (plain)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (Pre plain)) (PreH7 : (p = 3)) (PreH8 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH9 : ((p + 1) <= i)) (PreH10 : (i <= marker)) (PreH11 : ((marker + 1) < n)) (PreH12 : ((Znth marker plain (0 : Int)) = 114)) (PreH13 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH14 : (ru = (-1))) (PreH15 : (k = (0 : Int))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.undef_full out 72)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 114)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength Int) (plain)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (Pre plain)) (PreH7 : (p = 4)) (PreH8 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH9 : ((p + 1) <= i)) (PreH10 : (i <= marker)) (PreH11 : ((marker + 1) < n)) (PreH12 : ((Znth marker plain (0 : Int)) = 114)) (PreH13 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH14 : (ru = (-1))) (PreH15 : (k = (0 : Int))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.undef_full out 72)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 114)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength Int) (plain)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (Pre plain)) (PreH7 : (p = 4)) (PreH8 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH9 : ((p + 1) <= i)) (PreH10 : (i <= marker)) (PreH11 : ((marker + 1) < n)) (PreH12 : ((Znth marker plain (0 : Int)) = 114)) (PreH13 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH14 : (ru = (-1))) (PreH15 : (k = (0 : Int))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.undef_full out 72)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 114)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength Int) (plain)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (Pre plain)) (PreH7 : (p = 3)) (PreH8 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH9 : ((p + 1) <= i)) (PreH10 : (i <= marker)) (PreH11 : ((marker + 1) < n)) (PreH12 : ((Znth marker plain (0 : Int)) = 114)) (PreH13 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH14 : (ru = (-1))) (PreH15 : (k = (0 : Int))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.undef_full out 72)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 114)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength Int) (plain)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (Pre plain)) (PreH7 : (p = 4)) (PreH8 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH9 : ((p + 1) <= i)) (PreH10 : (i <= marker)) (PreH11 : ((marker + 1) < n)) (PreH12 : ((Znth marker plain (0 : Int)) = 114)) (PreH13 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH14 : (ru = (-1))) (PreH15 : (k = (0 : Int))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.undef_full out 72)
|--
  “ (117 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 117) ”

noncomputable def solver_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 114)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength Int) (plain)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (Pre plain)) (PreH7 : (p = 3)) (PreH8 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH9 : ((p + 1) <= i)) (PreH10 : (i <= marker)) (PreH11 : ((marker + 1) < n)) (PreH12 : ((Znth marker plain (0 : Int)) = 114)) (PreH13 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH14 : (ru = (-1))) (PreH15 : (k = (0 : Int))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.undef_full out 72)
|--
  “ (117 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 117) ”

noncomputable def solver_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 114)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength Int) (plain)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (Pre plain)) (PreH7 : (p = 4)) (PreH8 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH9 : ((p + 1) <= i)) (PreH10 : (i <= marker)) (PreH11 : ((marker + 1) < n)) (PreH12 : ((Znth marker plain (0 : Int)) = 114)) (PreH13 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH14 : (ru = (-1))) (PreH15 : (k = (0 : Int))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.undef_full out 72)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 114)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength Int) (plain)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (Pre plain)) (PreH7 : (p = 4)) (PreH8 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH9 : ((p + 1) <= i)) (PreH10 : (i <= marker)) (PreH11 : ((marker + 1) < n)) (PreH12 : ((Znth marker plain (0 : Int)) = 114)) (PreH13 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH14 : (ru = (-1))) (PreH15 : (k = (0 : Int))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.undef_full out 72)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 114)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength Int) (plain)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (Pre plain)) (PreH7 : (p = 3)) (PreH8 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH9 : ((p + 1) <= i)) (PreH10 : (i <= marker)) (PreH11 : ((marker + 1) < n)) (PreH12 : ((Znth marker plain (0 : Int)) = 114)) (PreH13 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH14 : (ru = (-1))) (PreH15 : (k = (0 : Int))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.undef_full out 72)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 114)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength Int) (plain)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (Pre plain)) (PreH7 : (p = 3)) (PreH8 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH9 : ((p + 1) <= i)) (PreH10 : (i <= marker)) (PreH11 : ((marker + 1) < n)) (PreH12 : ((Znth marker plain (0 : Int)) = 114)) (PreH13 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH14 : (ru = (-1))) (PreH15 : (k = (0 : Int))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.undef_full out 72)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth (i + 1) (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 117)) (PreH2 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 114)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength Int) (plain)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (Pre plain)) (PreH8 : (p = 3)) (PreH9 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH10 : ((p + 1) <= i)) (PreH11 : (i <= marker)) (PreH12 : ((marker + 1) < n)) (PreH13 : ((Znth marker plain (0 : Int)) = 114)) (PreH14 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH15 : (ru = (-1))) (PreH16 : (k = (0 : Int))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.undef_full out 72)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth (i + 1) (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 117)) (PreH2 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 114)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength Int) (plain)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (Pre plain)) (PreH8 : (p = 3)) (PreH9 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH10 : ((p + 1) <= i)) (PreH11 : (i <= marker)) (PreH12 : ((marker + 1) < n)) (PreH13 : ((Znth marker plain (0 : Int)) = 114)) (PreH14 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH15 : (ru = (-1))) (PreH16 : (k = (0 : Int))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.undef_full out 72)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth (i + 1) (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 117)) (PreH2 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 114)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength Int) (plain)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (Pre plain)) (PreH8 : (p = 4)) (PreH9 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH10 : ((p + 1) <= i)) (PreH11 : (i <= marker)) (PreH12 : ((marker + 1) < n)) (PreH13 : ((Znth marker plain (0 : Int)) = 114)) (PreH14 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH15 : (ru = (-1))) (PreH16 : (k = (0 : Int))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.undef_full out 72)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth (i + 1) (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 117)) (PreH2 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 114)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength Int) (plain)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (Pre plain)) (PreH8 : (p = 4)) (PreH9 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH10 : ((p + 1) <= i)) (PreH11 : (i <= marker)) (PreH12 : ((marker + 1) < n)) (PreH13 : ((Znth marker plain (0 : Int)) = 114)) (PreH14 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH15 : (ru = (-1))) (PreH16 : (k = (0 : Int))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.undef_full out 72)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 3)) (PreH6 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH7 : ((p + 1) <= ru)) (PreH8 : ((ru + 1) < n)) (PreH9 : ((Znth ru plain (0 : Int)) = 114)) (PreH10 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH11 : (k = (0 : Int))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 4)) (PreH6 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH7 : ((p + 1) <= ru)) (PreH8 : ((ru + 1) < n)) (PreH9 : ((Znth ru plain (0 : Int)) = 114)) (PreH10 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH11 : (k = (0 : Int))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) (k + 1) (((@sublist Int) ((0 : Int)) (i) (plain)) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def solver_safety_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) (k + 1) (((@sublist Int) ((0 : Int)) (i) (plain)) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_41 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) (k + 1) (((@sublist Int) ((0 : Int)) (i) (plain)) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def solver_safety_wit_42 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) (k + 1) (((@sublist Int) ((0 : Int)) (i) (plain)) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_43 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) (k + 1) (((@sublist Int) ((0 : Int)) (i) (plain)) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_44 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) (k + 1) (((@sublist Int) ((0 : Int)) (i) (plain)) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_45 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) (k + 1) (((@sublist Int) ((0 : Int)) (i) (plain)) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_46 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) (k + 1) (((@sublist Int) ((0 : Int)) (i) (plain)) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_47 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k ((@sublist Int) ((0 : Int)) (i) (plain)))
  ** (charArray.undef_seg out k 72)
|--
  “ (58 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 58) ”

noncomputable def solver_safety_wit_48 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k ((@sublist Int) ((0 : Int)) (i) (plain)))
  ** (charArray.undef_seg out k 72)
|--
  “ (58 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 58) ”

noncomputable def solver_safety_wit_49 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) (k + 1) (((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def solver_safety_wit_50 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) (k + 1) (((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_51 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) (k + 1) (((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def solver_safety_wit_52 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) (k + 1) (((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_53 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) (k + 1) (((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (47 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 47) ”

noncomputable def solver_safety_wit_54 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) (k + 1) (((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (47 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 47) ”

noncomputable def solver_safety_wit_55 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) ((k + 1) + 1) ((((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))))
  ** (charArray.undef_seg out ((k + 1) + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (((k + 1) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((k + 1) + 1)) ”

noncomputable def solver_safety_wit_56 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) ((k + 1) + 1) ((((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))))
  ** (charArray.undef_seg out ((k + 1) + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_57 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) ((k + 1) + 1) ((((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))))
  ** (charArray.undef_seg out ((k + 1) + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (((k + 1) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((k + 1) + 1)) ”

noncomputable def solver_safety_wit_58 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) ((k + 1) + 1) ((((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))))
  ** (charArray.undef_seg out ((k + 1) + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_59 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) ((k + 1) + 1) ((((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))))
  ** (charArray.undef_seg out ((k + 1) + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (((k + 1) + 1)))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (47 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 47) ”

noncomputable def solver_safety_wit_60 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) ((k + 1) + 1) ((((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))))
  ** (charArray.undef_seg out ((k + 1) + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (((k + 1) + 1)))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (47 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 47) ”

noncomputable def solver_safety_wit_61 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) (((k + 1) + 1) + 1) (((((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))))
  ** (charArray.undef_seg out (((k + 1) + 1) + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (((k + 1) + 1)))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((((k + 1) + 1) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((k + 1) + 1) + 1)) ”

noncomputable def solver_safety_wit_62 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) (((k + 1) + 1) + 1) (((((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))))
  ** (charArray.undef_seg out (((k + 1) + 1) + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (((k + 1) + 1)))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_63 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) (((k + 1) + 1) + 1) (((((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))))
  ** (charArray.undef_seg out (((k + 1) + 1) + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (((k + 1) + 1)))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((((k + 1) + 1) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((k + 1) + 1) + 1)) ”

noncomputable def solver_safety_wit_64 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) (((k + 1) + 1) + 1) (((((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))))
  ** (charArray.undef_seg out (((k + 1) + 1) + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (((k + 1) + 1)))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_65 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def solver_safety_wit_66 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_67 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def solver_safety_wit_68 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_69 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_70 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_71 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_72 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_73 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))))
  ** (charArray.undef_seg out k 72)
|--
  “ (46 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 46) ”

noncomputable def solver_safety_wit_74 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))))
  ** (charArray.undef_seg out k 72)
|--
  “ (46 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 46) ”

noncomputable def solver_safety_wit_75 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ (46 :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def solver_safety_wit_76 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ (46 :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_77 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ (46 :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def solver_safety_wit_78 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ (46 :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_79 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ (46 :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (114 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 114) ”

noncomputable def solver_safety_wit_80 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ (46 :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (114 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 114) ”

noncomputable def solver_safety_wit_81 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) ((k + 1) + 1) (((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ (46 :: (@List.nil Int))) ++ (114 :: (@List.nil Int))))
  ** (charArray.undef_seg out ((k + 1) + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (((k + 1) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((k + 1) + 1)) ”

noncomputable def solver_safety_wit_82 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) ((k + 1) + 1) (((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ (46 :: (@List.nil Int))) ++ (114 :: (@List.nil Int))))
  ** (charArray.undef_seg out ((k + 1) + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_83 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) ((k + 1) + 1) (((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ (46 :: (@List.nil Int))) ++ (114 :: (@List.nil Int))))
  ** (charArray.undef_seg out ((k + 1) + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (((k + 1) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((k + 1) + 1)) ”

noncomputable def solver_safety_wit_84 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) ((k + 1) + 1) (((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ (46 :: (@List.nil Int))) ++ (114 :: (@List.nil Int))))
  ** (charArray.undef_seg out ((k + 1) + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_85 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) ((k + 1) + 1) (((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ (46 :: (@List.nil Int))) ++ (114 :: (@List.nil Int))))
  ** (charArray.undef_seg out ((k + 1) + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (((k + 1) + 1)))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (117 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 117) ”

noncomputable def solver_safety_wit_86 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) ((k + 1) + 1) (((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ (46 :: (@List.nil Int))) ++ (114 :: (@List.nil Int))))
  ** (charArray.undef_seg out ((k + 1) + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (((k + 1) + 1)))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (117 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 117) ”

noncomputable def solver_safety_wit_87 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) (((k + 1) + 1) + 1) ((((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ (46 :: (@List.nil Int))) ++ (114 :: (@List.nil Int))) ++ (117 :: (@List.nil Int))))
  ** (charArray.undef_seg out (((k + 1) + 1) + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (((k + 1) + 1)))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((((k + 1) + 1) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((k + 1) + 1) + 1)) ”

noncomputable def solver_safety_wit_88 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) (((k + 1) + 1) + 1) ((((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ (46 :: (@List.nil Int))) ++ (114 :: (@List.nil Int))) ++ (117 :: (@List.nil Int))))
  ** (charArray.undef_seg out (((k + 1) + 1) + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (((k + 1) + 1)))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_89 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) (((k + 1) + 1) + 1) ((((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ (46 :: (@List.nil Int))) ++ (114 :: (@List.nil Int))) ++ (117 :: (@List.nil Int))))
  ** (charArray.undef_seg out (((k + 1) + 1) + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (((k + 1) + 1)))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((((k + 1) + 1) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((k + 1) + 1) + 1)) ”

noncomputable def solver_safety_wit_90 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) (((k + 1) + 1) + 1) ((((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ (46 :: (@List.nil Int))) ++ (114 :: (@List.nil Int))) ++ (117 :: (@List.nil Int))))
  ** (charArray.undef_seg out (((k + 1) + 1) + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (((k + 1) + 1)))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_91 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 4)) (PreH6 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH7 : ((p + 1) <= ru)) (PreH8 : ((ru + 1) < n)) (PreH9 : ((Znth ru plain (0 : Int)) = 114)) (PreH10 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH11 : (k = (ru + 6))) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))))
  ** (charArray.undef_seg out k 72)
|--
  “ ((ru + 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (ru + 2)) ”

noncomputable def solver_safety_wit_92 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 3)) (PreH6 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH7 : ((p + 1) <= ru)) (PreH8 : ((ru + 1) < n)) (PreH9 : ((Znth ru plain (0 : Int)) = 114)) (PreH10 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH11 : (k = (ru + 6))) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))))
  ** (charArray.undef_seg out k 72)
|--
  “ ((ru + 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (ru + 2)) ”

noncomputable def solver_safety_wit_93 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 3)) (PreH6 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH7 : ((p + 1) <= ru)) (PreH8 : ((ru + 1) < n)) (PreH9 : ((Znth ru plain (0 : Int)) = 114)) (PreH10 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH11 : (k = (ru + 6))) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))))
  ** (charArray.undef_seg out k 72)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_94 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 4)) (PreH6 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH7 : ((p + 1) <= ru)) (PreH8 : ((ru + 1) < n)) (PreH9 : ((Znth ru plain (0 : Int)) = 114)) (PreH10 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH11 : (k = (ru + 6))) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))))
  ** (charArray.undef_seg out k 72)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_95 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((ru + 2) < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (k = (ru + 6))) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))))
  ** (charArray.undef_seg out k 72)
|--
  “ (47 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 47) ”

noncomputable def solver_safety_wit_96 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((ru + 2) < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (k = (ru + 6))) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))))
  ** (charArray.undef_seg out k 72)
|--
  “ (47 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 47) ”

noncomputable def solver_safety_wit_97 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((ru + 2) < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (k = (ru + 6))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))) ++ (47 :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def solver_safety_wit_98 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((ru + 2) < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (k = (ru + 6))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))) ++ (47 :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_99 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((ru + 2) < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (k = (ru + 6))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))) ++ (47 :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def solver_safety_wit_100 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((ru + 2) < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (k = (ru + 6))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))) ++ (47 :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_101 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((ru + 2) < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (k = (ru + 6))) ,
  ((( &( "i" ) )) # Int |->_)
  ** (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))) ++ (47 :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((ru + 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (ru + 2)) ”

noncomputable def solver_safety_wit_102 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((ru + 2) < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (k = (ru + 6))) ,
  ((( &( "i" ) )) # Int |->_)
  ** (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))) ++ (47 :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_103 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((ru + 2) < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (k = (ru + 6))) ,
  ((( &( "i" ) )) # Int |->_)
  ** (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))) ++ (47 :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((ru + 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (ru + 2)) ”

noncomputable def solver_safety_wit_104 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((ru + 2) < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (k = (ru + 6))) ,
  ((( &( "i" ) )) # Int |->_)
  ** (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))) ++ (47 :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_105 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 2) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((ru + 2) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain))))))) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def solver_safety_wit_106 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 2) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((ru + 2) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain))))))) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_107 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 2) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((ru + 2) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain))))))) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def solver_safety_wit_108 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 2) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((ru + 2) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain))))))) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_109 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 2) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((ru + 2) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain))))))) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_110 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 2) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((ru + 2) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain))))))) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_111 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 2) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((ru + 2) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain))))))) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_112 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 2) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((ru + 2) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain))))))) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_113 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (address : (List Int)) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 3)) (PreH6 : ((p + 1) <= ru)) (PreH7 : ((ru + 1) < n)) (PreH8 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain address)) (PreH9 : (k = ((@Zlength Int) (address)))) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k < 72)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k address)
  ** (charArray.undef_seg out k 72)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_114 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (address : (List Int)) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 4)) (PreH6 : ((p + 1) <= ru)) (PreH7 : ((ru + 1) < n)) (PreH8 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain address)) (PreH9 : (k = ((@Zlength Int) (address)))) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k < 72)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k address)
  ** (charArray.undef_seg out k 72)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (plain : (List Int)) (s : Int) (out : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (plain)))) (PreH2 : (((@Zlength Int) (plain)) <= 50)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (plain)))) -> ((97 <= (Znth i plain (0 : Int))) ∧ ((Znth i plain (0 : Int)) <= 122)))) (PreH4 : (Pre plain)) ,
  (charArray.full s (((@Zlength Int) (plain)) + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
|--
  “ (1 <= ((@Zlength Int) (plain))) ” &&
  “ (((@Zlength Int) (plain)) <= 50) ” &&
  “ (Pre plain) ” &&
  “ ( SimpleC.stdlib.string_lib.valid_string  plain) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (plain)) = ((@Zlength Int) (plain))) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (plain)) < INT_MAX) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s plain)
  ** (charArray.undef_full out 72)
) ∨
(
forall (plain : (List Int)) (s : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (plain)))) (PreH2 : (((@Zlength Int) (plain)) <= 50)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (plain)))) -> ((97 <= (Znth i plain (0 : Int))) ∧ ((Znth i plain (0 : Int)) <= 122)))) (PreH4 : (Pre plain)) ,
  (charArray.full s (((@Zlength Int) (plain)) + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (( SimpleC.stdlib.string_lib.string_length  (plain)) < INT_MAX) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (plain)) = ((@Zlength Int) (plain))) ” &&
  “ ( SimpleC.stdlib.string_lib.valid_string  plain) ”
  &&  (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (plain)) + 1) ( SimpleC.stdlib.string_lib.c_string  (plain)))
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (plain)))) (PreH2 : (((@Zlength Int) (plain)) <= 50)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (plain)))) -> ((97 <= (Znth i plain (0 : Int))) ∧ ((Znth i plain (0 : Int)) <= 122)))) (PreH4 : (Pre plain)) ,
  (charArray.full s (((@Zlength Int) (plain)) + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (( SimpleC.stdlib.string_lib.string_length  (plain)) < INT_MAX) ”

noncomputable def solver_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (plain)))) (PreH2 : (((@Zlength Int) (plain)) <= 50)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (plain)))) -> ((97 <= (Znth i plain (0 : Int))) ∧ ((Znth i plain (0 : Int)) <= 122)))) (PreH4 : (Pre plain)) ,
  (charArray.full s (((@Zlength Int) (plain)) + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (( SimpleC.stdlib.string_lib.string_length  (plain)) = ((@Zlength Int) (plain))) ”

noncomputable def solver_entail_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (plain)))) (PreH2 : (((@Zlength Int) (plain)) <= 50)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (plain)))) -> ((97 <= (Znth i plain (0 : Int))) ∧ ((Znth i plain (0 : Int)) <= 122)))) (PreH4 : (Pre plain)) ,
  (charArray.full s (((@Zlength Int) (plain)) + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ( SimpleC.stdlib.string_lib.valid_string  plain) ”

noncomputable def solver_entail_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (plain)))) (PreH2 : (((@Zlength Int) (plain)) <= 50)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (plain)))) -> ((97 <= (Znth i plain (0 : Int))) ∧ ((Znth i plain (0 : Int)) <= 122)))) (PreH4 : (Pre plain)) ,
  (charArray.full s (((@Zlength Int) (plain)) + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (plain)) + 1) ( SimpleC.stdlib.string_lib.c_string  (plain)))

noncomputable def solver_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (plain : (List Int)) (s : Int) (out : Int) (retval : Int) ,
forall (PreH1 : ((Znth (0 : Int) ( SimpleC.stdlib.string_lib.c_string  (plain)) (0 : Int)) = 104)) (PreH2 : (retval = ( SimpleC.stdlib.string_lib.string_length  (plain)))) (PreH3 : (1 <= ((@Zlength Int) (plain)))) (PreH4 : (((@Zlength Int) (plain)) <= 50)) (PreH5 : (Pre plain)) (PreH6 : ( SimpleC.stdlib.string_lib.valid_string  plain)) (PreH7 : (( SimpleC.stdlib.string_lib.string_length  (plain)) = ((@Zlength Int) (plain)))) (PreH8 : (( SimpleC.stdlib.string_lib.string_length  (plain)) < INT_MAX)) ,
  ( SimpleC.stdlib.string_lib.store_string  s plain)
  ** (charArray.undef_full out 72)
|--
  EX marker : Int,
  “ (retval = ((@Zlength Int) (plain))) ” &&
  “ (1 <= retval) ” &&
  “ (retval <= 50) ” &&
  “ (Pre plain) ” &&
  “ (4 = 4) ” &&
  “ (((@sublist Int) ((0 : Int)) (4) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((4 + 1) <= (4 + 1)) ” &&
  “ ((4 + 1) <= marker) ” &&
  “ ((marker + 1) < retval) ” &&
  “ ((Znth marker plain (0 : Int)) = 114) ” &&
  “ ((Znth (marker + 1) plain (0 : Int)) = 117) ” &&
  “ ((-1) = (-1)) ” &&
  “ ((0 : Int) = (0 : Int)) ”
  &&  (charArray.full s (retval + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
) ∨
(
forall (plain : (List Int)) (s : Int) (retval : Int) ,
forall (PreH1 : ((Znth (0 : Int) ( SimpleC.stdlib.string_lib.c_string  (plain)) (0 : Int)) = 104)) (PreH2 : (retval = ( SimpleC.stdlib.string_lib.string_length  (plain)))) (PreH3 : (1 <= ((@Zlength Int) (plain)))) (PreH4 : (((@Zlength Int) (plain)) <= 50)) (PreH5 : (Pre plain)) (PreH6 : ( SimpleC.stdlib.string_lib.valid_string  plain)) (PreH7 : (( SimpleC.stdlib.string_lib.string_length  (plain)) = ((@Zlength Int) (plain)))) (PreH8 : (( SimpleC.stdlib.string_lib.string_length  (plain)) < INT_MAX)) ,
  (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (plain)) + 1) ( SimpleC.stdlib.string_lib.c_string  (plain)))
|--
  EX marker : Int,
  “ (retval = ((@Zlength Int) (plain))) ” &&
  “ (1 <= retval) ” &&
  “ (retval <= 50) ” &&
  “ (Pre plain) ” &&
  “ (((@sublist Int) ((0 : Int)) (4) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((4 + 1) <= (4 + 1)) ” &&
  “ ((4 + 1) <= marker) ” &&
  “ ((marker + 1) < retval) ” &&
  “ ((Znth marker plain (0 : Int)) = 114) ” &&
  “ ((Znth (marker + 1) plain (0 : Int)) = 117) ”
  &&  (charArray.full s (retval + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
)

noncomputable def solver_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (plain : (List Int)) (s : Int) (out : Int) (retval : Int) ,
forall (PreH1 : ((Znth (0 : Int) ( SimpleC.stdlib.string_lib.c_string  (plain)) (0 : Int)) ≠ 104)) (PreH2 : (retval = ( SimpleC.stdlib.string_lib.string_length  (plain)))) (PreH3 : (1 <= ((@Zlength Int) (plain)))) (PreH4 : (((@Zlength Int) (plain)) <= 50)) (PreH5 : (Pre plain)) (PreH6 : ( SimpleC.stdlib.string_lib.valid_string  plain)) (PreH7 : (( SimpleC.stdlib.string_lib.string_length  (plain)) = ((@Zlength Int) (plain)))) (PreH8 : (( SimpleC.stdlib.string_lib.string_length  (plain)) < INT_MAX)) ,
  ( SimpleC.stdlib.string_lib.store_string  s plain)
  ** (charArray.undef_full out 72)
|--
  EX marker : Int,
  “ (retval = ((@Zlength Int) (plain))) ” &&
  “ (1 <= retval) ” &&
  “ (retval <= 50) ” &&
  “ (Pre plain) ” &&
  “ (3 = 3) ” &&
  “ (((@sublist Int) ((0 : Int)) (3) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((3 + 1) <= (3 + 1)) ” &&
  “ ((3 + 1) <= marker) ” &&
  “ ((marker + 1) < retval) ” &&
  “ ((Znth marker plain (0 : Int)) = 114) ” &&
  “ ((Znth (marker + 1) plain (0 : Int)) = 117) ” &&
  “ ((-1) = (-1)) ” &&
  “ ((0 : Int) = (0 : Int)) ”
  &&  (charArray.full s (retval + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
) ∨
(
forall (plain : (List Int)) (s : Int) (retval : Int) ,
forall (PreH1 : ((Znth (0 : Int) ( SimpleC.stdlib.string_lib.c_string  (plain)) (0 : Int)) ≠ 104)) (PreH2 : (retval = ( SimpleC.stdlib.string_lib.string_length  (plain)))) (PreH3 : (1 <= ((@Zlength Int) (plain)))) (PreH4 : (((@Zlength Int) (plain)) <= 50)) (PreH5 : (Pre plain)) (PreH6 : ( SimpleC.stdlib.string_lib.valid_string  plain)) (PreH7 : (( SimpleC.stdlib.string_lib.string_length  (plain)) = ((@Zlength Int) (plain)))) (PreH8 : (( SimpleC.stdlib.string_lib.string_length  (plain)) < INT_MAX)) ,
  (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (plain)) + 1) ( SimpleC.stdlib.string_lib.c_string  (plain)))
|--
  EX marker : Int,
  “ (retval = ((@Zlength Int) (plain))) ” &&
  “ (1 <= retval) ” &&
  “ (retval <= 50) ” &&
  “ (Pre plain) ” &&
  “ (((@sublist Int) ((0 : Int)) (3) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((3 + 1) <= (3 + 1)) ” &&
  “ ((3 + 1) <= marker) ” &&
  “ ((marker + 1) < retval) ” &&
  “ ((Znth marker plain (0 : Int)) = 114) ” &&
  “ ((Znth (marker + 1) plain (0 : Int)) = 117) ”
  &&  (charArray.full s (retval + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
)

noncomputable def solver_entail_wit_3_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth (i + 1) (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 117)) (PreH2 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 114)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength Int) (plain)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (Pre plain)) (PreH8 : (p = 3)) (PreH9 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH10 : ((p + 1) <= i)) (PreH11 : (i <= marker)) (PreH12 : ((marker + 1) < n)) (PreH13 : ((Znth marker plain (0 : Int)) = 114)) (PreH14 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH15 : (ru = (-1))) (PreH16 : (k = (0 : Int))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
|--
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((p + 1) <= i) ” &&
  “ ((i + 1) < n) ” &&
  “ ((Znth i plain (0 : Int)) = 114) ” &&
  “ ((Znth (i + 1) plain (0 : Int)) = 117) ” &&
  “ (k = (0 : Int)) ”
  &&  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
) ∨
(
forall (plain : (List Int)) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth (i + 1) (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 117)) (PreH2 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 114)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength Int) (plain)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (Pre plain)) (PreH8 : (p = 3)) (PreH9 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH10 : ((p + 1) <= i)) (PreH11 : (i <= marker)) (PreH12 : ((marker + 1) < n)) (PreH13 : ((Znth marker plain (0 : Int)) = 114)) (PreH14 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH15 : (ru = (-1))) (PreH16 : (k = (0 : Int))) ,
  TT && emp 
|--
  “ ((Znth (i + 1) plain (0 : Int)) = 117) ” &&
  “ ((Znth i plain (0 : Int)) = 114) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth (i + 1) (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 117)) (PreH2 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 114)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength Int) (plain)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (Pre plain)) (PreH8 : (p = 3)) (PreH9 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH10 : ((p + 1) <= i)) (PreH11 : (i <= marker)) (PreH12 : ((marker + 1) < n)) (PreH13 : ((Znth marker plain (0 : Int)) = 114)) (PreH14 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH15 : (ru = (-1))) (PreH16 : (k = (0 : Int))) ,
  ((Znth (i + 1) plain (0 : Int)) = 117)

noncomputable def solver_entail_wit_3_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth (i + 1) (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 117)) (PreH2 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 114)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength Int) (plain)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (Pre plain)) (PreH8 : (p = 3)) (PreH9 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH10 : ((p + 1) <= i)) (PreH11 : (i <= marker)) (PreH12 : ((marker + 1) < n)) (PreH13 : ((Znth marker plain (0 : Int)) = 114)) (PreH14 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH15 : (ru = (-1))) (PreH16 : (k = (0 : Int))) ,
  ((Znth i plain (0 : Int)) = 114)

noncomputable def solver_entail_wit_3_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth (i + 1) (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 117)) (PreH2 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 114)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength Int) (plain)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (Pre plain)) (PreH8 : (p = 4)) (PreH9 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH10 : ((p + 1) <= i)) (PreH11 : (i <= marker)) (PreH12 : ((marker + 1) < n)) (PreH13 : ((Znth marker plain (0 : Int)) = 114)) (PreH14 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH15 : (ru = (-1))) (PreH16 : (k = (0 : Int))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
|--
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((p + 1) <= i) ” &&
  “ ((i + 1) < n) ” &&
  “ ((Znth i plain (0 : Int)) = 114) ” &&
  “ ((Znth (i + 1) plain (0 : Int)) = 117) ” &&
  “ (k = (0 : Int)) ”
  &&  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
) ∨
(
forall (plain : (List Int)) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth (i + 1) (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 117)) (PreH2 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 114)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength Int) (plain)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (Pre plain)) (PreH8 : (p = 4)) (PreH9 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH10 : ((p + 1) <= i)) (PreH11 : (i <= marker)) (PreH12 : ((marker + 1) < n)) (PreH13 : ((Znth marker plain (0 : Int)) = 114)) (PreH14 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH15 : (ru = (-1))) (PreH16 : (k = (0 : Int))) ,
  TT && emp 
|--
  “ ((Znth (i + 1) plain (0 : Int)) = 117) ” &&
  “ ((Znth i plain (0 : Int)) = 114) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth (i + 1) (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 117)) (PreH2 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 114)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength Int) (plain)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (Pre plain)) (PreH8 : (p = 4)) (PreH9 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH10 : ((p + 1) <= i)) (PreH11 : (i <= marker)) (PreH12 : ((marker + 1) < n)) (PreH13 : ((Znth marker plain (0 : Int)) = 114)) (PreH14 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH15 : (ru = (-1))) (PreH16 : (k = (0 : Int))) ,
  ((Znth (i + 1) plain (0 : Int)) = 117)

noncomputable def solver_entail_wit_3_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth (i + 1) (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 117)) (PreH2 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 114)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength Int) (plain)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (Pre plain)) (PreH8 : (p = 4)) (PreH9 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH10 : ((p + 1) <= i)) (PreH11 : (i <= marker)) (PreH12 : ((marker + 1) < n)) (PreH13 : ((Znth marker plain (0 : Int)) = 114)) (PreH14 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH15 : (ru = (-1))) (PreH16 : (k = (0 : Int))) ,
  ((Znth i plain (0 : Int)) = 114)

noncomputable def solver_entail_wit_4_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 114)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength Int) (plain)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (Pre plain)) (PreH7 : (p = 4)) (PreH8 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH9 : ((p + 1) <= i)) (PreH10 : (i <= marker)) (PreH11 : ((marker + 1) < n)) (PreH12 : ((Znth marker plain (0 : Int)) = 114)) (PreH13 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH14 : (ru = (-1))) (PreH15 : (k = (0 : Int))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
|--
  EX marker_2 : Int,
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((p + 1) <= (i + 1)) ” &&
  “ ((i + 1) <= marker_2) ” &&
  “ ((marker_2 + 1) < n) ” &&
  “ ((Znth marker_2 plain (0 : Int)) = 114) ” &&
  “ ((Znth (marker_2 + 1) plain (0 : Int)) = 117) ” &&
  “ (ru = (-1)) ” &&
  “ (k = (0 : Int)) ”
  &&  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
) ∨
(
forall (plain : (List Int)) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 114)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength Int) (plain)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (Pre plain)) (PreH7 : (p = 4)) (PreH8 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH9 : ((p + 1) <= i)) (PreH10 : (i <= marker)) (PreH11 : ((marker + 1) < n)) (PreH12 : ((Znth marker plain (0 : Int)) = 114)) (PreH13 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH14 : (ru = (-1))) (PreH15 : (k = (0 : Int))) ,
  TT && emp 
|--
  EX marker_2 : Int,
  “ ((4 + 1) <= (i + 1)) ” &&
  “ ((i + 1) <= marker_2) ” &&
  “ ((marker_2 + 1) < ((@Zlength Int) (plain))) ” &&
  “ ((Znth marker_2 plain (0 : Int)) = 114) ” &&
  “ ((Znth (marker_2 + 1) plain (0 : Int)) = 117) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 114)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength Int) (plain)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (Pre plain)) (PreH7 : (p = 3)) (PreH8 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH9 : ((p + 1) <= i)) (PreH10 : (i <= marker)) (PreH11 : ((marker + 1) < n)) (PreH12 : ((Znth marker plain (0 : Int)) = 114)) (PreH13 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH14 : (ru = (-1))) (PreH15 : (k = (0 : Int))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
|--
  EX marker_2 : Int,
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((p + 1) <= (i + 1)) ” &&
  “ ((i + 1) <= marker_2) ” &&
  “ ((marker_2 + 1) < n) ” &&
  “ ((Znth marker_2 plain (0 : Int)) = 114) ” &&
  “ ((Znth (marker_2 + 1) plain (0 : Int)) = 117) ” &&
  “ (ru = (-1)) ” &&
  “ (k = (0 : Int)) ”
  &&  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
) ∨
(
forall (plain : (List Int)) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 114)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength Int) (plain)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (Pre plain)) (PreH7 : (p = 3)) (PreH8 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH9 : ((p + 1) <= i)) (PreH10 : (i <= marker)) (PreH11 : ((marker + 1) < n)) (PreH12 : ((Znth marker plain (0 : Int)) = 114)) (PreH13 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH14 : (ru = (-1))) (PreH15 : (k = (0 : Int))) ,
  TT && emp 
|--
  EX marker_2 : Int,
  “ ((3 + 1) <= (i + 1)) ” &&
  “ ((i + 1) <= marker_2) ” &&
  “ ((marker_2 + 1) < ((@Zlength Int) (plain))) ” &&
  “ ((Znth marker_2 plain (0 : Int)) = 114) ” &&
  “ ((Znth (marker_2 + 1) plain (0 : Int)) = 117) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth (i + 1) (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 117)) (PreH2 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 114)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength Int) (plain)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (Pre plain)) (PreH8 : (p = 3)) (PreH9 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH10 : ((p + 1) <= i)) (PreH11 : (i <= marker)) (PreH12 : ((marker + 1) < n)) (PreH13 : ((Znth marker plain (0 : Int)) = 114)) (PreH14 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH15 : (ru = (-1))) (PreH16 : (k = (0 : Int))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
|--
  EX marker_2 : Int,
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((p + 1) <= (i + 1)) ” &&
  “ ((i + 1) <= marker_2) ” &&
  “ ((marker_2 + 1) < n) ” &&
  “ ((Znth marker_2 plain (0 : Int)) = 114) ” &&
  “ ((Znth (marker_2 + 1) plain (0 : Int)) = 117) ” &&
  “ (ru = (-1)) ” &&
  “ (k = (0 : Int)) ”
  &&  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
) ∨
(
forall (plain : (List Int)) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth (i + 1) (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 117)) (PreH2 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 114)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength Int) (plain)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (Pre plain)) (PreH8 : (p = 3)) (PreH9 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH10 : ((p + 1) <= i)) (PreH11 : (i <= marker)) (PreH12 : ((marker + 1) < n)) (PreH13 : ((Znth marker plain (0 : Int)) = 114)) (PreH14 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH15 : (ru = (-1))) (PreH16 : (k = (0 : Int))) ,
  TT && emp 
|--
  EX marker_2 : Int,
  “ ((3 + 1) <= (i + 1)) ” &&
  “ ((i + 1) <= marker_2) ” &&
  “ ((marker_2 + 1) < ((@Zlength Int) (plain))) ” &&
  “ ((Znth marker_2 plain (0 : Int)) = 114) ” &&
  “ ((Znth (marker_2 + 1) plain (0 : Int)) = 117) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth (i + 1) (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 117)) (PreH2 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 114)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength Int) (plain)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (Pre plain)) (PreH8 : (p = 4)) (PreH9 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH10 : ((p + 1) <= i)) (PreH11 : (i <= marker)) (PreH12 : ((marker + 1) < n)) (PreH13 : ((Znth marker plain (0 : Int)) = 114)) (PreH14 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH15 : (ru = (-1))) (PreH16 : (k = (0 : Int))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
|--
  EX marker_2 : Int,
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((p + 1) <= (i + 1)) ” &&
  “ ((i + 1) <= marker_2) ” &&
  “ ((marker_2 + 1) < n) ” &&
  “ ((Znth marker_2 plain (0 : Int)) = 114) ” &&
  “ ((Znth (marker_2 + 1) plain (0 : Int)) = 117) ” &&
  “ (ru = (-1)) ” &&
  “ (k = (0 : Int)) ”
  &&  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
) ∨
(
forall (plain : (List Int)) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth (i + 1) (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 117)) (PreH2 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 114)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength Int) (plain)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (Pre plain)) (PreH8 : (p = 4)) (PreH9 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH10 : ((p + 1) <= i)) (PreH11 : (i <= marker)) (PreH12 : ((marker + 1) < n)) (PreH13 : ((Znth marker plain (0 : Int)) = 114)) (PreH14 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH15 : (ru = (-1))) (PreH16 : (k = (0 : Int))) ,
  TT && emp 
|--
  EX marker_2 : Int,
  “ ((4 + 1) <= (i + 1)) ” &&
  “ ((i + 1) <= marker_2) ” &&
  “ ((marker_2 + 1) < ((@Zlength Int) (plain))) ” &&
  “ ((Znth marker_2 plain (0 : Int)) = 114) ” &&
  “ ((Znth (marker_2 + 1) plain (0 : Int)) = 117) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 3)) (PreH6 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH7 : ((p + 1) <= ru)) (PreH8 : ((ru + 1) < n)) (PreH9 : ((Znth ru plain (0 : Int)) = 114)) (PreH10 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH11 : (k = (0 : Int))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
|--
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (k = (0 : Int)) ”
  &&  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k ((@sublist Int) ((0 : Int)) ((0 : Int)) (plain)))
  ** (charArray.undef_seg out k 72)
) ∨
(
forall (plain : (List Int)) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 3)) (PreH6 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH7 : ((p + 1) <= ru)) (PreH8 : ((ru + 1) < n)) (PreH9 : ((Znth ru plain (0 : Int)) = 114)) (PreH10 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH11 : (k = (0 : Int))) ,
  (charArray.undef_full out 72)
|--
  (charArray.seg out (0 : Int) k ((@sublist Int) ((0 : Int)) ((0 : Int)) (plain)))
  ** (charArray.undef_seg out k 72)
)

noncomputable def solver_entail_wit_5_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 3)) (PreH6 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH7 : ((p + 1) <= ru)) (PreH8 : ((ru + 1) < n)) (PreH9 : ((Znth ru plain (0 : Int)) = 114)) (PreH10 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH11 : (k = (0 : Int))) ,
  (charArray.undef_full out 72)
|--
  (charArray.seg out (0 : Int) k ((@sublist Int) ((0 : Int)) ((0 : Int)) (plain)))
  ** (charArray.undef_seg out k 72)

noncomputable def solver_entail_wit_5_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 4)) (PreH6 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH7 : ((p + 1) <= ru)) (PreH8 : ((ru + 1) < n)) (PreH9 : ((Znth ru plain (0 : Int)) = 114)) (PreH10 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH11 : (k = (0 : Int))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
|--
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (k = (0 : Int)) ”
  &&  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k ((@sublist Int) ((0 : Int)) ((0 : Int)) (plain)))
  ** (charArray.undef_seg out k 72)
) ∨
(
forall (plain : (List Int)) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 4)) (PreH6 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH7 : ((p + 1) <= ru)) (PreH8 : ((ru + 1) < n)) (PreH9 : ((Znth ru plain (0 : Int)) = 114)) (PreH10 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH11 : (k = (0 : Int))) ,
  (charArray.undef_full out 72)
|--
  (charArray.seg out (0 : Int) k ((@sublist Int) ((0 : Int)) ((0 : Int)) (plain)))
  ** (charArray.undef_seg out k 72)
)

noncomputable def solver_entail_wit_5_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 4)) (PreH6 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH7 : ((p + 1) <= ru)) (PreH8 : ((ru + 1) < n)) (PreH9 : ((Znth ru plain (0 : Int)) = 114)) (PreH10 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH11 : (k = (0 : Int))) ,
  (charArray.undef_full out 72)
|--
  (charArray.seg out (0 : Int) k ((@sublist Int) ((0 : Int)) ((0 : Int)) (plain)))
  ** (charArray.undef_seg out k 72)

noncomputable def solver_entail_wit_6_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) (k + 1) (((@sublist Int) ((0 : Int)) (i) (plain)) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= p) ” &&
  “ ((k + 1) = (i + 1)) ”
  &&  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) (k + 1) ((@sublist Int) ((0 : Int)) ((i + 1)) (plain)))
  ** (charArray.undef_seg out (k + 1) 72)
) ∨
(
forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  TT && emp 
|--
  “ ((((@sublist Int) ((0 : Int)) (i) (plain)) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))) = ((@sublist Int) ((0 : Int)) ((i + 1)) (plain))) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  ((((@sublist Int) ((0 : Int)) (i) (plain)) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))) = ((@sublist Int) ((0 : Int)) ((i + 1)) (plain)))

noncomputable def solver_entail_wit_6_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) (k + 1) (((@sublist Int) ((0 : Int)) (i) (plain)) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= p) ” &&
  “ ((k + 1) = (i + 1)) ”
  &&  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) (k + 1) ((@sublist Int) ((0 : Int)) ((i + 1)) (plain)))
  ** (charArray.undef_seg out (k + 1) 72)
) ∨
(
forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  TT && emp 
|--
  “ ((((@sublist Int) ((0 : Int)) (i) (plain)) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))) = ((@sublist Int) ((0 : Int)) ((i + 1)) (plain))) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  ((((@sublist Int) ((0 : Int)) (i) (plain)) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))) = ((@sublist Int) ((0 : Int)) ((i + 1)) (plain)))

noncomputable def solver_entail_wit_7_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) (((k + 1) + 1) + 1) (((((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))))
  ** (charArray.undef_seg out (((k + 1) + 1) + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ ((((k + 1) + 1) + 1) = (p + 3)) ”
  &&  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) (((k + 1) + 1) + 1) (((@sublist Int) ((0 : Int)) (p) (plain)) ++ (58 :: (47 :: (47 :: (@List.nil Int))))))
  ** (charArray.undef_seg out (((k + 1) + 1) + 1) 72)
) ∨
(
forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  TT && emp 
|--
  “ ((((((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))) = (((@sublist Int) ((0 : Int)) (3) (plain)) ++ (58 :: (47 :: (47 :: (@List.nil Int)))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_7_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  ((((((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))) = (((@sublist Int) ((0 : Int)) (3) (plain)) ++ (58 :: (47 :: (47 :: (@List.nil Int))))))

noncomputable def solver_entail_wit_7_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) (((k + 1) + 1) + 1) (((((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))))
  ** (charArray.undef_seg out (((k + 1) + 1) + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ ((((k + 1) + 1) + 1) = (p + 3)) ”
  &&  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) (((k + 1) + 1) + 1) (((@sublist Int) ((0 : Int)) (p) (plain)) ++ (58 :: (47 :: (47 :: (@List.nil Int))))))
  ** (charArray.undef_seg out (((k + 1) + 1) + 1) 72)
) ∨
(
forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  TT && emp 
|--
  “ ((((((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))) = (((@sublist Int) ((0 : Int)) (4) (plain)) ++ (58 :: (47 :: (47 :: (@List.nil Int)))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_7_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  ((((((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))) = (((@sublist Int) ((0 : Int)) (4) (plain)) ++ (58 :: (47 :: (47 :: (@List.nil Int))))))

noncomputable def solver_entail_wit_8_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 3)) (PreH6 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH7 : ((p + 1) <= ru)) (PreH8 : ((ru + 1) < n)) (PreH9 : ((Znth ru plain (0 : Int)) = 114)) (PreH10 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH11 : (k = (p + 3))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ (58 :: (47 :: (47 :: (@List.nil Int))))))
  ** (charArray.undef_seg out k 72)
|--
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ (p <= p) ” &&
  “ (p <= ru) ” &&
  “ (k = (p + 3)) ”
  &&  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (p) (plain)))))
  ** (charArray.undef_seg out k 72)
) ∨
(
forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 3)) (PreH6 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH7 : ((p + 1) <= ru)) (PreH8 : ((ru + 1) < n)) (PreH9 : ((Znth ru plain (0 : Int)) = 114)) (PreH10 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH11 : (k = (p + 3))) ,
  TT && emp 
|--
  “ ((((@sublist Int) ((0 : Int)) (3) (plain)) ++ (58 :: (47 :: (47 :: (@List.nil Int))))) = (((@sublist Int) ((0 : Int)) (3) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (3) (3) (plain))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_8_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 3)) (PreH6 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH7 : ((p + 1) <= ru)) (PreH8 : ((ru + 1) < n)) (PreH9 : ((Znth ru plain (0 : Int)) = 114)) (PreH10 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH11 : (k = (p + 3))) ,
  ((((@sublist Int) ((0 : Int)) (3) (plain)) ++ (58 :: (47 :: (47 :: (@List.nil Int))))) = (((@sublist Int) ((0 : Int)) (3) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (3) (3) (plain)))))

noncomputable def solver_entail_wit_8_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 4)) (PreH6 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH7 : ((p + 1) <= ru)) (PreH8 : ((ru + 1) < n)) (PreH9 : ((Znth ru plain (0 : Int)) = 114)) (PreH10 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH11 : (k = (p + 3))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ (58 :: (47 :: (47 :: (@List.nil Int))))))
  ** (charArray.undef_seg out k 72)
|--
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ (p <= p) ” &&
  “ (p <= ru) ” &&
  “ (k = (p + 3)) ”
  &&  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (p) (plain)))))
  ** (charArray.undef_seg out k 72)
) ∨
(
forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 4)) (PreH6 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH7 : ((p + 1) <= ru)) (PreH8 : ((ru + 1) < n)) (PreH9 : ((Znth ru plain (0 : Int)) = 114)) (PreH10 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH11 : (k = (p + 3))) ,
  TT && emp 
|--
  “ ((((@sublist Int) ((0 : Int)) (4) (plain)) ++ (58 :: (47 :: (47 :: (@List.nil Int))))) = (((@sublist Int) ((0 : Int)) (4) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (4) (4) (plain))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_8_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 4)) (PreH6 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH7 : ((p + 1) <= ru)) (PreH8 : ((ru + 1) < n)) (PreH9 : ((Znth ru plain (0 : Int)) = 114)) (PreH10 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH11 : (k = (p + 3))) ,
  ((((@sublist Int) ((0 : Int)) (4) (plain)) ++ (58 :: (47 :: (47 :: (@List.nil Int))))) = (((@sublist Int) ((0 : Int)) (4) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (4) (4) (plain)))))

noncomputable def solver_entail_wit_9_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ (p <= (i + 1)) ” &&
  “ ((i + 1) <= ru) ” &&
  “ ((k + 1) = ((i + 1) + 3)) ”
  &&  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) (k + 1) (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) ((i + 1)) (plain)))))
  ** (charArray.undef_seg out (k + 1) 72)
) ∨
(
forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  TT && emp 
|--
  “ (((((@sublist Int) ((0 : Int)) (3) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (3) (i) (plain)))) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))) = (((@sublist Int) ((0 : Int)) (3) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (3) ((i + 1)) (plain))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_9_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (((((@sublist Int) ((0 : Int)) (3) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (3) (i) (plain)))) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))) = (((@sublist Int) ((0 : Int)) (3) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (3) ((i + 1)) (plain)))))

noncomputable def solver_entail_wit_9_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ (p <= (i + 1)) ” &&
  “ ((i + 1) <= ru) ” &&
  “ ((k + 1) = ((i + 1) + 3)) ”
  &&  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) (k + 1) (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) ((i + 1)) (plain)))))
  ** (charArray.undef_seg out (k + 1) 72)
) ∨
(
forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  TT && emp 
|--
  “ (((((@sublist Int) ((0 : Int)) (4) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (4) (i) (plain)))) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))) = (((@sublist Int) ((0 : Int)) (4) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (4) ((i + 1)) (plain))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_9_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (((((@sublist Int) ((0 : Int)) (4) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (4) (i) (plain)))) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))) = (((@sublist Int) ((0 : Int)) (4) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (4) ((i + 1)) (plain)))))

noncomputable def solver_entail_wit_10_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) (((k + 1) + 1) + 1) ((((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ (46 :: (@List.nil Int))) ++ (114 :: (@List.nil Int))) ++ (117 :: (@List.nil Int))))
  ** (charArray.undef_seg out (((k + 1) + 1) + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ ((((k + 1) + 1) + 1) = (ru + 6)) ”
  &&  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) (((k + 1) + 1) + 1) (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))))
  ** (charArray.undef_seg out (((k + 1) + 1) + 1) 72)
) ∨
(
forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  TT && emp 
|--
  “ (((((((@sublist Int) ((0 : Int)) (3) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (3) (i) (plain)))) ++ (46 :: (@List.nil Int))) ++ (114 :: (@List.nil Int))) ++ (117 :: (@List.nil Int))) = (((@sublist Int) ((0 : Int)) (3) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (3) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int)))))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_10_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (((((((@sublist Int) ((0 : Int)) (3) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (3) (i) (plain)))) ++ (46 :: (@List.nil Int))) ++ (114 :: (@List.nil Int))) ++ (117 :: (@List.nil Int))) = (((@sublist Int) ((0 : Int)) (3) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (3) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))))

noncomputable def solver_entail_wit_10_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) (((k + 1) + 1) + 1) ((((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ (46 :: (@List.nil Int))) ++ (114 :: (@List.nil Int))) ++ (117 :: (@List.nil Int))))
  ** (charArray.undef_seg out (((k + 1) + 1) + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ ((((k + 1) + 1) + 1) = (ru + 6)) ”
  &&  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) (((k + 1) + 1) + 1) (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))))
  ** (charArray.undef_seg out (((k + 1) + 1) + 1) 72)
) ∨
(
forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  TT && emp 
|--
  “ (((((((@sublist Int) ((0 : Int)) (4) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (4) (i) (plain)))) ++ (46 :: (@List.nil Int))) ++ (114 :: (@List.nil Int))) ++ (117 :: (@List.nil Int))) = (((@sublist Int) ((0 : Int)) (4) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (4) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int)))))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_10_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (((((((@sublist Int) ((0 : Int)) (4) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (4) (i) (plain)))) ++ (46 :: (@List.nil Int))) ++ (114 :: (@List.nil Int))) ++ (117 :: (@List.nil Int))) = (((@sublist Int) ((0 : Int)) (4) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (4) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))))

noncomputable def solver_entail_wit_11_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((ru + 2) < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (k = (ru + 6))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))) ++ (47 :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 2) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ ((ru + 2) <= (ru + 2)) ” &&
  “ ((ru + 2) <= n) ” &&
  “ ((k + 1) = ((ru + 2) + 5)) ”
  &&  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) (k + 1) (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) ((ru + 2)) (plain))))))))
  ** (charArray.undef_seg out (k + 1) 72)
) ∨
(
forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((ru + 2) < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (k = (ru + 6))) ,
  TT && emp 
|--
  “ (((((@sublist Int) ((0 : Int)) (3) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (3) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))) ++ (47 :: (@List.nil Int))) = (((@sublist Int) ((0 : Int)) (3) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (3) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) ((ru + 2)) (plain)))))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_11_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((ru + 2) < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (k = (ru + 6))) ,
  (((((@sublist Int) ((0 : Int)) (3) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (3) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))) ++ (47 :: (@List.nil Int))) = (((@sublist Int) ((0 : Int)) (3) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (3) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) ((ru + 2)) (plain))))))))

noncomputable def solver_entail_wit_11_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((ru + 2) < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (k = (ru + 6))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))) ++ (47 :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 2) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ ((ru + 2) <= (ru + 2)) ” &&
  “ ((ru + 2) <= n) ” &&
  “ ((k + 1) = ((ru + 2) + 5)) ”
  &&  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) (k + 1) (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) ((ru + 2)) (plain))))))))
  ** (charArray.undef_seg out (k + 1) 72)
) ∨
(
forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((ru + 2) < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (k = (ru + 6))) ,
  TT && emp 
|--
  “ (((((@sublist Int) ((0 : Int)) (4) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (4) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))) ++ (47 :: (@List.nil Int))) = (((@sublist Int) ((0 : Int)) (4) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (4) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) ((ru + 2)) (plain)))))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_11_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((ru + 2) < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (k = (ru + 6))) ,
  (((((@sublist Int) ((0 : Int)) (4) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (4) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))) ++ (47 :: (@List.nil Int))) = (((@sublist Int) ((0 : Int)) (4) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (4) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) ((ru + 2)) (plain))))))))

noncomputable def solver_entail_wit_12_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 2) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((ru + 2) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain))))))) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 2) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ ((ru + 2) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((k + 1) = ((i + 1) + 5)) ”
  &&  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) (k + 1) (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) ((i + 1)) (plain))))))))
  ** (charArray.undef_seg out (k + 1) 72)
) ∨
(
forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 2) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((ru + 2) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5))) ,
  TT && emp 
|--
  “ (((((@sublist Int) ((0 : Int)) (3) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (3) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain))))))) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))) = (((@sublist Int) ((0 : Int)) (3) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (3) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) ((i + 1)) (plain)))))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_12_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 2) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((ru + 2) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5))) ,
  (((((@sublist Int) ((0 : Int)) (3) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (3) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain))))))) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))) = (((@sublist Int) ((0 : Int)) (3) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (3) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) ((i + 1)) (plain))))))))

noncomputable def solver_entail_wit_12_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 2) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((ru + 2) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain))))))) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 2) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ ((ru + 2) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((k + 1) = ((i + 1) + 5)) ”
  &&  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) (k + 1) (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) ((i + 1)) (plain))))))))
  ** (charArray.undef_seg out (k + 1) 72)
) ∨
(
forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 2) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((ru + 2) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5))) ,
  TT && emp 
|--
  “ (((((@sublist Int) ((0 : Int)) (4) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (4) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain))))))) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))) = (((@sublist Int) ((0 : Int)) (4) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (4) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) ((i + 1)) (plain)))))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_12_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 2) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((ru + 2) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5))) ,
  (((((@sublist Int) ((0 : Int)) (4) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (4) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain))))))) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))) = (((@sublist Int) ((0 : Int)) (4) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (4) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) ((i + 1)) (plain))))))))

noncomputable def solver_entail_wit_13_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 2) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((ru + 2) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain))))))))
  ** (charArray.undef_seg out k 72)
|--
  EX address : (List Int),
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain address) ” &&
  “ (k = ((@Zlength Int) (address))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 72) ”
  &&  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k address)
  ** (charArray.undef_seg out k 72)
) ∨
(
forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 2) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((ru + 2) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5))) ,
  TT && emp 
|--
  “ ((i + 5) = ((@Zlength Int) ((((@sublist Int) ((0 : Int)) (3) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (3) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain)))))))))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain (((@sublist Int) ((0 : Int)) (3) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (3) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain)))))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_13_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 2) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((ru + 2) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5))) ,
  ((i + 5) = ((@Zlength Int) ((((@sublist Int) ((0 : Int)) (3) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (3) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain))))))))))

noncomputable def solver_entail_wit_13_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 2) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((ru + 2) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5))) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain (((@sublist Int) ((0 : Int)) (3) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (3) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain))))))))

noncomputable def solver_entail_wit_13_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 2) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((ru + 2) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain))))))))
  ** (charArray.undef_seg out k 72)
|--
  EX address : (List Int),
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain address) ” &&
  “ (k = ((@Zlength Int) (address))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 72) ”
  &&  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k address)
  ** (charArray.undef_seg out k 72)
) ∨
(
forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 2) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((ru + 2) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5))) ,
  TT && emp 
|--
  “ ((i + 5) = ((@Zlength Int) ((((@sublist Int) ((0 : Int)) (4) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (4) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain)))))))))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain (((@sublist Int) ((0 : Int)) (4) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (4) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain)))))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_13_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 2) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((ru + 2) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5))) ,
  ((i + 5) = ((@Zlength Int) ((((@sublist Int) ((0 : Int)) (4) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (4) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain))))))))))

noncomputable def solver_entail_wit_13_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 2) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((ru + 2) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5))) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain (((@sublist Int) ((0 : Int)) (4) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (4) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain))))))))

noncomputable def solver_entail_wit_13_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((ru + 2) >= n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (k = (ru + 6))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))))
  ** (charArray.undef_seg out k 72)
|--
  EX address : (List Int),
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain address) ” &&
  “ (k = ((@Zlength Int) (address))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 72) ”
  &&  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k address)
  ** (charArray.undef_seg out k 72)
) ∨
(
forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((ru + 2) >= n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (k = (ru + 6))) ,
  TT && emp 
|--
  “ ((ru + 6) = ((@Zlength Int) ((((@sublist Int) ((0 : Int)) (3) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (3) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int)))))))))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain (((@sublist Int) ((0 : Int)) (3) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (3) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int)))))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_13_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((ru + 2) >= n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (k = (ru + 6))) ,
  ((ru + 6) = ((@Zlength Int) ((((@sublist Int) ((0 : Int)) (3) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (3) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))))))

noncomputable def solver_entail_wit_13_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((ru + 2) >= n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (k = (ru + 6))) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain (((@sublist Int) ((0 : Int)) (3) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (3) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))))

noncomputable def solver_entail_wit_13_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((ru + 2) >= n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (k = (ru + 6))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))))
  ** (charArray.undef_seg out k 72)
|--
  EX address : (List Int),
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain address) ” &&
  “ (k = ((@Zlength Int) (address))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 72) ”
  &&  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k address)
  ** (charArray.undef_seg out k 72)
) ∨
(
forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((ru + 2) >= n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (k = (ru + 6))) ,
  TT && emp 
|--
  “ ((ru + 6) = ((@Zlength Int) ((((@sublist Int) ((0 : Int)) (4) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (4) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int)))))))))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain (((@sublist Int) ((0 : Int)) (4) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (4) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int)))))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_13_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((ru + 2) >= n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (k = (ru + 6))) ,
  ((ru + 6) = ((@Zlength Int) ((((@sublist Int) ((0 : Int)) (4) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (4) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))))))

noncomputable def solver_entail_wit_13_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((ru + 2) >= n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (k = (ru + 6))) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain (((@sublist Int) ((0 : Int)) (4) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (4) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))))

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (plain : (List Int)) (s : Int) (out : Int) (address : (List Int)) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 3)) (PreH6 : ((p + 1) <= ru)) (PreH7 : ((ru + 1) < n)) (PreH8 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain address)) (PreH9 : (k = ((@Zlength Int) (address)))) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k < 72)) ,
  (charArray.seg out (0 : Int) (k + 1) (address ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  EX address_2 : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain address_2) ”
  &&  (charArray.full s (((@Zlength Int) (plain)) + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full out (((@Zlength Int) (address_2)) + 1) (address_2 ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (address_2)) + 1) 72)
) ∨
(
forall (plain : (List Int)) (s : Int) (out : Int) (address : (List Int)) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 3)) (PreH6 : ((p + 1) <= ru)) (PreH7 : ((ru + 1) < n)) (PreH8 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain address)) (PreH9 : (k = ((@Zlength Int) (address)))) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k < 72)) ,
  (charArray.seg out (0 : Int) (k + 1) (address ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  EX address_2 : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain address_2) ”
  &&  (charArray.full s (((@Zlength Int) (plain)) + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full out (((@Zlength Int) (address_2)) + 1) (address_2 ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (address_2)) + 1) 72)
)

noncomputable def solver_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (plain : (List Int)) (s : Int) (out : Int) (address : (List Int)) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 4)) (PreH6 : ((p + 1) <= ru)) (PreH7 : ((ru + 1) < n)) (PreH8 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain address)) (PreH9 : (k = ((@Zlength Int) (address)))) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k < 72)) ,
  (charArray.seg out (0 : Int) (k + 1) (address ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  EX address_2 : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain address_2) ”
  &&  (charArray.full s (((@Zlength Int) (plain)) + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full out (((@Zlength Int) (address_2)) + 1) (address_2 ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (address_2)) + 1) 72)
) ∨
(
forall (plain : (List Int)) (s : Int) (out : Int) (address : (List Int)) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 4)) (PreH6 : ((p + 1) <= ru)) (PreH7 : ((ru + 1) < n)) (PreH8 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain address)) (PreH9 : (k = ((@Zlength Int) (address)))) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k < 72)) ,
  (charArray.seg out (0 : Int) (k + 1) (address ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  EX address_2 : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain address_2) ”
  &&  (charArray.full s (((@Zlength Int) (plain)) + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full out (((@Zlength Int) (address_2)) + 1) (address_2 ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (address_2)) + 1) 72)
)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (plain)))) (PreH2 : (((@Zlength Int) (plain)) <= 50)) (PreH3 : (Pre plain)) (PreH4 : ( SimpleC.stdlib.string_lib.valid_string  plain)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (plain)) = ((@Zlength Int) (plain)))) (PreH6 : (( SimpleC.stdlib.string_lib.string_length  (plain)) < INT_MAX)) ,
  ( SimpleC.stdlib.string_lib.store_string  s plain)
  ** (charArray.undef_full out 72)
|--
  “ ( SimpleC.stdlib.string_lib.valid_string  plain) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (plain)) < INT_MAX) ” &&
  “ (1 <= ((@Zlength Int) (plain))) ” &&
  “ (((@Zlength Int) (plain)) <= 50) ” &&
  “ (Pre plain) ” &&
  “ ( SimpleC.stdlib.string_lib.valid_string  plain) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (plain)) = ((@Zlength Int) (plain))) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (plain)) < INT_MAX) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s plain)
  ** (charArray.undef_full out 72)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= i)) (PreH9 : (i <= marker)) (PreH10 : ((marker + 1) < n)) (PreH11 : ((Znth marker plain (0 : Int)) = 114)) (PreH12 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH13 : (ru = (-1))) (PreH14 : (k = (0 : Int))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
|--
  “ ((i + 1) < n) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((p + 1) <= i) ” &&
  “ (i <= marker) ” &&
  “ ((marker + 1) < n) ” &&
  “ ((Znth marker plain (0 : Int)) = 114) ” &&
  “ ((Znth (marker + 1) plain (0 : Int)) = 117) ” &&
  “ (ru = (-1)) ” &&
  “ (k = (0 : Int)) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char |-> ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i s i (0 : Int) (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= i)) (PreH9 : (i <= marker)) (PreH10 : ((marker + 1) < n)) (PreH11 : ((Znth marker plain (0 : Int)) = 114)) (PreH12 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH13 : (ru = (-1))) (PreH14 : (k = (0 : Int))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
|--
  “ ((i + 1) < n) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((p + 1) <= i) ” &&
  “ (i <= marker) ” &&
  “ ((marker + 1) < n) ” &&
  “ ((Znth marker plain (0 : Int)) = 114) ” &&
  “ ((Znth (marker + 1) plain (0 : Int)) = 117) ” &&
  “ (ru = (-1)) ” &&
  “ (k = (0 : Int)) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char |-> ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i s i (0 : Int) (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 114)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength Int) (plain)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (Pre plain)) (PreH7 : (p = 4)) (PreH8 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH9 : ((p + 1) <= i)) (PreH10 : (i <= marker)) (PreH11 : ((marker + 1) < n)) (PreH12 : ((Znth marker plain (0 : Int)) = 114)) (PreH13 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH14 : (ru = (-1))) (PreH15 : (k = (0 : Int))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
|--
  “ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 114) ” &&
  “ ((i + 1) < n) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((p + 1) <= i) ” &&
  “ (i <= marker) ” &&
  “ ((marker + 1) < n) ” &&
  “ ((Znth marker plain (0 : Int)) = 114) ” &&
  “ ((Znth (marker + 1) plain (0 : Int)) = 117) ” &&
  “ (ru = (-1)) ” &&
  “ (k = (0 : Int)) ”
  &&  (((s + ((i + 1) * sizeof(CHAR)))) # Char |-> ((Znth (i + 1) (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i s (i + 1) (0 : Int) (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 114)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength Int) (plain)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (Pre plain)) (PreH7 : (p = 3)) (PreH8 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH9 : ((p + 1) <= i)) (PreH10 : (i <= marker)) (PreH11 : ((marker + 1) < n)) (PreH12 : ((Znth marker plain (0 : Int)) = 114)) (PreH13 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH14 : (ru = (-1))) (PreH15 : (k = (0 : Int))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
|--
  “ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 114) ” &&
  “ ((i + 1) < n) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((p + 1) <= i) ” &&
  “ (i <= marker) ” &&
  “ ((marker + 1) < n) ” &&
  “ ((Znth marker plain (0 : Int)) = 114) ” &&
  “ ((Znth (marker + 1) plain (0 : Int)) = 117) ” &&
  “ (ru = (-1)) ” &&
  “ (k = (0 : Int)) ”
  &&  (((s + ((i + 1) * sizeof(CHAR)))) # Char |-> ((Znth (i + 1) (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i s (i + 1) (0 : Int) (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)

noncomputable def solver_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k ((@sublist Int) ((0 : Int)) (i) (plain)))
  ** (charArray.undef_seg out k 72)
|--
  “ (i < p) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= p) ” &&
  “ (k = i) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char |-> ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i s i (0 : Int) (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k ((@sublist Int) ((0 : Int)) (i) (plain)))
  ** (charArray.undef_seg out k 72)

noncomputable def solver_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k ((@sublist Int) ((0 : Int)) (i) (plain)))
  ** (charArray.undef_seg out k 72)
|--
  “ (i < p) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= p) ” &&
  “ (k = i) ”
  &&  (((out + (k * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k ((@sublist Int) ((0 : Int)) (i) (plain)))

noncomputable def solver_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k ((@sublist Int) ((0 : Int)) (i) (plain)))
  ** (charArray.undef_seg out k 72)
|--
  “ (i < p) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= p) ” &&
  “ (k = i) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char |-> ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i s i (0 : Int) (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k ((@sublist Int) ((0 : Int)) (i) (plain)))
  ** (charArray.undef_seg out k 72)

noncomputable def solver_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k ((@sublist Int) ((0 : Int)) (i) (plain)))
  ** (charArray.undef_seg out k 72)
|--
  “ (i < p) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= p) ” &&
  “ (k = i) ”
  &&  (((out + (k * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k ((@sublist Int) ((0 : Int)) (i) (plain)))

noncomputable def solver_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k ((@sublist Int) ((0 : Int)) (i) (plain)))
  ** (charArray.undef_seg out k 72)
|--
  “ (i >= p) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= p) ” &&
  “ (k = i) ”
  &&  (((out + (k * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k ((@sublist Int) ((0 : Int)) (i) (plain)))

noncomputable def solver_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k ((@sublist Int) ((0 : Int)) (i) (plain)))
  ** (charArray.undef_seg out k 72)
|--
  “ (i >= p) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= p) ” &&
  “ (k = i) ”
  &&  (((out + (k * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k ((@sublist Int) ((0 : Int)) (i) (plain)))

noncomputable def solver_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) (k + 1) (((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (i >= p) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= p) ” &&
  “ (k = i) ”
  &&  (((out + ((k + 1) * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg out ((k + 1) + 1) 72)
  ** (charArray.seg out (0 : Int) (k + 1) (((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def solver_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) (k + 1) (((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (i >= p) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= p) ” &&
  “ (k = i) ”
  &&  (((out + ((k + 1) * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg out ((k + 1) + 1) 72)
  ** (charArray.seg out (0 : Int) (k + 1) (((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def solver_partial_solve_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) ((k + 1) + 1) ((((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))))
  ** (charArray.undef_seg out ((k + 1) + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (i >= p) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= p) ” &&
  “ (k = i) ”
  &&  (((out + (((k + 1) + 1) * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg out (((k + 1) + 1) + 1) 72)
  ** (charArray.seg out (0 : Int) ((k + 1) + 1) ((((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def solver_partial_solve_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) ((k + 1) + 1) ((((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))))
  ** (charArray.undef_seg out ((k + 1) + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (i >= p) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= p) ” &&
  “ (k = i) ”
  &&  (((out + (((k + 1) + 1) * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg out (((k + 1) + 1) + 1) 72)
  ** (charArray.seg out (0 : Int) ((k + 1) + 1) ((((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def solver_partial_solve_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))))
  ** (charArray.undef_seg out k 72)
|--
  “ (i < ru) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ (p <= i) ” &&
  “ (i <= ru) ” &&
  “ (k = (i + 3)) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char |-> ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i s i (0 : Int) (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))))
  ** (charArray.undef_seg out k 72)

noncomputable def solver_partial_solve_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))))
  ** (charArray.undef_seg out k 72)
|--
  “ (i < ru) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ (p <= i) ” &&
  “ (i <= ru) ” &&
  “ (k = (i + 3)) ”
  &&  (((out + (k * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))))

noncomputable def solver_partial_solve_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))))
  ** (charArray.undef_seg out k 72)
|--
  “ (i < ru) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ (p <= i) ” &&
  “ (i <= ru) ” &&
  “ (k = (i + 3)) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char |-> ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i s i (0 : Int) (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))))
  ** (charArray.undef_seg out k 72)

noncomputable def solver_partial_solve_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))))
  ** (charArray.undef_seg out k 72)
|--
  “ (i < ru) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ (p <= i) ” &&
  “ (i <= ru) ” &&
  “ (k = (i + 3)) ”
  &&  (((out + (k * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))))

noncomputable def solver_partial_solve_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))))
  ** (charArray.undef_seg out k 72)
|--
  “ (i >= ru) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ (p <= i) ” &&
  “ (i <= ru) ” &&
  “ (k = (i + 3)) ”
  &&  (((out + (k * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))))

noncomputable def solver_partial_solve_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))))
  ** (charArray.undef_seg out k 72)
|--
  “ (i >= ru) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ (p <= i) ” &&
  “ (i <= ru) ” &&
  “ (k = (i + 3)) ”
  &&  (((out + (k * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))))

noncomputable def solver_partial_solve_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ (46 :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (i >= ru) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ (p <= i) ” &&
  “ (i <= ru) ” &&
  “ (k = (i + 3)) ”
  &&  (((out + ((k + 1) * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg out ((k + 1) + 1) 72)
  ** (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ (46 :: (@List.nil Int))))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def solver_partial_solve_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ (46 :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (i >= ru) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ (p <= i) ” &&
  “ (i <= ru) ” &&
  “ (k = (i + 3)) ”
  &&  (((out + ((k + 1) * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg out ((k + 1) + 1) 72)
  ** (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ (46 :: (@List.nil Int))))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def solver_partial_solve_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) ((k + 1) + 1) (((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ (46 :: (@List.nil Int))) ++ (114 :: (@List.nil Int))))
  ** (charArray.undef_seg out ((k + 1) + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (i >= ru) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ (p <= i) ” &&
  “ (i <= ru) ” &&
  “ (k = (i + 3)) ”
  &&  (((out + (((k + 1) + 1) * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg out (((k + 1) + 1) + 1) 72)
  ** (charArray.seg out (0 : Int) ((k + 1) + 1) (((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ (46 :: (@List.nil Int))) ++ (114 :: (@List.nil Int))))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def solver_partial_solve_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) ((k + 1) + 1) (((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ (46 :: (@List.nil Int))) ++ (114 :: (@List.nil Int))))
  ** (charArray.undef_seg out ((k + 1) + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (i >= ru) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ (p <= i) ” &&
  “ (i <= ru) ” &&
  “ (k = (i + 3)) ”
  &&  (((out + (((k + 1) + 1) * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg out (((k + 1) + 1) + 1) 72)
  ** (charArray.seg out (0 : Int) ((k + 1) + 1) (((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ (46 :: (@List.nil Int))) ++ (114 :: (@List.nil Int))))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def solver_partial_solve_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((ru + 2) < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (k = (ru + 6))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))))
  ** (charArray.undef_seg out k 72)
|--
  “ ((ru + 2) < n) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ (k = (ru + 6)) ”
  &&  (((out + (k * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))))

noncomputable def solver_partial_solve_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((ru + 2) < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (k = (ru + 6))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))))
  ** (charArray.undef_seg out k 72)
|--
  “ ((ru + 2) < n) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ (k = (ru + 6)) ”
  &&  (((out + (k * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))))

noncomputable def solver_partial_solve_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 2) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((ru + 2) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain))))))))
  ** (charArray.undef_seg out k 72)
|--
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 2) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ ((ru + 2) <= i) ” &&
  “ (i <= n) ” &&
  “ (k = (i + 5)) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char |-> ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i s i (0 : Int) (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain))))))))
  ** (charArray.undef_seg out k 72)

noncomputable def solver_partial_solve_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 2) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((ru + 2) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain))))))))
  ** (charArray.undef_seg out k 72)
|--
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 2) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ ((ru + 2) <= i) ” &&
  “ (i <= n) ” &&
  “ (k = (i + 5)) ”
  &&  (((out + (k * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain))))))))

noncomputable def solver_partial_solve_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 2) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((ru + 2) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain))))))))
  ** (charArray.undef_seg out k 72)
|--
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 2) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ ((ru + 2) <= i) ” &&
  “ (i <= n) ” &&
  “ (k = (i + 5)) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char |-> ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i s i (0 : Int) (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain))))))))
  ** (charArray.undef_seg out k 72)

noncomputable def solver_partial_solve_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 2) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((ru + 2) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain))))))))
  ** (charArray.undef_seg out k 72)
|--
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 2) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ ((ru + 2) <= i) ” &&
  “ (i <= n) ” &&
  “ (k = (i + 5)) ”
  &&  (((out + (k * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain))))))))

noncomputable def solver_partial_solve_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (address : (List Int)) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 3)) (PreH6 : ((p + 1) <= ru)) (PreH7 : ((ru + 1) < n)) (PreH8 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain address)) (PreH9 : (k = ((@Zlength Int) (address)))) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k < 72)) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k address)
  ** (charArray.undef_seg out k 72)
|--
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain address) ” &&
  “ (k = ((@Zlength Int) (address))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 72) ”
  &&  (((out + (k * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k address)

noncomputable def solver_partial_solve_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (plain : (List Int)) (s : Int) (out : Int) (address : (List Int)) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 4)) (PreH6 : ((p + 1) <= ru)) (PreH7 : ((ru + 1) < n)) (PreH8 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain address)) (PreH9 : (k = ((@Zlength Int) (address)))) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k < 72)) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k address)
  ** (charArray.undef_seg out k 72)
|--
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain address) ” &&
  “ (k = ((@Zlength Int) (address))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 72) ”
  &&  (((out + (k * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k address)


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
  proof_of_solver_safety_wit_62 : solver_safety_wit_62 (programVariables := programVariables)
  proof_of_solver_safety_wit_63 : solver_safety_wit_63 (programVariables := programVariables)
  proof_of_solver_safety_wit_64 : solver_safety_wit_64 (programVariables := programVariables)
  proof_of_solver_safety_wit_65 : solver_safety_wit_65 (programVariables := programVariables)
  proof_of_solver_safety_wit_66 : solver_safety_wit_66 (programVariables := programVariables)
  proof_of_solver_safety_wit_67 : solver_safety_wit_67 (programVariables := programVariables)
  proof_of_solver_safety_wit_68 : solver_safety_wit_68 (programVariables := programVariables)
  proof_of_solver_safety_wit_69 : solver_safety_wit_69 (programVariables := programVariables)
  proof_of_solver_safety_wit_70 : solver_safety_wit_70 (programVariables := programVariables)
  proof_of_solver_safety_wit_71 : solver_safety_wit_71 (programVariables := programVariables)
  proof_of_solver_safety_wit_72 : solver_safety_wit_72 (programVariables := programVariables)
  proof_of_solver_safety_wit_73 : solver_safety_wit_73 (programVariables := programVariables)
  proof_of_solver_safety_wit_74 : solver_safety_wit_74 (programVariables := programVariables)
  proof_of_solver_safety_wit_75 : solver_safety_wit_75 (programVariables := programVariables)
  proof_of_solver_safety_wit_76 : solver_safety_wit_76 (programVariables := programVariables)
  proof_of_solver_safety_wit_77 : solver_safety_wit_77 (programVariables := programVariables)
  proof_of_solver_safety_wit_78 : solver_safety_wit_78 (programVariables := programVariables)
  proof_of_solver_safety_wit_79 : solver_safety_wit_79 (programVariables := programVariables)
  proof_of_solver_safety_wit_80 : solver_safety_wit_80 (programVariables := programVariables)
  proof_of_solver_safety_wit_81 : solver_safety_wit_81 (programVariables := programVariables)
  proof_of_solver_safety_wit_82 : solver_safety_wit_82 (programVariables := programVariables)
  proof_of_solver_safety_wit_83 : solver_safety_wit_83 (programVariables := programVariables)
  proof_of_solver_safety_wit_84 : solver_safety_wit_84 (programVariables := programVariables)
  proof_of_solver_safety_wit_85 : solver_safety_wit_85 (programVariables := programVariables)
  proof_of_solver_safety_wit_86 : solver_safety_wit_86 (programVariables := programVariables)
  proof_of_solver_safety_wit_87 : solver_safety_wit_87 (programVariables := programVariables)
  proof_of_solver_safety_wit_88 : solver_safety_wit_88 (programVariables := programVariables)
  proof_of_solver_safety_wit_89 : solver_safety_wit_89 (programVariables := programVariables)
  proof_of_solver_safety_wit_90 : solver_safety_wit_90 (programVariables := programVariables)
  proof_of_solver_safety_wit_91 : solver_safety_wit_91 (programVariables := programVariables)
  proof_of_solver_safety_wit_92 : solver_safety_wit_92 (programVariables := programVariables)
  proof_of_solver_safety_wit_93 : solver_safety_wit_93 (programVariables := programVariables)
  proof_of_solver_safety_wit_94 : solver_safety_wit_94 (programVariables := programVariables)
  proof_of_solver_safety_wit_95 : solver_safety_wit_95 (programVariables := programVariables)
  proof_of_solver_safety_wit_96 : solver_safety_wit_96 (programVariables := programVariables)
  proof_of_solver_safety_wit_97 : solver_safety_wit_97 (programVariables := programVariables)
  proof_of_solver_safety_wit_98 : solver_safety_wit_98 (programVariables := programVariables)
  proof_of_solver_safety_wit_99 : solver_safety_wit_99 (programVariables := programVariables)
  proof_of_solver_safety_wit_100 : solver_safety_wit_100 (programVariables := programVariables)
  proof_of_solver_safety_wit_101 : solver_safety_wit_101 (programVariables := programVariables)
  proof_of_solver_safety_wit_102 : solver_safety_wit_102 (programVariables := programVariables)
  proof_of_solver_safety_wit_103 : solver_safety_wit_103 (programVariables := programVariables)
  proof_of_solver_safety_wit_104 : solver_safety_wit_104 (programVariables := programVariables)
  proof_of_solver_safety_wit_105 : solver_safety_wit_105 (programVariables := programVariables)
  proof_of_solver_safety_wit_106 : solver_safety_wit_106 (programVariables := programVariables)
  proof_of_solver_safety_wit_107 : solver_safety_wit_107 (programVariables := programVariables)
  proof_of_solver_safety_wit_108 : solver_safety_wit_108 (programVariables := programVariables)
  proof_of_solver_safety_wit_109 : solver_safety_wit_109 (programVariables := programVariables)
  proof_of_solver_safety_wit_110 : solver_safety_wit_110 (programVariables := programVariables)
  proof_of_solver_safety_wit_111 : solver_safety_wit_111 (programVariables := programVariables)
  proof_of_solver_safety_wit_112 : solver_safety_wit_112 (programVariables := programVariables)
  proof_of_solver_safety_wit_113 : solver_safety_wit_113 (programVariables := programVariables)
  proof_of_solver_safety_wit_114 : solver_safety_wit_114 (programVariables := programVariables)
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
  proof_of_solver_partial_solve_wit_31 : solver_partial_solve_wit_31 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_32 : solver_partial_solve_wit_32 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_33 : solver_partial_solve_wit_33 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3_1 : solver_entail_wit_3_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_3_2 : solver_entail_wit_3_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_1 : solver_entail_wit_4_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_2 : solver_entail_wit_4_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_3 : solver_entail_wit_4_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_4 : solver_entail_wit_4_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_5_1 : solver_entail_wit_5_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_5_2 : solver_entail_wit_5_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_6_1 : solver_entail_wit_6_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_6_2 : solver_entail_wit_6_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_7_1 : solver_entail_wit_7_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_7_2 : solver_entail_wit_7_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_8_1 : solver_entail_wit_8_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_8_2 : solver_entail_wit_8_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_9_1 : solver_entail_wit_9_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_9_2 : solver_entail_wit_9_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_10_1 : solver_entail_wit_10_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_10_2 : solver_entail_wit_10_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_11_1 : solver_entail_wit_11_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_11_2 : solver_entail_wit_11_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_12_1 : solver_entail_wit_12_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_12_2 : solver_entail_wit_12_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_13_1 : solver_entail_wit_13_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_13_2 : solver_entail_wit_13_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_13_3 : solver_entail_wit_13_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_13_4 : solver_entail_wit_13_4 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
  proof_of_solver_return_wit_2 : solver_return_wit_2 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_goal
