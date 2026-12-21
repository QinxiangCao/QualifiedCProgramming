import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P048_1771C_hossam_and_trainees_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) ,
forall (PreH1 : (2 <= ((@Zlength Int) (a)))) (PreH2 : (((@Zlength Int) (a)) <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (a)))) -> ((1 <= (Znth i a (0 : Int))) ∧ ((Znth i a (0 : Int)) <= 1000000000)))) (PreH4 : (n = ((@Zlength Int) (a)))) ,
  ((( &( "pc" ) )) # Int |->_)
  ** (intArray.undef_full ( &( "primes" ) ) 4000)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full values n a)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) ,
forall (PreH1 : (2 <= ((@Zlength Int) (a)))) (PreH2 : (((@Zlength Int) (a)) <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (a)))) -> ((1 <= (Znth i a (0 : Int))) ∧ ((Znth i a (0 : Int)) <= 1000000000)))) (PreH4 : (n = ((@Zlength Int) (a)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** (ucharArray.full ( &( "composite" ) ) 31624 ((@repeat_Z Int) ((0 : Int)) (31624)))
  ** ((( &( "pc" ) )) # Int |-> ((0 : Int)))
  ** (intArray.undef_full ( &( "primes" ) ) 4000)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full values n a)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (i : Int) (pc : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (a)))) (PreH2 : (2 <= ((@Zlength Int) (a)))) (PreH3 : (((@Zlength Int) (a)) <= 100000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH5 : (2 <= i)) (PreH6 : (i <= 31624)) (PreH7 : (pc = ((@Zlength Int) (prime_data)))) (PreH8 : ((0 : Int) <= pc)) (PreH9 : (pc < 4000)) (PreH10 : (((@Zlength Int) (composite_data)) = 31624)) (PreH11 : (PrimePrefixTable2 i prime_data composite_data)) ,
  ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
|--
  “ (31623 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 31623) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (i : Int) (pc : Int) ,
forall (PreH1 : ((Znth i composite_data (0 : Int)) = (0 : Int))) (PreH2 : (i <= 31623)) (PreH3 : (n = ((@Zlength Int) (a)))) (PreH4 : (2 <= ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (a)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH7 : (2 <= i)) (PreH8 : (i <= 31624)) (PreH9 : (pc = ((@Zlength Int) (prime_data)))) (PreH10 : ((0 : Int) <= pc)) (PreH11 : (pc < 4000)) (PreH12 : (((@Zlength Int) (composite_data)) = 31624)) (PreH13 : (PrimePrefixTable2 i prime_data composite_data)) ,
  (intArray.full ( &( "primes" ) ) (pc + 1) (prime_data ++ (i :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "primes" ) ) (pc + 1) 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** (intArray.full values n a)
|--
  “ ((pc + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (pc + 1)) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (i : Int) (pc : Int) ,
forall (PreH1 : ((Znth i composite_data (0 : Int)) = (0 : Int))) (PreH2 : (i <= 31623)) (PreH3 : (n = ((@Zlength Int) (a)))) (PreH4 : (2 <= ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (a)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH7 : (2 <= i)) (PreH8 : (i <= 31624)) (PreH9 : (pc = ((@Zlength Int) (prime_data)))) (PreH10 : ((0 : Int) <= pc)) (PreH11 : (pc < 4000)) (PreH12 : (((@Zlength Int) (composite_data)) = 31624)) (PreH13 : (PrimePrefixTable2 i prime_data composite_data)) ,
  (intArray.full ( &( "primes" ) ) (pc + 1) (prime_data ++ (i :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "primes" ) ) (pc + 1) 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** (intArray.full values n a)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (i : Int) (pc : Int) ,
forall (PreH1 : ((Znth i composite_data (0 : Int)) = (0 : Int))) (PreH2 : (i <= 31623)) (PreH3 : (n = ((@Zlength Int) (a)))) (PreH4 : (2 <= ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (a)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH7 : (2 <= i)) (PreH8 : (i <= 31624)) (PreH9 : (pc = ((@Zlength Int) (prime_data)))) (PreH10 : ((0 : Int) <= pc)) (PreH11 : (pc < 4000)) (PreH12 : (((@Zlength Int) (composite_data)) = 31624)) (PreH13 : (PrimePrefixTable2 i prime_data composite_data)) ,
  (intArray.full ( &( "primes" ) ) (pc + 1) (prime_data ++ (i :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "primes" ) ) (pc + 1) 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "pc" ) )) # Int |-> ((pc + 1)))
  ** (intArray.full values n a)
|--
  “ ((i * i) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (i * i)) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (i : Int) (pc : Int) ,
forall (PreH1 : ((Znth i composite_data (0 : Int)) = (0 : Int))) (PreH2 : (i <= 31623)) (PreH3 : (n = ((@Zlength Int) (a)))) (PreH4 : (2 <= ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (a)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH7 : (2 <= i)) (PreH8 : (i <= 31624)) (PreH9 : (pc = ((@Zlength Int) (prime_data)))) (PreH10 : ((0 : Int) <= pc)) (PreH11 : (pc < 4000)) (PreH12 : (((@Zlength Int) (composite_data)) = 31624)) (PreH13 : (PrimePrefixTable2 i prime_data composite_data)) ,
  (intArray.full ( &( "primes" ) ) (pc + 1) (prime_data ++ (i :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "primes" ) ) (pc + 1) 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "pc" ) )) # Int |-> ((pc + 1)))
  ** (intArray.full values n a)
|--
  “ (31623 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 31623) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (i : Int) (pc : Int) ,
forall (PreH1 : ((i * i) <= 31623)) (PreH2 : ((Znth i composite_data (0 : Int)) = (0 : Int))) (PreH3 : (i <= 31623)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (2 <= ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (a)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH8 : (2 <= i)) (PreH9 : (i <= 31624)) (PreH10 : (pc = ((@Zlength Int) (prime_data)))) (PreH11 : ((0 : Int) <= pc)) (PreH12 : (pc < 4000)) (PreH13 : (((@Zlength Int) (composite_data)) = 31624)) (PreH14 : (PrimePrefixTable2 i prime_data composite_data)) ,
  ((( &( "j" ) )) # Int |->_)
  ** (intArray.full ( &( "primes" ) ) (pc + 1) (prime_data ++ (i :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "primes" ) ) (pc + 1) 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "pc" ) )) # Int |-> ((pc + 1)))
  ** (intArray.full values n a)
|--
  “ ((i * i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i * i)) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (i : Int) (pc : Int) (j : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (a)))) (PreH2 : (2 <= ((@Zlength Int) (a)))) (PreH3 : (((@Zlength Int) (a)) <= 100000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH5 : (2 <= i)) (PreH6 : (i <= 177)) (PreH7 : (pc = ((@Zlength Int) (prime_data)))) (PreH8 : (1 <= pc)) (PreH9 : (pc < 4000)) (PreH10 : ((i * i) <= j)) (PreH11 : (j <= (31623 + i))) (PreH12 : (((@Zlength Int) (composite_data)) = 31624)) (PreH13 : (PrimeMarkTable2 i j prime_data composite_data)) ,
  ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
|--
  “ (31623 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 31623) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (i : Int) (pc : Int) (j : Int) ,
forall (PreH1 : (j <= 31623)) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH6 : (2 <= i)) (PreH7 : (i <= 177)) (PreH8 : (pc = ((@Zlength Int) (prime_data)))) (PreH9 : (1 <= pc)) (PreH10 : (pc < 4000)) (PreH11 : ((i * i) <= j)) (PreH12 : (j <= (31623 + i))) (PreH13 : (((@Zlength Int) (composite_data)) = 31624)) (PreH14 : (PrimeMarkTable2 i j prime_data composite_data)) ,
  (ucharArray.full ( &( "composite" ) ) 31624 ((@replace_Znth Int) (j) (1) (composite_data)))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
|--
  “ ((j + i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + i)) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (i : Int) (pc : Int) (j : Int) ,
forall (PreH1 : (j <= 31623)) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH6 : (2 <= i)) (PreH7 : (i <= 177)) (PreH8 : (pc = ((@Zlength Int) (prime_data)))) (PreH9 : (1 <= pc)) (PreH10 : (pc < 4000)) (PreH11 : ((i * i) <= j)) (PreH12 : (j <= (31623 + i))) (PreH13 : (((@Zlength Int) (composite_data)) = 31624)) (PreH14 : (PrimeMarkTable2 i j prime_data composite_data)) ,
  ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (i : Int) (pc : Int) ,
forall (PreH1 : (i > 31623)) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH6 : (2 <= i)) (PreH7 : (i <= 31624)) (PreH8 : (pc = ((@Zlength Int) (prime_data)))) (PreH9 : ((0 : Int) <= pc)) (PreH10 : (pc < 4000)) (PreH11 : (((@Zlength Int) (composite_data)) = 31624)) (PreH12 : (PrimePrefixTable2 i prime_data composite_data)) ,
  ((( &( "factors" ) )) # Ptr |->_)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
|--
  “ ((n * 10) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n * 10)) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (i : Int) (pc : Int) ,
forall (PreH1 : (i > 31623)) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH6 : (2 <= i)) (PreH7 : (i <= 31624)) (PreH8 : (pc = ((@Zlength Int) (prime_data)))) (PreH9 : ((0 : Int) <= pc)) (PreH10 : (pc < 4000)) (PreH11 : (((@Zlength Int) (composite_data)) = 31624)) (PreH12 : (PrimePrefixTable2 i prime_data composite_data)) ,
  ((( &( "factors" ) )) # Ptr |->_)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
|--
  “ (10 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 10) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (i : Int) (pc : Int) (j : Int) ,
forall (PreH1 : (j > 31623)) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH6 : (2 <= i)) (PreH7 : (i <= 177)) (PreH8 : (pc = ((@Zlength Int) (prime_data)))) (PreH9 : (1 <= pc)) (PreH10 : (pc < 4000)) (PreH11 : ((i * i) <= j)) (PreH12 : (j <= (31623 + i))) (PreH13 : (((@Zlength Int) (composite_data)) = 31624)) (PreH14 : (PrimeMarkTable2 i j prime_data composite_data)) ,
  ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (i : Int) (pc : Int) (j : Int) ,
forall (PreH1 : (j > 31623)) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH6 : (2 <= i)) (PreH7 : (i <= 177)) (PreH8 : (pc = ((@Zlength Int) (prime_data)))) (PreH9 : (1 <= pc)) (PreH10 : (pc < 4000)) (PreH11 : ((i * i) <= j)) (PreH12 : (j <= (31623 + i))) (PreH13 : (((@Zlength Int) (composite_data)) = 31624)) (PreH14 : (PrimeMarkTable2 i j prime_data composite_data)) ,
  ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (i : Int) (pc : Int) ,
forall (PreH1 : ((i * i) > 31623)) (PreH2 : ((Znth i composite_data (0 : Int)) = (0 : Int))) (PreH3 : (i <= 31623)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (2 <= ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (a)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH8 : (2 <= i)) (PreH9 : (i <= 31624)) (PreH10 : (pc = ((@Zlength Int) (prime_data)))) (PreH11 : ((0 : Int) <= pc)) (PreH12 : (pc < 4000)) (PreH13 : (((@Zlength Int) (composite_data)) = 31624)) (PreH14 : (PrimePrefixTable2 i prime_data composite_data)) ,
  (intArray.full ( &( "primes" ) ) (pc + 1) (prime_data ++ (i :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "primes" ) ) (pc + 1) 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "pc" ) )) # Int |-> ((pc + 1)))
  ** (intArray.full values n a)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (i : Int) (pc : Int) ,
forall (PreH1 : ((i * i) > 31623)) (PreH2 : ((Znth i composite_data (0 : Int)) = (0 : Int))) (PreH3 : (i <= 31623)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (2 <= ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (a)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH8 : (2 <= i)) (PreH9 : (i <= 31624)) (PreH10 : (pc = ((@Zlength Int) (prime_data)))) (PreH11 : ((0 : Int) <= pc)) (PreH12 : (pc < 4000)) (PreH13 : (((@Zlength Int) (composite_data)) = 31624)) (PreH14 : (PrimePrefixTable2 i prime_data composite_data)) ,
  (intArray.full ( &( "primes" ) ) (pc + 1) (prime_data ++ (i :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "primes" ) ) (pc + 1) 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "pc" ) )) # Int |-> ((pc + 1)))
  ** (intArray.full values n a)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (i : Int) (pc : Int) ,
forall (PreH1 : ((Znth i composite_data (0 : Int)) ≠ (0 : Int))) (PreH2 : (i <= 31623)) (PreH3 : (n = ((@Zlength Int) (a)))) (PreH4 : (2 <= ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (a)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH7 : (2 <= i)) (PreH8 : (i <= 31624)) (PreH9 : (pc = ((@Zlength Int) (prime_data)))) (PreH10 : ((0 : Int) <= pc)) (PreH11 : (pc < 4000)) (PreH12 : (((@Zlength Int) (composite_data)) = 31624)) (PreH13 : (PrimePrefixTable2 i prime_data composite_data)) ,
  (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (i : Int) (pc : Int) ,
forall (PreH1 : ((Znth i composite_data (0 : Int)) ≠ (0 : Int))) (PreH2 : (i <= 31623)) (PreH3 : (n = ((@Zlength Int) (a)))) (PreH4 : (2 <= ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (a)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH7 : (2 <= i)) (PreH8 : (i <= 31624)) (PreH9 : (pc = ((@Zlength Int) (prime_data)))) (PreH10 : ((0 : Int) <= pc)) (PreH11 : (pc < 4000)) (PreH12 : (((@Zlength Int) (composite_data)) = 31624)) (PreH13 : (PrimePrefixTable2 i prime_data composite_data)) ,
  (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (i : Int) (pc : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (i > 31623)) (PreH3 : (n = ((@Zlength Int) (a)))) (PreH4 : (2 <= ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (a)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH7 : (2 <= i)) (PreH8 : (i <= 31624)) (PreH9 : (pc = ((@Zlength Int) (prime_data)))) (PreH10 : ((0 : Int) <= pc)) (PreH11 : (pc < 4000)) (PreH12 : (((@Zlength Int) (composite_data)) = 31624)) (PreH13 : (PrimePrefixTable2 i prime_data composite_data)) ,
  ((( &( "count" ) )) # Int |->_)
  ** (intArray.undef_full retval (n * 10))
  ** ((( &( "factors" ) )) # Ptr |-> (retval))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (i : Int) (pc : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (i > 31623)) (PreH3 : (n = ((@Zlength Int) (a)))) (PreH4 : (2 <= ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (a)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH7 : (2 <= i)) (PreH8 : (i <= 31624)) (PreH9 : (pc = ((@Zlength Int) (prime_data)))) (PreH10 : ((0 : Int) <= pc)) (PreH11 : (pc < 4000)) (PreH12 : (((@Zlength Int) (composite_data)) = 31624)) (PreH13 : (PrimePrefixTable2 i prime_data composite_data)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.undef_full retval (n * 10))
  ** ((( &( "factors" ) )) # Ptr |-> (retval))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (pc : Int) (count : Int) (factors : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (pc = ((@Zlength Int) (prime_data)))) (PreH9 : ((0 : Int) <= pc)) (PreH10 : (pc < 4000)) (PreH11 : (((@Zlength Int) (composite_data)) = 31624)) (PreH12 : (count = ((@Zlength Int) (factor_data)))) (PreH13 : ((0 : Int) <= count)) (PreH14 : (count <= (i * 10))) (PreH15 : (CompletePrimeTable prime_data)) (PreH16 : (PrimeFactorBagPrefix a i factor_data)) ,
  ((( &( "j" ) )) # Int |->_)
  ** (intArray.full values n a)
  ** ((( &( "x" ) )) # Int |-> ((Znth i a (0 : Int))))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "factors" ) )) # Ptr |-> (factors))
  ** (intArray.full factors count factor_data)
  ** (intArray.undef_seg factors count (n * 10))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) (factors : Int) ,
forall (PreH1 : (j < pc)) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= pc)) (PreH10 : (1 <= x)) (PreH11 : (x <= 1000000000)) (PreH12 : (pc = ((@Zlength Int) (prime_data)))) (PreH13 : ((0 : Int) <= pc)) (PreH14 : (pc < 4000)) (PreH15 : (((@Zlength Int) (composite_data)) = 31624)) (PreH16 : (count = ((@Zlength Int) (factor_data)))) (PreH17 : ((0 : Int) <= count)) (PreH18 : (count <= ((i * 10) + 9))) (PreH19 : (CompletePrimeTable prime_data)) (PreH20 : (FactorScanState a prime_data i j x factor_data)) (PreH21 : (FactorScanState2 a prime_data i j x factor_data)) (PreH22 : (FactorAppendCapacity prime_data i j x count)) ,
  (intArray.full ( &( "primes" ) ) pc prime_data)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (intArray.full values n a)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "factors" ) )) # Ptr |-> (factors))
  ** (intArray.full factors count factor_data)
  ** (intArray.undef_seg factors count (n * 10))
|--
  “ (((Znth j prime_data (0 : Int)) * (Znth j prime_data (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth j prime_data (0 : Int)) * (Znth j prime_data (0 : Int)))) ”
) ∨
(
forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) (factors : Int) ,
forall (PreH1 : (j < pc)) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= pc)) (PreH10 : (1 <= x)) (PreH11 : (x <= 1000000000)) (PreH12 : (pc = ((@Zlength Int) (prime_data)))) (PreH13 : ((0 : Int) <= pc)) (PreH14 : (pc < 4000)) (PreH15 : (((@Zlength Int) (composite_data)) = 31624)) (PreH16 : (count = ((@Zlength Int) (factor_data)))) (PreH17 : ((0 : Int) <= count)) (PreH18 : (count <= ((i * 10) + 9))) (PreH19 : (CompletePrimeTable prime_data)) (PreH20 : (FactorScanState a prime_data i j x factor_data)) (PreH21 : (FactorScanState2 a prime_data i j x factor_data)) (PreH22 : (FactorAppendCapacity prime_data i j x count)) ,
  (intArray.full ( &( "primes" ) ) pc prime_data)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (intArray.full values n a)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "factors" ) )) # Ptr |-> (factors))
  ** (intArray.full factors count factor_data)
  ** (intArray.undef_seg factors count (n * 10))
|--
  “ (((Znth j prime_data (0 : Int)) * (Znth j prime_data (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth j prime_data (0 : Int)) * (Znth j prime_data (0 : Int)))) ”
)

noncomputable def solver_safety_wit_23_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) (factors : Int) ,
forall (PreH1 : (j < pc)) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= pc)) (PreH10 : (1 <= x)) (PreH11 : (x <= 1000000000)) (PreH12 : (pc = ((@Zlength Int) (prime_data)))) (PreH13 : ((0 : Int) <= pc)) (PreH14 : (pc < 4000)) (PreH15 : (((@Zlength Int) (composite_data)) = 31624)) (PreH16 : (count = ((@Zlength Int) (factor_data)))) (PreH17 : ((0 : Int) <= count)) (PreH18 : (count <= ((i * 10) + 9))) (PreH19 : (CompletePrimeTable prime_data)) (PreH20 : (FactorScanState a prime_data i j x factor_data)) (PreH21 : (FactorScanState2 a prime_data i j x factor_data)) (PreH22 : (FactorAppendCapacity prime_data i j x count)) ,
  (intArray.full ( &( "primes" ) ) pc prime_data)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (intArray.full values n a)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "factors" ) )) # Ptr |-> (factors))
  ** (intArray.full factors count factor_data)
  ** (intArray.undef_seg factors count (n * 10))
|--
  “ (((Znth j prime_data (0 : Int)) * (Znth j prime_data (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_23_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) (factors : Int) ,
forall (PreH1 : (j < pc)) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= pc)) (PreH10 : (1 <= x)) (PreH11 : (x <= 1000000000)) (PreH12 : (pc = ((@Zlength Int) (prime_data)))) (PreH13 : ((0 : Int) <= pc)) (PreH14 : (pc < 4000)) (PreH15 : (((@Zlength Int) (composite_data)) = 31624)) (PreH16 : (count = ((@Zlength Int) (factor_data)))) (PreH17 : ((0 : Int) <= count)) (PreH18 : (count <= ((i * 10) + 9))) (PreH19 : (CompletePrimeTable prime_data)) (PreH20 : (FactorScanState a prime_data i j x factor_data)) (PreH21 : (FactorScanState2 a prime_data i j x factor_data)) (PreH22 : (FactorAppendCapacity prime_data i j x count)) ,
  (intArray.full ( &( "primes" ) ) pc prime_data)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (intArray.full values n a)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "factors" ) )) # Ptr |-> (factors))
  ** (intArray.full factors count factor_data)
  ** (intArray.undef_seg factors count (n * 10))
|--
  “ ((-9223372036854775808) <= ((Znth j prime_data (0 : Int)) * (Znth j prime_data (0 : Int)))) ”

noncomputable def solver_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) (factors : Int) ,
forall (PreH1 : (((Znth j prime_data (0 : Int)) * (Znth j prime_data (0 : Int))) <= x)) (PreH2 : (j < pc)) (PreH3 : (n = ((@Zlength Int) (a)))) (PreH4 : (2 <= ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (a)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= pc)) (PreH11 : (1 <= x)) (PreH12 : (x <= 1000000000)) (PreH13 : (pc = ((@Zlength Int) (prime_data)))) (PreH14 : ((0 : Int) <= pc)) (PreH15 : (pc < 4000)) (PreH16 : (((@Zlength Int) (composite_data)) = 31624)) (PreH17 : (count = ((@Zlength Int) (factor_data)))) (PreH18 : ((0 : Int) <= count)) (PreH19 : (count <= ((i * 10) + 9))) (PreH20 : (CompletePrimeTable prime_data)) (PreH21 : (FactorScanState a prime_data i j x factor_data)) (PreH22 : (FactorScanState2 a prime_data i j x factor_data)) (PreH23 : (FactorAppendCapacity prime_data i j x count)) ,
  (intArray.full ( &( "primes" ) ) pc prime_data)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (intArray.full values n a)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "factors" ) )) # Ptr |-> (factors))
  ** (intArray.full factors count factor_data)
  ** (intArray.undef_seg factors count (n * 10))
|--
  “ ((x ≠ (INT_MIN)) ∨ ((Znth j prime_data (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth j prime_data (0 : Int)) ≠ (0 : Int)) ”
) ∨
(
forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) (factors : Int) ,
forall (PreH1 : (((Znth j prime_data (0 : Int)) * (Znth j prime_data (0 : Int))) <= x)) (PreH2 : (j < pc)) (PreH3 : (n = ((@Zlength Int) (a)))) (PreH4 : (2 <= ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (a)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= pc)) (PreH11 : (1 <= x)) (PreH12 : (x <= 1000000000)) (PreH13 : (pc = ((@Zlength Int) (prime_data)))) (PreH14 : ((0 : Int) <= pc)) (PreH15 : (pc < 4000)) (PreH16 : (((@Zlength Int) (composite_data)) = 31624)) (PreH17 : (count = ((@Zlength Int) (factor_data)))) (PreH18 : ((0 : Int) <= count)) (PreH19 : (count <= ((i * 10) + 9))) (PreH20 : (CompletePrimeTable prime_data)) (PreH21 : (FactorScanState a prime_data i j x factor_data)) (PreH22 : (FactorScanState2 a prime_data i j x factor_data)) (PreH23 : (FactorAppendCapacity prime_data i j x count)) ,
  (intArray.full ( &( "primes" ) ) pc prime_data)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (intArray.full values n a)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "factors" ) )) # Ptr |-> (factors))
  ** (intArray.full factors count factor_data)
  ** (intArray.undef_seg factors count (n * 10))
|--
  “ ((x ≠ (INT_MIN)) ∨ ((Znth j prime_data (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth j prime_data (0 : Int)) ≠ (0 : Int)) ”
)

noncomputable def solver_safety_wit_24_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) (factors : Int) ,
forall (PreH1 : (((Znth j prime_data (0 : Int)) * (Znth j prime_data (0 : Int))) <= x)) (PreH2 : (j < pc)) (PreH3 : (n = ((@Zlength Int) (a)))) (PreH4 : (2 <= ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (a)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= pc)) (PreH11 : (1 <= x)) (PreH12 : (x <= 1000000000)) (PreH13 : (pc = ((@Zlength Int) (prime_data)))) (PreH14 : ((0 : Int) <= pc)) (PreH15 : (pc < 4000)) (PreH16 : (((@Zlength Int) (composite_data)) = 31624)) (PreH17 : (count = ((@Zlength Int) (factor_data)))) (PreH18 : ((0 : Int) <= count)) (PreH19 : (count <= ((i * 10) + 9))) (PreH20 : (CompletePrimeTable prime_data)) (PreH21 : (FactorScanState a prime_data i j x factor_data)) (PreH22 : (FactorScanState2 a prime_data i j x factor_data)) (PreH23 : (FactorAppendCapacity prime_data i j x count)) ,
  (intArray.full ( &( "primes" ) ) pc prime_data)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (intArray.full values n a)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "factors" ) )) # Ptr |-> (factors))
  ** (intArray.full factors count factor_data)
  ** (intArray.undef_seg factors count (n * 10))
|--
  “ ((x ≠ (INT_MIN)) ∨ ((Znth j prime_data (0 : Int)) ≠ (-1))) ”

noncomputable def solver_safety_wit_24_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) (factors : Int) ,
forall (PreH1 : (((Znth j prime_data (0 : Int)) * (Znth j prime_data (0 : Int))) <= x)) (PreH2 : (j < pc)) (PreH3 : (n = ((@Zlength Int) (a)))) (PreH4 : (2 <= ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (a)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= pc)) (PreH11 : (1 <= x)) (PreH12 : (x <= 1000000000)) (PreH13 : (pc = ((@Zlength Int) (prime_data)))) (PreH14 : ((0 : Int) <= pc)) (PreH15 : (pc < 4000)) (PreH16 : (((@Zlength Int) (composite_data)) = 31624)) (PreH17 : (count = ((@Zlength Int) (factor_data)))) (PreH18 : ((0 : Int) <= count)) (PreH19 : (count <= ((i * 10) + 9))) (PreH20 : (CompletePrimeTable prime_data)) (PreH21 : (FactorScanState a prime_data i j x factor_data)) (PreH22 : (FactorScanState2 a prime_data i j x factor_data)) (PreH23 : (FactorAppendCapacity prime_data i j x count)) ,
  (intArray.full ( &( "primes" ) ) pc prime_data)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (intArray.full values n a)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "factors" ) )) # Ptr |-> (factors))
  ** (intArray.full factors count factor_data)
  ** (intArray.undef_seg factors count (n * 10))
|--
  “ ((Znth j prime_data (0 : Int)) ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) (factors : Int) ,
forall (PreH1 : (((Znth j prime_data (0 : Int)) * (Znth j prime_data (0 : Int))) <= x)) (PreH2 : (j < pc)) (PreH3 : (n = ((@Zlength Int) (a)))) (PreH4 : (2 <= ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (a)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= pc)) (PreH11 : (1 <= x)) (PreH12 : (x <= 1000000000)) (PreH13 : (pc = ((@Zlength Int) (prime_data)))) (PreH14 : ((0 : Int) <= pc)) (PreH15 : (pc < 4000)) (PreH16 : (((@Zlength Int) (composite_data)) = 31624)) (PreH17 : (count = ((@Zlength Int) (factor_data)))) (PreH18 : ((0 : Int) <= count)) (PreH19 : (count <= ((i * 10) + 9))) (PreH20 : (CompletePrimeTable prime_data)) (PreH21 : (FactorScanState a prime_data i j x factor_data)) (PreH22 : (FactorScanState2 a prime_data i j x factor_data)) (PreH23 : (FactorAppendCapacity prime_data i j x count)) ,
  (intArray.full ( &( "primes" ) ) pc prime_data)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (intArray.full values n a)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "factors" ) )) # Ptr |-> (factors))
  ** (intArray.full factors count factor_data)
  ** (intArray.undef_seg factors count (n * 10))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) (factors : Int) ,
forall (PreH1 : ((Z.rem x (Znth j prime_data (0 : Int))) = (0 : Int))) (PreH2 : (((Znth j prime_data (0 : Int)) * (Znth j prime_data (0 : Int))) <= x)) (PreH3 : (j < pc)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (2 <= ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (a)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= pc)) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000000)) (PreH14 : (pc = ((@Zlength Int) (prime_data)))) (PreH15 : ((0 : Int) <= pc)) (PreH16 : (pc < 4000)) (PreH17 : (((@Zlength Int) (composite_data)) = 31624)) (PreH18 : (count = ((@Zlength Int) (factor_data)))) (PreH19 : ((0 : Int) <= count)) (PreH20 : (count <= ((i * 10) + 9))) (PreH21 : (CompletePrimeTable prime_data)) (PreH22 : (FactorScanState a prime_data i j x factor_data)) (PreH23 : (FactorScanState2 a prime_data i j x factor_data)) (PreH24 : (FactorAppendCapacity prime_data i j x count)) ,
  (intArray.full factors (count + 1) (factor_data ++ ((Znth j prime_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg factors (count + 1) (n * 10))
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (intArray.full values n a)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "factors" ) )) # Ptr |-> (factors))
|--
  “ ((count + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (count + 1)) ”

noncomputable def solver_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) (factors : Int) ,
forall (PreH1 : ((Z.rem x (Znth j prime_data (0 : Int))) = (0 : Int))) (PreH2 : (((Znth j prime_data (0 : Int)) * (Znth j prime_data (0 : Int))) <= x)) (PreH3 : (j < pc)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (2 <= ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (a)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= pc)) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000000)) (PreH14 : (pc = ((@Zlength Int) (prime_data)))) (PreH15 : ((0 : Int) <= pc)) (PreH16 : (pc < 4000)) (PreH17 : (((@Zlength Int) (composite_data)) = 31624)) (PreH18 : (count = ((@Zlength Int) (factor_data)))) (PreH19 : ((0 : Int) <= count)) (PreH20 : (count <= ((i * 10) + 9))) (PreH21 : (CompletePrimeTable prime_data)) (PreH22 : (FactorScanState a prime_data i j x factor_data)) (PreH23 : (FactorScanState2 a prime_data i j x factor_data)) (PreH24 : (FactorAppendCapacity prime_data i j x count)) ,
  (intArray.full factors (count + 1) (factor_data ++ ((Znth j prime_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg factors (count + 1) (n * 10))
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (intArray.full values n a)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "factors" ) )) # Ptr |-> (factors))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) (factors : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (a)))) (PreH2 : (2 <= ((@Zlength Int) (a)))) (PreH3 : (((@Zlength Int) (a)) <= 100000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j < pc)) (PreH9 : (1 <= x)) (PreH10 : (x <= 1000000000)) (PreH11 : (pc = ((@Zlength Int) (prime_data)))) (PreH12 : ((0 : Int) <= pc)) (PreH13 : (pc < 4000)) (PreH14 : (((@Zlength Int) (composite_data)) = 31624)) (PreH15 : (count = ((@Zlength Int) (factor_data)))) (PreH16 : (1 <= count)) (PreH17 : (count <= ((i * 10) + 9))) (PreH18 : (CompletePrimeTable prime_data)) (PreH19 : (FactorDivideState a prime_data i j x factor_data)) (PreH20 : (FactorDivideState2 a prime_data i j x factor_data)) ,
  (intArray.full ( &( "primes" ) ) pc prime_data)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (intArray.full values n a)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "factors" ) )) # Ptr |-> (factors))
  ** (intArray.full factors count factor_data)
  ** (intArray.undef_seg factors count (n * 10))
|--
  “ ((x ≠ (INT_MIN)) ∨ ((Znth j prime_data (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth j prime_data (0 : Int)) ≠ (0 : Int)) ”
) ∨
(
forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) (factors : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (a)))) (PreH2 : (2 <= ((@Zlength Int) (a)))) (PreH3 : (((@Zlength Int) (a)) <= 100000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j < pc)) (PreH9 : (1 <= x)) (PreH10 : (x <= 1000000000)) (PreH11 : (pc = ((@Zlength Int) (prime_data)))) (PreH12 : ((0 : Int) <= pc)) (PreH13 : (pc < 4000)) (PreH14 : (((@Zlength Int) (composite_data)) = 31624)) (PreH15 : (count = ((@Zlength Int) (factor_data)))) (PreH16 : (1 <= count)) (PreH17 : (count <= ((i * 10) + 9))) (PreH18 : (CompletePrimeTable prime_data)) (PreH19 : (FactorDivideState a prime_data i j x factor_data)) (PreH20 : (FactorDivideState2 a prime_data i j x factor_data)) ,
  (intArray.full ( &( "primes" ) ) pc prime_data)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (intArray.full values n a)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "factors" ) )) # Ptr |-> (factors))
  ** (intArray.full factors count factor_data)
  ** (intArray.undef_seg factors count (n * 10))
|--
  “ ((x ≠ (INT_MIN)) ∨ ((Znth j prime_data (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth j prime_data (0 : Int)) ≠ (0 : Int)) ”
)

noncomputable def solver_safety_wit_28_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) (factors : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (a)))) (PreH2 : (2 <= ((@Zlength Int) (a)))) (PreH3 : (((@Zlength Int) (a)) <= 100000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j < pc)) (PreH9 : (1 <= x)) (PreH10 : (x <= 1000000000)) (PreH11 : (pc = ((@Zlength Int) (prime_data)))) (PreH12 : ((0 : Int) <= pc)) (PreH13 : (pc < 4000)) (PreH14 : (((@Zlength Int) (composite_data)) = 31624)) (PreH15 : (count = ((@Zlength Int) (factor_data)))) (PreH16 : (1 <= count)) (PreH17 : (count <= ((i * 10) + 9))) (PreH18 : (CompletePrimeTable prime_data)) (PreH19 : (FactorDivideState a prime_data i j x factor_data)) (PreH20 : (FactorDivideState2 a prime_data i j x factor_data)) ,
  (intArray.full ( &( "primes" ) ) pc prime_data)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (intArray.full values n a)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "factors" ) )) # Ptr |-> (factors))
  ** (intArray.full factors count factor_data)
  ** (intArray.undef_seg factors count (n * 10))
|--
  “ ((x ≠ (INT_MIN)) ∨ ((Znth j prime_data (0 : Int)) ≠ (-1))) ”

noncomputable def solver_safety_wit_28_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) (factors : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (a)))) (PreH2 : (2 <= ((@Zlength Int) (a)))) (PreH3 : (((@Zlength Int) (a)) <= 100000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j < pc)) (PreH9 : (1 <= x)) (PreH10 : (x <= 1000000000)) (PreH11 : (pc = ((@Zlength Int) (prime_data)))) (PreH12 : ((0 : Int) <= pc)) (PreH13 : (pc < 4000)) (PreH14 : (((@Zlength Int) (composite_data)) = 31624)) (PreH15 : (count = ((@Zlength Int) (factor_data)))) (PreH16 : (1 <= count)) (PreH17 : (count <= ((i * 10) + 9))) (PreH18 : (CompletePrimeTable prime_data)) (PreH19 : (FactorDivideState a prime_data i j x factor_data)) (PreH20 : (FactorDivideState2 a prime_data i j x factor_data)) ,
  (intArray.full ( &( "primes" ) ) pc prime_data)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (intArray.full values n a)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "factors" ) )) # Ptr |-> (factors))
  ** (intArray.full factors count factor_data)
  ** (intArray.undef_seg factors count (n * 10))
|--
  “ ((Znth j prime_data (0 : Int)) ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) (factors : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (a)))) (PreH2 : (2 <= ((@Zlength Int) (a)))) (PreH3 : (((@Zlength Int) (a)) <= 100000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j < pc)) (PreH9 : (1 <= x)) (PreH10 : (x <= 1000000000)) (PreH11 : (pc = ((@Zlength Int) (prime_data)))) (PreH12 : ((0 : Int) <= pc)) (PreH13 : (pc < 4000)) (PreH14 : (((@Zlength Int) (composite_data)) = 31624)) (PreH15 : (count = ((@Zlength Int) (factor_data)))) (PreH16 : (1 <= count)) (PreH17 : (count <= ((i * 10) + 9))) (PreH18 : (CompletePrimeTable prime_data)) (PreH19 : (FactorDivideState a prime_data i j x factor_data)) (PreH20 : (FactorDivideState2 a prime_data i j x factor_data)) ,
  (intArray.full ( &( "primes" ) ) pc prime_data)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (intArray.full values n a)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "factors" ) )) # Ptr |-> (factors))
  ** (intArray.full factors count factor_data)
  ** (intArray.undef_seg factors count (n * 10))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) (factors : Int) ,
forall (PreH1 : ((Z.rem x (Znth j prime_data (0 : Int))) = (0 : Int))) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j < pc)) (PreH10 : (1 <= x)) (PreH11 : (x <= 1000000000)) (PreH12 : (pc = ((@Zlength Int) (prime_data)))) (PreH13 : ((0 : Int) <= pc)) (PreH14 : (pc < 4000)) (PreH15 : (((@Zlength Int) (composite_data)) = 31624)) (PreH16 : (count = ((@Zlength Int) (factor_data)))) (PreH17 : (1 <= count)) (PreH18 : (count <= ((i * 10) + 9))) (PreH19 : (CompletePrimeTable prime_data)) (PreH20 : (FactorDivideState a prime_data i j x factor_data)) (PreH21 : (FactorDivideState2 a prime_data i j x factor_data)) ,
  (intArray.full ( &( "primes" ) ) pc prime_data)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (intArray.full values n a)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "factors" ) )) # Ptr |-> (factors))
  ** (intArray.full factors count factor_data)
  ** (intArray.undef_seg factors count (n * 10))
|--
  “ ((x ≠ (INT_MIN)) ∨ ((Znth j prime_data (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth j prime_data (0 : Int)) ≠ (0 : Int)) ”
) ∨
(
forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) (factors : Int) ,
forall (PreH1 : ((Z.rem x (Znth j prime_data (0 : Int))) = (0 : Int))) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j < pc)) (PreH10 : (1 <= x)) (PreH11 : (x <= 1000000000)) (PreH12 : (pc = ((@Zlength Int) (prime_data)))) (PreH13 : ((0 : Int) <= pc)) (PreH14 : (pc < 4000)) (PreH15 : (((@Zlength Int) (composite_data)) = 31624)) (PreH16 : (count = ((@Zlength Int) (factor_data)))) (PreH17 : (1 <= count)) (PreH18 : (count <= ((i * 10) + 9))) (PreH19 : (CompletePrimeTable prime_data)) (PreH20 : (FactorDivideState a prime_data i j x factor_data)) (PreH21 : (FactorDivideState2 a prime_data i j x factor_data)) ,
  (intArray.full ( &( "primes" ) ) pc prime_data)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (intArray.full values n a)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "factors" ) )) # Ptr |-> (factors))
  ** (intArray.full factors count factor_data)
  ** (intArray.undef_seg factors count (n * 10))
|--
  “ ((x ≠ (INT_MIN)) ∨ ((Znth j prime_data (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth j prime_data (0 : Int)) ≠ (0 : Int)) ”
)

noncomputable def solver_safety_wit_30_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) (factors : Int) ,
forall (PreH1 : ((Z.rem x (Znth j prime_data (0 : Int))) = (0 : Int))) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j < pc)) (PreH10 : (1 <= x)) (PreH11 : (x <= 1000000000)) (PreH12 : (pc = ((@Zlength Int) (prime_data)))) (PreH13 : ((0 : Int) <= pc)) (PreH14 : (pc < 4000)) (PreH15 : (((@Zlength Int) (composite_data)) = 31624)) (PreH16 : (count = ((@Zlength Int) (factor_data)))) (PreH17 : (1 <= count)) (PreH18 : (count <= ((i * 10) + 9))) (PreH19 : (CompletePrimeTable prime_data)) (PreH20 : (FactorDivideState a prime_data i j x factor_data)) (PreH21 : (FactorDivideState2 a prime_data i j x factor_data)) ,
  (intArray.full ( &( "primes" ) ) pc prime_data)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (intArray.full values n a)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "factors" ) )) # Ptr |-> (factors))
  ** (intArray.full factors count factor_data)
  ** (intArray.undef_seg factors count (n * 10))
|--
  “ ((x ≠ (INT_MIN)) ∨ ((Znth j prime_data (0 : Int)) ≠ (-1))) ”

noncomputable def solver_safety_wit_30_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) (factors : Int) ,
forall (PreH1 : ((Z.rem x (Znth j prime_data (0 : Int))) = (0 : Int))) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j < pc)) (PreH10 : (1 <= x)) (PreH11 : (x <= 1000000000)) (PreH12 : (pc = ((@Zlength Int) (prime_data)))) (PreH13 : ((0 : Int) <= pc)) (PreH14 : (pc < 4000)) (PreH15 : (((@Zlength Int) (composite_data)) = 31624)) (PreH16 : (count = ((@Zlength Int) (factor_data)))) (PreH17 : (1 <= count)) (PreH18 : (count <= ((i * 10) + 9))) (PreH19 : (CompletePrimeTable prime_data)) (PreH20 : (FactorDivideState a prime_data i j x factor_data)) (PreH21 : (FactorDivideState2 a prime_data i j x factor_data)) ,
  (intArray.full ( &( "primes" ) ) pc prime_data)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (intArray.full values n a)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "factors" ) )) # Ptr |-> (factors))
  ** (intArray.full factors count factor_data)
  ** (intArray.undef_seg factors count (n * 10))
|--
  “ ((Znth j prime_data (0 : Int)) ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) (factors : Int) ,
forall (PreH1 : ((Z.rem x (Znth j prime_data (0 : Int))) ≠ (0 : Int))) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j < pc)) (PreH10 : (1 <= x)) (PreH11 : (x <= 1000000000)) (PreH12 : (pc = ((@Zlength Int) (prime_data)))) (PreH13 : ((0 : Int) <= pc)) (PreH14 : (pc < 4000)) (PreH15 : (((@Zlength Int) (composite_data)) = 31624)) (PreH16 : (count = ((@Zlength Int) (factor_data)))) (PreH17 : (1 <= count)) (PreH18 : (count <= ((i * 10) + 9))) (PreH19 : (CompletePrimeTable prime_data)) (PreH20 : (FactorDivideState a prime_data i j x factor_data)) (PreH21 : (FactorDivideState2 a prime_data i j x factor_data)) ,
  (intArray.full ( &( "primes" ) ) pc prime_data)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (intArray.full values n a)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "factors" ) )) # Ptr |-> (factors))
  ** (intArray.full factors count factor_data)
  ** (intArray.undef_seg factors count (n * 10))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) (factors : Int) ,
forall (PreH1 : ((Z.rem x (Znth j prime_data (0 : Int))) ≠ (0 : Int))) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j < pc)) (PreH10 : (1 <= x)) (PreH11 : (x <= 1000000000)) (PreH12 : (pc = ((@Zlength Int) (prime_data)))) (PreH13 : ((0 : Int) <= pc)) (PreH14 : (pc < 4000)) (PreH15 : (((@Zlength Int) (composite_data)) = 31624)) (PreH16 : (count = ((@Zlength Int) (factor_data)))) (PreH17 : (1 <= count)) (PreH18 : (count <= ((i * 10) + 9))) (PreH19 : (CompletePrimeTable prime_data)) (PreH20 : (FactorDivideState a prime_data i j x factor_data)) (PreH21 : (FactorDivideState2 a prime_data i j x factor_data)) ,
  (intArray.full ( &( "primes" ) ) pc prime_data)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (intArray.full values n a)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "factors" ) )) # Ptr |-> (factors))
  ** (intArray.full factors count factor_data)
  ** (intArray.undef_seg factors count (n * 10))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) (factors : Int) ,
forall (PreH1 : ((Z.rem x (Znth j prime_data (0 : Int))) ≠ (0 : Int))) (PreH2 : (((Znth j prime_data (0 : Int)) * (Znth j prime_data (0 : Int))) <= x)) (PreH3 : (j < pc)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (2 <= ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (a)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= pc)) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000000)) (PreH14 : (pc = ((@Zlength Int) (prime_data)))) (PreH15 : ((0 : Int) <= pc)) (PreH16 : (pc < 4000)) (PreH17 : (((@Zlength Int) (composite_data)) = 31624)) (PreH18 : (count = ((@Zlength Int) (factor_data)))) (PreH19 : ((0 : Int) <= count)) (PreH20 : (count <= ((i * 10) + 9))) (PreH21 : (CompletePrimeTable prime_data)) (PreH22 : (FactorScanState a prime_data i j x factor_data)) (PreH23 : (FactorScanState2 a prime_data i j x factor_data)) (PreH24 : (FactorAppendCapacity prime_data i j x count)) ,
  (intArray.full ( &( "primes" ) ) pc prime_data)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (intArray.full values n a)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "factors" ) )) # Ptr |-> (factors))
  ** (intArray.full factors count factor_data)
  ** (intArray.undef_seg factors count (n * 10))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) (factors : Int) ,
forall (PreH1 : ((Z.rem x (Znth j prime_data (0 : Int))) ≠ (0 : Int))) (PreH2 : (((Znth j prime_data (0 : Int)) * (Znth j prime_data (0 : Int))) <= x)) (PreH3 : (j < pc)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (2 <= ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (a)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= pc)) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000000)) (PreH14 : (pc = ((@Zlength Int) (prime_data)))) (PreH15 : ((0 : Int) <= pc)) (PreH16 : (pc < 4000)) (PreH17 : (((@Zlength Int) (composite_data)) = 31624)) (PreH18 : (count = ((@Zlength Int) (factor_data)))) (PreH19 : ((0 : Int) <= count)) (PreH20 : (count <= ((i * 10) + 9))) (PreH21 : (CompletePrimeTable prime_data)) (PreH22 : (FactorScanState a prime_data i j x factor_data)) (PreH23 : (FactorScanState2 a prime_data i j x factor_data)) (PreH24 : (FactorAppendCapacity prime_data i j x count)) ,
  (intArray.full ( &( "primes" ) ) pc prime_data)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (intArray.full values n a)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "factors" ) )) # Ptr |-> (factors))
  ** (intArray.full factors count factor_data)
  ** (intArray.undef_seg factors count (n * 10))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) (factors : Int) ,
forall (PreH1 : (j >= pc)) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= pc)) (PreH10 : (1 <= x)) (PreH11 : (x <= 1000000000)) (PreH12 : (pc = ((@Zlength Int) (prime_data)))) (PreH13 : ((0 : Int) <= pc)) (PreH14 : (pc < 4000)) (PreH15 : (((@Zlength Int) (composite_data)) = 31624)) (PreH16 : (count = ((@Zlength Int) (factor_data)))) (PreH17 : ((0 : Int) <= count)) (PreH18 : (count <= ((i * 10) + 9))) (PreH19 : (CompletePrimeTable prime_data)) (PreH20 : (FactorScanState a prime_data i j x factor_data)) (PreH21 : (FactorScanState2 a prime_data i j x factor_data)) (PreH22 : (FactorAppendCapacity prime_data i j x count)) ,
  ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "factors" ) )) # Ptr |-> (factors))
  ** (intArray.full factors count factor_data)
  ** (intArray.undef_seg factors count (n * 10))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) (factors : Int) ,
forall (PreH1 : (((Znth j prime_data (0 : Int)) * (Znth j prime_data (0 : Int))) > x)) (PreH2 : (j < pc)) (PreH3 : (n = ((@Zlength Int) (a)))) (PreH4 : (2 <= ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (a)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= pc)) (PreH11 : (1 <= x)) (PreH12 : (x <= 1000000000)) (PreH13 : (pc = ((@Zlength Int) (prime_data)))) (PreH14 : ((0 : Int) <= pc)) (PreH15 : (pc < 4000)) (PreH16 : (((@Zlength Int) (composite_data)) = 31624)) (PreH17 : (count = ((@Zlength Int) (factor_data)))) (PreH18 : ((0 : Int) <= count)) (PreH19 : (count <= ((i * 10) + 9))) (PreH20 : (CompletePrimeTable prime_data)) (PreH21 : (FactorScanState a prime_data i j x factor_data)) (PreH22 : (FactorScanState2 a prime_data i j x factor_data)) (PreH23 : (FactorAppendCapacity prime_data i j x count)) ,
  (intArray.full ( &( "primes" ) ) pc prime_data)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (intArray.full values n a)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "factors" ) )) # Ptr |-> (factors))
  ** (intArray.full factors count factor_data)
  ** (intArray.undef_seg factors count (n * 10))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) (factors : Int) ,
forall (PreH1 : (x > 1)) (PreH2 : (j >= pc)) (PreH3 : (n = ((@Zlength Int) (a)))) (PreH4 : (2 <= ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (a)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= pc)) (PreH11 : (1 <= x)) (PreH12 : (x <= 1000000000)) (PreH13 : (pc = ((@Zlength Int) (prime_data)))) (PreH14 : ((0 : Int) <= pc)) (PreH15 : (pc < 4000)) (PreH16 : (((@Zlength Int) (composite_data)) = 31624)) (PreH17 : (count = ((@Zlength Int) (factor_data)))) (PreH18 : ((0 : Int) <= count)) (PreH19 : (count <= ((i * 10) + 9))) (PreH20 : (CompletePrimeTable prime_data)) (PreH21 : (FactorScanState a prime_data i j x factor_data)) (PreH22 : (FactorScanState2 a prime_data i j x factor_data)) (PreH23 : (FactorAppendCapacity prime_data i j x count)) ,
  (intArray.full factors (count + 1) (factor_data ++ (x :: (@List.nil Int))))
  ** (intArray.undef_seg factors (count + 1) (n * 10))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "factors" ) )) # Ptr |-> (factors))
|--
  “ ((count + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (count + 1)) ”

noncomputable def solver_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) (factors : Int) ,
forall (PreH1 : (x > 1)) (PreH2 : (j >= pc)) (PreH3 : (n = ((@Zlength Int) (a)))) (PreH4 : (2 <= ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (a)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= pc)) (PreH11 : (1 <= x)) (PreH12 : (x <= 1000000000)) (PreH13 : (pc = ((@Zlength Int) (prime_data)))) (PreH14 : ((0 : Int) <= pc)) (PreH15 : (pc < 4000)) (PreH16 : (((@Zlength Int) (composite_data)) = 31624)) (PreH17 : (count = ((@Zlength Int) (factor_data)))) (PreH18 : ((0 : Int) <= count)) (PreH19 : (count <= ((i * 10) + 9))) (PreH20 : (CompletePrimeTable prime_data)) (PreH21 : (FactorScanState a prime_data i j x factor_data)) (PreH22 : (FactorScanState2 a prime_data i j x factor_data)) (PreH23 : (FactorAppendCapacity prime_data i j x count)) ,
  (intArray.full factors (count + 1) (factor_data ++ (x :: (@List.nil Int))))
  ** (intArray.undef_seg factors (count + 1) (n * 10))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "factors" ) )) # Ptr |-> (factors))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) (factors : Int) ,
forall (PreH1 : (x > 1)) (PreH2 : (((Znth j prime_data (0 : Int)) * (Znth j prime_data (0 : Int))) > x)) (PreH3 : (j < pc)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (2 <= ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (a)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= pc)) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000000)) (PreH14 : (pc = ((@Zlength Int) (prime_data)))) (PreH15 : ((0 : Int) <= pc)) (PreH16 : (pc < 4000)) (PreH17 : (((@Zlength Int) (composite_data)) = 31624)) (PreH18 : (count = ((@Zlength Int) (factor_data)))) (PreH19 : ((0 : Int) <= count)) (PreH20 : (count <= ((i * 10) + 9))) (PreH21 : (CompletePrimeTable prime_data)) (PreH22 : (FactorScanState a prime_data i j x factor_data)) (PreH23 : (FactorScanState2 a prime_data i j x factor_data)) (PreH24 : (FactorAppendCapacity prime_data i j x count)) ,
  (intArray.full factors (count + 1) (factor_data ++ (x :: (@List.nil Int))))
  ** (intArray.undef_seg factors (count + 1) (n * 10))
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (intArray.full values n a)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "factors" ) )) # Ptr |-> (factors))
|--
  “ ((count + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (count + 1)) ”

noncomputable def solver_safety_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) (factors : Int) ,
forall (PreH1 : (x > 1)) (PreH2 : (((Znth j prime_data (0 : Int)) * (Znth j prime_data (0 : Int))) > x)) (PreH3 : (j < pc)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (2 <= ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (a)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= pc)) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000000)) (PreH14 : (pc = ((@Zlength Int) (prime_data)))) (PreH15 : ((0 : Int) <= pc)) (PreH16 : (pc < 4000)) (PreH17 : (((@Zlength Int) (composite_data)) = 31624)) (PreH18 : (count = ((@Zlength Int) (factor_data)))) (PreH19 : ((0 : Int) <= count)) (PreH20 : (count <= ((i * 10) + 9))) (PreH21 : (CompletePrimeTable prime_data)) (PreH22 : (FactorScanState a prime_data i j x factor_data)) (PreH23 : (FactorScanState2 a prime_data i j x factor_data)) (PreH24 : (FactorAppendCapacity prime_data i j x count)) ,
  (intArray.full factors (count + 1) (factor_data ++ (x :: (@List.nil Int))))
  ** (intArray.undef_seg factors (count + 1) (n * 10))
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (intArray.full values n a)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "factors" ) )) # Ptr |-> (factors))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_41 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) (factors : Int) ,
forall (PreH1 : (x > 1)) (PreH2 : (j >= pc)) (PreH3 : (n = ((@Zlength Int) (a)))) (PreH4 : (2 <= ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (a)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= pc)) (PreH11 : (1 <= x)) (PreH12 : (x <= 1000000000)) (PreH13 : (pc = ((@Zlength Int) (prime_data)))) (PreH14 : ((0 : Int) <= pc)) (PreH15 : (pc < 4000)) (PreH16 : (((@Zlength Int) (composite_data)) = 31624)) (PreH17 : (count = ((@Zlength Int) (factor_data)))) (PreH18 : ((0 : Int) <= count)) (PreH19 : (count <= ((i * 10) + 9))) (PreH20 : (CompletePrimeTable prime_data)) (PreH21 : (FactorScanState a prime_data i j x factor_data)) (PreH22 : (FactorScanState2 a prime_data i j x factor_data)) (PreH23 : (FactorAppendCapacity prime_data i j x count)) ,
  (intArray.full factors (count + 1) (factor_data ++ (x :: (@List.nil Int))))
  ** (intArray.undef_seg factors (count + 1) (n * 10))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** ((( &( "count" ) )) # Int |-> ((count + 1)))
  ** (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "factors" ) )) # Ptr |-> (factors))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_42 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) (factors : Int) ,
forall (PreH1 : (x > 1)) (PreH2 : (j >= pc)) (PreH3 : (n = ((@Zlength Int) (a)))) (PreH4 : (2 <= ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (a)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= pc)) (PreH11 : (1 <= x)) (PreH12 : (x <= 1000000000)) (PreH13 : (pc = ((@Zlength Int) (prime_data)))) (PreH14 : ((0 : Int) <= pc)) (PreH15 : (pc < 4000)) (PreH16 : (((@Zlength Int) (composite_data)) = 31624)) (PreH17 : (count = ((@Zlength Int) (factor_data)))) (PreH18 : ((0 : Int) <= count)) (PreH19 : (count <= ((i * 10) + 9))) (PreH20 : (CompletePrimeTable prime_data)) (PreH21 : (FactorScanState a prime_data i j x factor_data)) (PreH22 : (FactorScanState2 a prime_data i j x factor_data)) (PreH23 : (FactorAppendCapacity prime_data i j x count)) ,
  (intArray.full factors (count + 1) (factor_data ++ (x :: (@List.nil Int))))
  ** (intArray.undef_seg factors (count + 1) (n * 10))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** ((( &( "count" ) )) # Int |-> ((count + 1)))
  ** (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "factors" ) )) # Ptr |-> (factors))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_43 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) (factors : Int) ,
forall (PreH1 : (x > 1)) (PreH2 : (((Znth j prime_data (0 : Int)) * (Znth j prime_data (0 : Int))) > x)) (PreH3 : (j < pc)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (2 <= ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (a)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= pc)) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000000)) (PreH14 : (pc = ((@Zlength Int) (prime_data)))) (PreH15 : ((0 : Int) <= pc)) (PreH16 : (pc < 4000)) (PreH17 : (((@Zlength Int) (composite_data)) = 31624)) (PreH18 : (count = ((@Zlength Int) (factor_data)))) (PreH19 : ((0 : Int) <= count)) (PreH20 : (count <= ((i * 10) + 9))) (PreH21 : (CompletePrimeTable prime_data)) (PreH22 : (FactorScanState a prime_data i j x factor_data)) (PreH23 : (FactorScanState2 a prime_data i j x factor_data)) (PreH24 : (FactorAppendCapacity prime_data i j x count)) ,
  (intArray.full factors (count + 1) (factor_data ++ (x :: (@List.nil Int))))
  ** (intArray.undef_seg factors (count + 1) (n * 10))
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** ((( &( "count" ) )) # Int |-> ((count + 1)))
  ** (intArray.full values n a)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "factors" ) )) # Ptr |-> (factors))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_44 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) (factors : Int) ,
forall (PreH1 : (x > 1)) (PreH2 : (((Znth j prime_data (0 : Int)) * (Znth j prime_data (0 : Int))) > x)) (PreH3 : (j < pc)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (2 <= ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (a)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= pc)) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000000)) (PreH14 : (pc = ((@Zlength Int) (prime_data)))) (PreH15 : ((0 : Int) <= pc)) (PreH16 : (pc < 4000)) (PreH17 : (((@Zlength Int) (composite_data)) = 31624)) (PreH18 : (count = ((@Zlength Int) (factor_data)))) (PreH19 : ((0 : Int) <= count)) (PreH20 : (count <= ((i * 10) + 9))) (PreH21 : (CompletePrimeTable prime_data)) (PreH22 : (FactorScanState a prime_data i j x factor_data)) (PreH23 : (FactorScanState2 a prime_data i j x factor_data)) (PreH24 : (FactorAppendCapacity prime_data i j x count)) ,
  (intArray.full factors (count + 1) (factor_data ++ (x :: (@List.nil Int))))
  ** (intArray.undef_seg factors (count + 1) (n * 10))
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** ((( &( "count" ) )) # Int |-> ((count + 1)))
  ** (intArray.full values n a)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "factors" ) )) # Ptr |-> (factors))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_45 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) (factors : Int) ,
forall (PreH1 : (x <= 1)) (PreH2 : (j >= pc)) (PreH3 : (n = ((@Zlength Int) (a)))) (PreH4 : (2 <= ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (a)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= pc)) (PreH11 : (1 <= x)) (PreH12 : (x <= 1000000000)) (PreH13 : (pc = ((@Zlength Int) (prime_data)))) (PreH14 : ((0 : Int) <= pc)) (PreH15 : (pc < 4000)) (PreH16 : (((@Zlength Int) (composite_data)) = 31624)) (PreH17 : (count = ((@Zlength Int) (factor_data)))) (PreH18 : ((0 : Int) <= count)) (PreH19 : (count <= ((i * 10) + 9))) (PreH20 : (CompletePrimeTable prime_data)) (PreH21 : (FactorScanState a prime_data i j x factor_data)) (PreH22 : (FactorScanState2 a prime_data i j x factor_data)) (PreH23 : (FactorAppendCapacity prime_data i j x count)) ,
  ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "factors" ) )) # Ptr |-> (factors))
  ** (intArray.full factors count factor_data)
  ** (intArray.undef_seg factors count (n * 10))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_46 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) (factors : Int) ,
forall (PreH1 : (x <= 1)) (PreH2 : (j >= pc)) (PreH3 : (n = ((@Zlength Int) (a)))) (PreH4 : (2 <= ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (a)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= pc)) (PreH11 : (1 <= x)) (PreH12 : (x <= 1000000000)) (PreH13 : (pc = ((@Zlength Int) (prime_data)))) (PreH14 : ((0 : Int) <= pc)) (PreH15 : (pc < 4000)) (PreH16 : (((@Zlength Int) (composite_data)) = 31624)) (PreH17 : (count = ((@Zlength Int) (factor_data)))) (PreH18 : ((0 : Int) <= count)) (PreH19 : (count <= ((i * 10) + 9))) (PreH20 : (CompletePrimeTable prime_data)) (PreH21 : (FactorScanState a prime_data i j x factor_data)) (PreH22 : (FactorScanState2 a prime_data i j x factor_data)) (PreH23 : (FactorAppendCapacity prime_data i j x count)) ,
  ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "factors" ) )) # Ptr |-> (factors))
  ** (intArray.full factors count factor_data)
  ** (intArray.undef_seg factors count (n * 10))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_47 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) (factors : Int) ,
forall (PreH1 : (x <= 1)) (PreH2 : (((Znth j prime_data (0 : Int)) * (Znth j prime_data (0 : Int))) > x)) (PreH3 : (j < pc)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (2 <= ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (a)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= pc)) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000000)) (PreH14 : (pc = ((@Zlength Int) (prime_data)))) (PreH15 : ((0 : Int) <= pc)) (PreH16 : (pc < 4000)) (PreH17 : (((@Zlength Int) (composite_data)) = 31624)) (PreH18 : (count = ((@Zlength Int) (factor_data)))) (PreH19 : ((0 : Int) <= count)) (PreH20 : (count <= ((i * 10) + 9))) (PreH21 : (CompletePrimeTable prime_data)) (PreH22 : (FactorScanState a prime_data i j x factor_data)) (PreH23 : (FactorScanState2 a prime_data i j x factor_data)) (PreH24 : (FactorAppendCapacity prime_data i j x count)) ,
  (intArray.full ( &( "primes" ) ) pc prime_data)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (intArray.full values n a)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "factors" ) )) # Ptr |-> (factors))
  ** (intArray.full factors count factor_data)
  ** (intArray.undef_seg factors count (n * 10))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_48 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) (factors : Int) ,
forall (PreH1 : (x <= 1)) (PreH2 : (((Znth j prime_data (0 : Int)) * (Znth j prime_data (0 : Int))) > x)) (PreH3 : (j < pc)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (2 <= ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (a)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= pc)) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000000)) (PreH14 : (pc = ((@Zlength Int) (prime_data)))) (PreH15 : ((0 : Int) <= pc)) (PreH16 : (pc < 4000)) (PreH17 : (((@Zlength Int) (composite_data)) = 31624)) (PreH18 : (count = ((@Zlength Int) (factor_data)))) (PreH19 : ((0 : Int) <= count)) (PreH20 : (count <= ((i * 10) + 9))) (PreH21 : (CompletePrimeTable prime_data)) (PreH22 : (FactorScanState a prime_data i j x factor_data)) (PreH23 : (FactorScanState2 a prime_data i j x factor_data)) (PreH24 : (FactorAppendCapacity prime_data i j x count)) ,
  (intArray.full ( &( "primes" ) ) pc prime_data)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (intArray.full values n a)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "factors" ) )) # Ptr |-> (factors))
  ** (intArray.full factors count factor_data)
  ** (intArray.undef_seg factors count (n * 10))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_49 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (pc : Int) (count : Int) (factors : Int) (sorted : (List Int)) ,
forall (PreH1 : (Permutation factor_data sorted)) (PreH2 : (increasing sorted)) (PreH3 : (((@Zlength Int) (sorted)) = count)) (PreH4 : (i >= n)) (PreH5 : (n = ((@Zlength Int) (a)))) (PreH6 : (2 <= ((@Zlength Int) (a)))) (PreH7 : (((@Zlength Int) (a)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (pc = ((@Zlength Int) (prime_data)))) (PreH12 : ((0 : Int) <= pc)) (PreH13 : (pc < 4000)) (PreH14 : (((@Zlength Int) (composite_data)) = 31624)) (PreH15 : (count = ((@Zlength Int) (factor_data)))) (PreH16 : ((0 : Int) <= count)) (PreH17 : (count <= (i * 10))) (PreH18 : (CompletePrimeTable prime_data)) (PreH19 : (PrimeFactorBagPrefix a i factor_data)) ,
  ((( &( "ok" ) )) # Int |->_)
  ** (intArray.full factors count sorted)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "factors" ) )) # Ptr |-> (factors))
  ** (intArray.undef_seg factors count (n * 10))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_50 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (pc : Int) (count : Int) (factors : Int) (sorted : (List Int)) ,
forall (PreH1 : (Permutation factor_data sorted)) (PreH2 : (increasing sorted)) (PreH3 : (((@Zlength Int) (sorted)) = count)) (PreH4 : (i >= n)) (PreH5 : (n = ((@Zlength Int) (a)))) (PreH6 : (2 <= ((@Zlength Int) (a)))) (PreH7 : (((@Zlength Int) (a)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (pc = ((@Zlength Int) (prime_data)))) (PreH12 : ((0 : Int) <= pc)) (PreH13 : (pc < 4000)) (PreH14 : (((@Zlength Int) (composite_data)) = 31624)) (PreH15 : (count = ((@Zlength Int) (factor_data)))) (PreH16 : ((0 : Int) <= count)) (PreH17 : (count <= (i * 10))) (PreH18 : (CompletePrimeTable prime_data)) (PreH19 : (PrimeFactorBagPrefix a i factor_data)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full factors count sorted)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "factors" ) )) # Ptr |-> (factors))
  ** (intArray.undef_seg factors count (n * 10))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_51 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (sorted : (List Int)) (count : Int) (i : Int) (pc : Int) (ok : Int) (factors : Int) ,
forall (PreH1 : (i < count)) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : ((0 : Int) <= count)) (PreH6 : (count <= (n * 10))) (PreH7 : (1 <= i)) (PreH8 : (i <= (count + 1))) (PreH9 : (pc = ((@Zlength Int) (prime_data)))) (PreH10 : ((0 : Int) <= pc)) (PreH11 : (pc < 4000)) (PreH12 : (((@Zlength Int) (composite_data)) = 31624)) (PreH13 : (((@Zlength Int) (sorted)) = count)) (PreH14 : (increasing sorted)) (PreH15 : (PrimeFactorBagPrefix a n sorted)) (PreH16 : (DuplicateScanLoopState sorted count i ok)) ,
  (intArray.full factors count sorted)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "factors" ) )) # Ptr |-> (factors))
  ** (intArray.undef_seg factors count (n * 10))
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_52 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (sorted : (List Int)) (count : Int) (i : Int) (pc : Int) (ok : Int) (factors : Int) ,
forall (PreH1 : (i < count)) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : ((0 : Int) <= count)) (PreH6 : (count <= (n * 10))) (PreH7 : (1 <= i)) (PreH8 : (i <= (count + 1))) (PreH9 : (pc = ((@Zlength Int) (prime_data)))) (PreH10 : ((0 : Int) <= pc)) (PreH11 : (pc < 4000)) (PreH12 : (((@Zlength Int) (composite_data)) = 31624)) (PreH13 : (((@Zlength Int) (sorted)) = count)) (PreH14 : (increasing sorted)) (PreH15 : (PrimeFactorBagPrefix a n sorted)) (PreH16 : (DuplicateScanLoopState sorted count i ok)) ,
  (intArray.full factors count sorted)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "factors" ) )) # Ptr |-> (factors))
  ** (intArray.undef_seg factors count (n * 10))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_53 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (sorted : (List Int)) (count : Int) (i : Int) (pc : Int) (ok : Int) (factors : Int) ,
forall (PreH1 : ((Znth i sorted (0 : Int)) = (Znth (i - 1) sorted (0 : Int)))) (PreH2 : (i < count)) (PreH3 : (n = ((@Zlength Int) (a)))) (PreH4 : (2 <= ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (a)) <= 100000)) (PreH6 : ((0 : Int) <= count)) (PreH7 : (count <= (n * 10))) (PreH8 : (1 <= i)) (PreH9 : (i <= (count + 1))) (PreH10 : (pc = ((@Zlength Int) (prime_data)))) (PreH11 : ((0 : Int) <= pc)) (PreH12 : (pc < 4000)) (PreH13 : (((@Zlength Int) (composite_data)) = 31624)) (PreH14 : (((@Zlength Int) (sorted)) = count)) (PreH15 : (increasing sorted)) (PreH16 : (PrimeFactorBagPrefix a n sorted)) (PreH17 : (DuplicateScanLoopState sorted count i ok)) ,
  (intArray.full factors count sorted)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "factors" ) )) # Ptr |-> (factors))
  ** (intArray.undef_seg factors count (n * 10))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_54 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (sorted : (List Int)) (count : Int) (i : Int) (pc : Int) (ok : Int) (factors : Int) ,
forall (PreH1 : ((Znth i sorted (0 : Int)) = (Znth (i - 1) sorted (0 : Int)))) (PreH2 : (i < count)) (PreH3 : (n = ((@Zlength Int) (a)))) (PreH4 : (2 <= ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (a)) <= 100000)) (PreH6 : ((0 : Int) <= count)) (PreH7 : (count <= (n * 10))) (PreH8 : (1 <= i)) (PreH9 : (i <= (count + 1))) (PreH10 : (pc = ((@Zlength Int) (prime_data)))) (PreH11 : ((0 : Int) <= pc)) (PreH12 : (pc < 4000)) (PreH13 : (((@Zlength Int) (composite_data)) = 31624)) (PreH14 : (((@Zlength Int) (sorted)) = count)) (PreH15 : (increasing sorted)) (PreH16 : (PrimeFactorBagPrefix a n sorted)) (PreH17 : (DuplicateScanLoopState sorted count i ok)) ,
  (intArray.full factors count sorted)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** ((( &( "ok" ) )) # Int |-> (1))
  ** (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "factors" ) )) # Ptr |-> (factors))
  ** (intArray.undef_seg factors count (n * 10))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_55 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (sorted : (List Int)) (count : Int) (i : Int) (pc : Int) (ok : Int) (factors : Int) ,
forall (PreH1 : ((Znth i sorted (0 : Int)) = (Znth (i - 1) sorted (0 : Int)))) (PreH2 : (i < count)) (PreH3 : (n = ((@Zlength Int) (a)))) (PreH4 : (2 <= ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (a)) <= 100000)) (PreH6 : ((0 : Int) <= count)) (PreH7 : (count <= (n * 10))) (PreH8 : (1 <= i)) (PreH9 : (i <= (count + 1))) (PreH10 : (pc = ((@Zlength Int) (prime_data)))) (PreH11 : ((0 : Int) <= pc)) (PreH12 : (pc < 4000)) (PreH13 : (((@Zlength Int) (composite_data)) = 31624)) (PreH14 : (((@Zlength Int) (sorted)) = count)) (PreH15 : (increasing sorted)) (PreH16 : (PrimeFactorBagPrefix a n sorted)) (PreH17 : (DuplicateScanLoopState sorted count i ok)) ,
  (intArray.full factors count sorted)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** ((( &( "ok" ) )) # Int |-> (1))
  ** (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "factors" ) )) # Ptr |-> (factors))
  ** (intArray.undef_seg factors count (n * 10))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_56 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (sorted : (List Int)) (count : Int) (i : Int) (pc : Int) (ok : Int) (factors : Int) ,
forall (PreH1 : ((Znth i sorted (0 : Int)) ≠ (Znth (i - 1) sorted (0 : Int)))) (PreH2 : (i < count)) (PreH3 : (n = ((@Zlength Int) (a)))) (PreH4 : (2 <= ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (a)) <= 100000)) (PreH6 : ((0 : Int) <= count)) (PreH7 : (count <= (n * 10))) (PreH8 : (1 <= i)) (PreH9 : (i <= (count + 1))) (PreH10 : (pc = ((@Zlength Int) (prime_data)))) (PreH11 : ((0 : Int) <= pc)) (PreH12 : (pc < 4000)) (PreH13 : (((@Zlength Int) (composite_data)) = 31624)) (PreH14 : (((@Zlength Int) (sorted)) = count)) (PreH15 : (increasing sorted)) (PreH16 : (PrimeFactorBagPrefix a n sorted)) (PreH17 : (DuplicateScanLoopState sorted count i ok)) ,
  (intArray.full factors count sorted)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "factors" ) )) # Ptr |-> (factors))
  ** (intArray.undef_seg factors count (n * 10))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_57 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (sorted : (List Int)) (count : Int) (i : Int) (pc : Int) (ok : Int) (factors : Int) ,
forall (PreH1 : ((Znth i sorted (0 : Int)) ≠ (Znth (i - 1) sorted (0 : Int)))) (PreH2 : (i < count)) (PreH3 : (n = ((@Zlength Int) (a)))) (PreH4 : (2 <= ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (a)) <= 100000)) (PreH6 : ((0 : Int) <= count)) (PreH7 : (count <= (n * 10))) (PreH8 : (1 <= i)) (PreH9 : (i <= (count + 1))) (PreH10 : (pc = ((@Zlength Int) (prime_data)))) (PreH11 : ((0 : Int) <= pc)) (PreH12 : (pc < 4000)) (PreH13 : (((@Zlength Int) (composite_data)) = 31624)) (PreH14 : (((@Zlength Int) (sorted)) = count)) (PreH15 : (increasing sorted)) (PreH16 : (PrimeFactorBagPrefix a n sorted)) (PreH17 : (DuplicateScanLoopState sorted count i ok)) ,
  (intArray.full factors count sorted)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "pc" ) )) # Int |-> (pc))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** ((( &( "factors" ) )) # Ptr |-> (factors))
  ** (intArray.undef_seg factors count (n * 10))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : (List Int)) (values : Int) (n : Int) ,
forall (PreH1 : (2 <= ((@Zlength Int) (a)))) (PreH2 : (((@Zlength Int) (a)) <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (a)))) -> ((1 <= (Znth i a (0 : Int))) ∧ ((Znth i a (0 : Int)) <= 1000000000)))) (PreH4 : (n = ((@Zlength Int) (a)))) ,
  (ucharArray.full ( &( "composite" ) ) 31624 ((@repeat_Z Int) ((0 : Int)) (31624)))
  ** (intArray.undef_full ( &( "primes" ) ) 4000)
  ** (intArray.full values n a)
|--
  EX prime_data : (List Int), EX composite_data : (List Int),
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (2 <= ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (a)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000))) ” &&
  “ (2 <= 2) ” &&
  “ (2 <= 31624) ” &&
  “ ((0 : Int) = ((@Zlength Int) (prime_data))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < 4000) ” &&
  “ (((@Zlength Int) (composite_data)) = 31624) ” &&
  “ (PrimePrefixTable2 2 prime_data composite_data) ”
  &&  (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) (0 : Int) prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) (0 : Int) 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
) ∨
(
forall (a : (List Int)) (n : Int) ,
forall (PreH1 : (2 <= ((@Zlength Int) (a)))) (PreH2 : (((@Zlength Int) (a)) <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (a)))) -> ((1 <= (Znth i a (0 : Int))) ∧ ((Znth i a (0 : Int)) <= 1000000000)))) (PreH4 : (n = ((@Zlength Int) (a)))) ,
  TT && emp 
|--
  “ (PrimePrefixTable2 2 (@List.nil Int) ((@repeat_Z Int) ((0 : Int)) (31624))) ” &&
  “ (((@Zlength Int) (((@repeat_Z Int) ((0 : Int)) (31624)))) = 31624) ” &&
  “ ((0 : Int) = ((@Zlength Int) ((@List.nil Int)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (n : Int) ,
forall (PreH1 : (2 <= ((@Zlength Int) (a)))) (PreH2 : (((@Zlength Int) (a)) <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (a)))) -> ((1 <= (Znth i a (0 : Int))) ∧ ((Znth i a (0 : Int)) <= 1000000000)))) (PreH4 : (n = ((@Zlength Int) (a)))) ,
  (PrimePrefixTable2 2 (@List.nil Int) ((@repeat_Z Int) ((0 : Int)) (31624)))

noncomputable def solver_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (n : Int) ,
forall (PreH1 : (2 <= ((@Zlength Int) (a)))) (PreH2 : (((@Zlength Int) (a)) <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (a)))) -> ((1 <= (Znth i a (0 : Int))) ∧ ((Znth i a (0 : Int)) <= 1000000000)))) (PreH4 : (n = ((@Zlength Int) (a)))) ,
  (((@Zlength Int) (((@repeat_Z Int) ((0 : Int)) (31624)))) = 31624)

noncomputable def solver_entail_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (n : Int) ,
forall (PreH1 : (2 <= ((@Zlength Int) (a)))) (PreH2 : (((@Zlength Int) (a)) <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (a)))) -> ((1 <= (Znth i a (0 : Int))) ∧ ((Znth i a (0 : Int)) <= 1000000000)))) (PreH4 : (n = ((@Zlength Int) (a)))) ,
  ((0 : Int) = ((@Zlength Int) ((@List.nil Int))))

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (i : Int) (pc : Int) ,
forall (PreH1 : ((i * i) <= 31623)) (PreH2 : ((Znth i composite_data (0 : Int)) = (0 : Int))) (PreH3 : (i <= 31623)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (2 <= ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (a)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH8 : (2 <= i)) (PreH9 : (i <= 31624)) (PreH10 : (pc = ((@Zlength Int) (prime_data)))) (PreH11 : ((0 : Int) <= pc)) (PreH12 : (pc < 4000)) (PreH13 : (((@Zlength Int) (composite_data)) = 31624)) (PreH14 : (PrimePrefixTable2 i prime_data composite_data)) ,
  (intArray.full ( &( "primes" ) ) (pc + 1) (prime_data ++ (i :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "primes" ) ) (pc + 1) 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** (intArray.full values n a)
|--
  EX prime_data_2 : (List Int), EX composite_data_2 : (List Int),
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (2 <= ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (a)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000))) ” &&
  “ (2 <= i) ” &&
  “ (i <= 177) ” &&
  “ ((pc + 1) = ((@Zlength Int) (prime_data_2))) ” &&
  “ (1 <= (pc + 1)) ” &&
  “ ((pc + 1) < 4000) ” &&
  “ ((i * i) <= (i * i)) ” &&
  “ ((i * i) <= (31623 + i)) ” &&
  “ (((@Zlength Int) (composite_data_2)) = 31624) ” &&
  “ (PrimeMarkTable2 i (i * i) prime_data_2 composite_data_2) ”
  &&  (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) (pc + 1) prime_data_2)
  ** (intArray.undef_seg ( &( "primes" ) ) (pc + 1) 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data_2)
) ∨
(
forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (i : Int) (pc : Int) ,
forall (PreH1 : ((i * i) <= 31623)) (PreH2 : ((Znth i composite_data (0 : Int)) = (0 : Int))) (PreH3 : (i <= 31623)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (2 <= ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (a)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH8 : (2 <= i)) (PreH9 : (i <= 31624)) (PreH10 : (pc = ((@Zlength Int) (prime_data)))) (PreH11 : ((0 : Int) <= pc)) (PreH12 : (pc < 4000)) (PreH13 : (((@Zlength Int) (composite_data)) = 31624)) (PreH14 : (PrimePrefixTable2 i prime_data composite_data)) ,
  TT && emp 
|--
  “ (PrimeMarkTable2 i (i * i) (prime_data ++ (i :: (@List.nil Int))) composite_data) ” &&
  “ ((pc + 1) < 4000) ” &&
  “ ((pc + 1) = ((@Zlength Int) ((prime_data ++ (i :: (@List.nil Int)))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (i : Int) (pc : Int) ,
forall (PreH1 : ((i * i) <= 31623)) (PreH2 : ((Znth i composite_data (0 : Int)) = (0 : Int))) (PreH3 : (i <= 31623)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (2 <= ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (a)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH8 : (2 <= i)) (PreH9 : (i <= 31624)) (PreH10 : (pc = ((@Zlength Int) (prime_data)))) (PreH11 : ((0 : Int) <= pc)) (PreH12 : (pc < 4000)) (PreH13 : (((@Zlength Int) (composite_data)) = 31624)) (PreH14 : (PrimePrefixTable2 i prime_data composite_data)) ,
  (PrimeMarkTable2 i (i * i) (prime_data ++ (i :: (@List.nil Int))) composite_data)

noncomputable def solver_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (i : Int) (pc : Int) ,
forall (PreH1 : ((i * i) <= 31623)) (PreH2 : ((Znth i composite_data (0 : Int)) = (0 : Int))) (PreH3 : (i <= 31623)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (2 <= ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (a)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH8 : (2 <= i)) (PreH9 : (i <= 31624)) (PreH10 : (pc = ((@Zlength Int) (prime_data)))) (PreH11 : ((0 : Int) <= pc)) (PreH12 : (pc < 4000)) (PreH13 : (((@Zlength Int) (composite_data)) = 31624)) (PreH14 : (PrimePrefixTable2 i prime_data composite_data)) ,
  ((pc + 1) < 4000)

noncomputable def solver_entail_wit_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (i : Int) (pc : Int) ,
forall (PreH1 : ((i * i) <= 31623)) (PreH2 : ((Znth i composite_data (0 : Int)) = (0 : Int))) (PreH3 : (i <= 31623)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (2 <= ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (a)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH8 : (2 <= i)) (PreH9 : (i <= 31624)) (PreH10 : (pc = ((@Zlength Int) (prime_data)))) (PreH11 : ((0 : Int) <= pc)) (PreH12 : (pc < 4000)) (PreH13 : (((@Zlength Int) (composite_data)) = 31624)) (PreH14 : (PrimePrefixTable2 i prime_data composite_data)) ,
  ((pc + 1) = ((@Zlength Int) ((prime_data ++ (i :: (@List.nil Int))))))

noncomputable def solver_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (i : Int) (pc : Int) (j : Int) ,
forall (PreH1 : (j <= 31623)) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH6 : (2 <= i)) (PreH7 : (i <= 177)) (PreH8 : (pc = ((@Zlength Int) (prime_data)))) (PreH9 : (1 <= pc)) (PreH10 : (pc < 4000)) (PreH11 : ((i * i) <= j)) (PreH12 : (j <= (31623 + i))) (PreH13 : (((@Zlength Int) (composite_data)) = 31624)) (PreH14 : (PrimeMarkTable2 i j prime_data composite_data)) ,
  (ucharArray.full ( &( "composite" ) ) 31624 ((@replace_Znth Int) (j) (1) (composite_data)))
  ** (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
|--
  EX prime_data_2 : (List Int), EX composite_data_2 : (List Int),
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (2 <= ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (a)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000))) ” &&
  “ (2 <= i) ” &&
  “ (i <= 177) ” &&
  “ (pc = ((@Zlength Int) (prime_data_2))) ” &&
  “ (1 <= pc) ” &&
  “ (pc < 4000) ” &&
  “ ((i * i) <= (j + i)) ” &&
  “ ((j + i) <= (31623 + i)) ” &&
  “ (((@Zlength Int) (composite_data_2)) = 31624) ” &&
  “ (PrimeMarkTable2 i (j + i) prime_data_2 composite_data_2) ”
  &&  (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data_2)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data_2)
) ∨
(
forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (i : Int) (pc : Int) (j : Int) ,
forall (PreH1 : (j <= 31623)) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH6 : (2 <= i)) (PreH7 : (i <= 177)) (PreH8 : (pc = ((@Zlength Int) (prime_data)))) (PreH9 : (1 <= pc)) (PreH10 : (pc < 4000)) (PreH11 : ((i * i) <= j)) (PreH12 : (j <= (31623 + i))) (PreH13 : (((@Zlength Int) (composite_data)) = 31624)) (PreH14 : (PrimeMarkTable2 i j prime_data composite_data)) ,
  TT && emp 
|--
  “ (PrimeMarkTable2 i (j + i) prime_data ((@replace_Znth Int) (j) (1) (composite_data))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (j) (1) (composite_data)))) = 31624) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (i : Int) (pc : Int) (j : Int) ,
forall (PreH1 : (j <= 31623)) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH6 : (2 <= i)) (PreH7 : (i <= 177)) (PreH8 : (pc = ((@Zlength Int) (prime_data)))) (PreH9 : (1 <= pc)) (PreH10 : (pc < 4000)) (PreH11 : ((i * i) <= j)) (PreH12 : (j <= (31623 + i))) (PreH13 : (((@Zlength Int) (composite_data)) = 31624)) (PreH14 : (PrimeMarkTable2 i j prime_data composite_data)) ,
  (PrimeMarkTable2 i (j + i) prime_data ((@replace_Znth Int) (j) (1) (composite_data)))

noncomputable def solver_entail_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (i : Int) (pc : Int) (j : Int) ,
forall (PreH1 : (j <= 31623)) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH6 : (2 <= i)) (PreH7 : (i <= 177)) (PreH8 : (pc = ((@Zlength Int) (prime_data)))) (PreH9 : (1 <= pc)) (PreH10 : (pc < 4000)) (PreH11 : ((i * i) <= j)) (PreH12 : (j <= (31623 + i))) (PreH13 : (((@Zlength Int) (composite_data)) = 31624)) (PreH14 : (PrimeMarkTable2 i j prime_data composite_data)) ,
  (((@Zlength Int) (((@replace_Znth Int) (j) (1) (composite_data)))) = 31624)

noncomputable def solver_entail_wit_4_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (i : Int) (pc : Int) (j : Int) ,
forall (PreH1 : (j > 31623)) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH6 : (2 <= i)) (PreH7 : (i <= 177)) (PreH8 : (pc = ((@Zlength Int) (prime_data)))) (PreH9 : (1 <= pc)) (PreH10 : (pc < 4000)) (PreH11 : ((i * i) <= j)) (PreH12 : (j <= (31623 + i))) (PreH13 : (((@Zlength Int) (composite_data)) = 31624)) (PreH14 : (PrimeMarkTable2 i j prime_data composite_data)) ,
  (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
|--
  EX prime_data_2 : (List Int), EX composite_data_2 : (List Int),
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (2 <= ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (a)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000))) ” &&
  “ (2 <= (i + 1)) ” &&
  “ ((i + 1) <= 31624) ” &&
  “ (pc = ((@Zlength Int) (prime_data_2))) ” &&
  “ ((0 : Int) <= pc) ” &&
  “ (pc < 4000) ” &&
  “ (((@Zlength Int) (composite_data_2)) = 31624) ” &&
  “ (PrimePrefixTable2 (i + 1) prime_data_2 composite_data_2) ”
  &&  (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data_2)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data_2)
) ∨
(
forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (i : Int) (pc : Int) (j : Int) ,
forall (PreH1 : (j > 31623)) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH6 : (2 <= i)) (PreH7 : (i <= 177)) (PreH8 : (pc = ((@Zlength Int) (prime_data)))) (PreH9 : (1 <= pc)) (PreH10 : (pc < 4000)) (PreH11 : ((i * i) <= j)) (PreH12 : (j <= (31623 + i))) (PreH13 : (((@Zlength Int) (composite_data)) = 31624)) (PreH14 : (PrimeMarkTable2 i j prime_data composite_data)) ,
  TT && emp 
|--
  “ (PrimePrefixTable2 (i + 1) prime_data composite_data) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (i : Int) (pc : Int) (j : Int) ,
forall (PreH1 : (j > 31623)) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH6 : (2 <= i)) (PreH7 : (i <= 177)) (PreH8 : (pc = ((@Zlength Int) (prime_data)))) (PreH9 : (1 <= pc)) (PreH10 : (pc < 4000)) (PreH11 : ((i * i) <= j)) (PreH12 : (j <= (31623 + i))) (PreH13 : (((@Zlength Int) (composite_data)) = 31624)) (PreH14 : (PrimeMarkTable2 i j prime_data composite_data)) ,
  (PrimePrefixTable2 (i + 1) prime_data composite_data)

noncomputable def solver_entail_wit_4_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (i : Int) (pc : Int) ,
forall (PreH1 : ((i * i) > 31623)) (PreH2 : ((Znth i composite_data (0 : Int)) = (0 : Int))) (PreH3 : (i <= 31623)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (2 <= ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (a)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH8 : (2 <= i)) (PreH9 : (i <= 31624)) (PreH10 : (pc = ((@Zlength Int) (prime_data)))) (PreH11 : ((0 : Int) <= pc)) (PreH12 : (pc < 4000)) (PreH13 : (((@Zlength Int) (composite_data)) = 31624)) (PreH14 : (PrimePrefixTable2 i prime_data composite_data)) ,
  (intArray.full ( &( "primes" ) ) (pc + 1) (prime_data ++ (i :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "primes" ) ) (pc + 1) 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** (intArray.full values n a)
|--
  EX prime_data_2 : (List Int), EX composite_data_2 : (List Int),
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (2 <= ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (a)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000))) ” &&
  “ (2 <= (i + 1)) ” &&
  “ ((i + 1) <= 31624) ” &&
  “ ((pc + 1) = ((@Zlength Int) (prime_data_2))) ” &&
  “ ((0 : Int) <= (pc + 1)) ” &&
  “ ((pc + 1) < 4000) ” &&
  “ (((@Zlength Int) (composite_data_2)) = 31624) ” &&
  “ (PrimePrefixTable2 (i + 1) prime_data_2 composite_data_2) ”
  &&  (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) (pc + 1) prime_data_2)
  ** (intArray.undef_seg ( &( "primes" ) ) (pc + 1) 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data_2)
) ∨
(
forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (i : Int) (pc : Int) ,
forall (PreH1 : ((i * i) > 31623)) (PreH2 : ((Znth i composite_data (0 : Int)) = (0 : Int))) (PreH3 : (i <= 31623)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (2 <= ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (a)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH8 : (2 <= i)) (PreH9 : (i <= 31624)) (PreH10 : (pc = ((@Zlength Int) (prime_data)))) (PreH11 : ((0 : Int) <= pc)) (PreH12 : (pc < 4000)) (PreH13 : (((@Zlength Int) (composite_data)) = 31624)) (PreH14 : (PrimePrefixTable2 i prime_data composite_data)) ,
  TT && emp 
|--
  “ (PrimePrefixTable2 (i + 1) (prime_data ++ (i :: (@List.nil Int))) composite_data) ” &&
  “ ((pc + 1) < 4000) ” &&
  “ ((pc + 1) = ((@Zlength Int) ((prime_data ++ (i :: (@List.nil Int)))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (i : Int) (pc : Int) ,
forall (PreH1 : ((i * i) > 31623)) (PreH2 : ((Znth i composite_data (0 : Int)) = (0 : Int))) (PreH3 : (i <= 31623)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (2 <= ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (a)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH8 : (2 <= i)) (PreH9 : (i <= 31624)) (PreH10 : (pc = ((@Zlength Int) (prime_data)))) (PreH11 : ((0 : Int) <= pc)) (PreH12 : (pc < 4000)) (PreH13 : (((@Zlength Int) (composite_data)) = 31624)) (PreH14 : (PrimePrefixTable2 i prime_data composite_data)) ,
  (PrimePrefixTable2 (i + 1) (prime_data ++ (i :: (@List.nil Int))) composite_data)

noncomputable def solver_entail_wit_4_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (i : Int) (pc : Int) ,
forall (PreH1 : ((i * i) > 31623)) (PreH2 : ((Znth i composite_data (0 : Int)) = (0 : Int))) (PreH3 : (i <= 31623)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (2 <= ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (a)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH8 : (2 <= i)) (PreH9 : (i <= 31624)) (PreH10 : (pc = ((@Zlength Int) (prime_data)))) (PreH11 : ((0 : Int) <= pc)) (PreH12 : (pc < 4000)) (PreH13 : (((@Zlength Int) (composite_data)) = 31624)) (PreH14 : (PrimePrefixTable2 i prime_data composite_data)) ,
  ((pc + 1) < 4000)

noncomputable def solver_entail_wit_4_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (i : Int) (pc : Int) ,
forall (PreH1 : ((i * i) > 31623)) (PreH2 : ((Znth i composite_data (0 : Int)) = (0 : Int))) (PreH3 : (i <= 31623)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (2 <= ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (a)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH8 : (2 <= i)) (PreH9 : (i <= 31624)) (PreH10 : (pc = ((@Zlength Int) (prime_data)))) (PreH11 : ((0 : Int) <= pc)) (PreH12 : (pc < 4000)) (PreH13 : (((@Zlength Int) (composite_data)) = 31624)) (PreH14 : (PrimePrefixTable2 i prime_data composite_data)) ,
  ((pc + 1) = ((@Zlength Int) ((prime_data ++ (i :: (@List.nil Int))))))

noncomputable def solver_entail_wit_4_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (i : Int) (pc : Int) ,
forall (PreH1 : ((Znth i composite_data (0 : Int)) ≠ (0 : Int))) (PreH2 : (i <= 31623)) (PreH3 : (n = ((@Zlength Int) (a)))) (PreH4 : (2 <= ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (a)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH7 : (2 <= i)) (PreH8 : (i <= 31624)) (PreH9 : (pc = ((@Zlength Int) (prime_data)))) (PreH10 : ((0 : Int) <= pc)) (PreH11 : (pc < 4000)) (PreH12 : (((@Zlength Int) (composite_data)) = 31624)) (PreH13 : (PrimePrefixTable2 i prime_data composite_data)) ,
  (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
|--
  EX prime_data_2 : (List Int), EX composite_data_2 : (List Int),
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (2 <= ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (a)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000))) ” &&
  “ (2 <= (i + 1)) ” &&
  “ ((i + 1) <= 31624) ” &&
  “ (pc = ((@Zlength Int) (prime_data_2))) ” &&
  “ ((0 : Int) <= pc) ” &&
  “ (pc < 4000) ” &&
  “ (((@Zlength Int) (composite_data_2)) = 31624) ” &&
  “ (PrimePrefixTable2 (i + 1) prime_data_2 composite_data_2) ”
  &&  (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data_2)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data_2)
) ∨
(
forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (i : Int) (pc : Int) ,
forall (PreH1 : ((Znth i composite_data (0 : Int)) ≠ (0 : Int))) (PreH2 : (i <= 31623)) (PreH3 : (n = ((@Zlength Int) (a)))) (PreH4 : (2 <= ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (a)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH7 : (2 <= i)) (PreH8 : (i <= 31624)) (PreH9 : (pc = ((@Zlength Int) (prime_data)))) (PreH10 : ((0 : Int) <= pc)) (PreH11 : (pc < 4000)) (PreH12 : (((@Zlength Int) (composite_data)) = 31624)) (PreH13 : (PrimePrefixTable2 i prime_data composite_data)) ,
  TT && emp 
|--
  “ (PrimePrefixTable2 (i + 1) prime_data composite_data) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (i : Int) (pc : Int) ,
forall (PreH1 : ((Znth i composite_data (0 : Int)) ≠ (0 : Int))) (PreH2 : (i <= 31623)) (PreH3 : (n = ((@Zlength Int) (a)))) (PreH4 : (2 <= ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (a)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH7 : (2 <= i)) (PreH8 : (i <= 31624)) (PreH9 : (pc = ((@Zlength Int) (prime_data)))) (PreH10 : ((0 : Int) <= pc)) (PreH11 : (pc < 4000)) (PreH12 : (((@Zlength Int) (composite_data)) = 31624)) (PreH13 : (PrimePrefixTable2 i prime_data composite_data)) ,
  (PrimePrefixTable2 (i + 1) prime_data composite_data)

noncomputable def solver_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (i : Int) (pc : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (i > 31623)) (PreH3 : (n = ((@Zlength Int) (a)))) (PreH4 : (2 <= ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (a)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH7 : (2 <= i)) (PreH8 : (i <= 31624)) (PreH9 : (pc = ((@Zlength Int) (prime_data)))) (PreH10 : ((0 : Int) <= pc)) (PreH11 : (pc < 4000)) (PreH12 : (((@Zlength Int) (composite_data)) = 31624)) (PreH13 : (PrimePrefixTable2 i prime_data composite_data)) ,
  (intArray.undef_full retval (n * 10))
  ** (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
|--
  EX prime_data_2 : (List Int), EX composite_data_2 : (List Int), EX factor_data : (List Int),
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (2 <= ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (a)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (pc = ((@Zlength Int) (prime_data_2))) ” &&
  “ ((0 : Int) <= pc) ” &&
  “ (pc < 4000) ” &&
  “ (((@Zlength Int) (composite_data_2)) = 31624) ” &&
  “ ((0 : Int) = ((@Zlength Int) (factor_data))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((0 : Int) * 10)) ” &&
  “ (CompletePrimeTable prime_data_2) ” &&
  “ (PrimeFactorBagPrefix a (0 : Int) factor_data) ”
  &&  (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data_2)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data_2)
  ** (intArray.full retval (0 : Int) factor_data)
  ** (intArray.undef_seg retval (0 : Int) (n * 10))
) ∨
(
forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (i : Int) (pc : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (i > 31623)) (PreH3 : (n = ((@Zlength Int) (a)))) (PreH4 : (2 <= ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (a)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH7 : (2 <= i)) (PreH8 : (i <= 31624)) (PreH9 : (pc = ((@Zlength Int) (prime_data)))) (PreH10 : ((0 : Int) <= pc)) (PreH11 : (pc < 4000)) (PreH12 : (((@Zlength Int) (composite_data)) = 31624)) (PreH13 : (PrimePrefixTable2 i prime_data composite_data)) ,
  TT && emp 
|--
  “ (PrimeFactorBagPrefix a (0 : Int) (@List.nil Int)) ” &&
  “ (CompletePrimeTable prime_data) ” &&
  “ ((0 : Int) = ((@Zlength Int) ((@List.nil Int)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (i : Int) (pc : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (i > 31623)) (PreH3 : (n = ((@Zlength Int) (a)))) (PreH4 : (2 <= ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (a)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH7 : (2 <= i)) (PreH8 : (i <= 31624)) (PreH9 : (pc = ((@Zlength Int) (prime_data)))) (PreH10 : ((0 : Int) <= pc)) (PreH11 : (pc < 4000)) (PreH12 : (((@Zlength Int) (composite_data)) = 31624)) (PreH13 : (PrimePrefixTable2 i prime_data composite_data)) ,
  (PrimeFactorBagPrefix a (0 : Int) (@List.nil Int))

noncomputable def solver_entail_wit_5_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (i : Int) (pc : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (i > 31623)) (PreH3 : (n = ((@Zlength Int) (a)))) (PreH4 : (2 <= ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (a)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH7 : (2 <= i)) (PreH8 : (i <= 31624)) (PreH9 : (pc = ((@Zlength Int) (prime_data)))) (PreH10 : ((0 : Int) <= pc)) (PreH11 : (pc < 4000)) (PreH12 : (((@Zlength Int) (composite_data)) = 31624)) (PreH13 : (PrimePrefixTable2 i prime_data composite_data)) ,
  (CompletePrimeTable prime_data)

noncomputable def solver_entail_wit_5_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (i : Int) (pc : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (i > 31623)) (PreH3 : (n = ((@Zlength Int) (a)))) (PreH4 : (2 <= ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (a)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH7 : (2 <= i)) (PreH8 : (i <= 31624)) (PreH9 : (pc = ((@Zlength Int) (prime_data)))) (PreH10 : ((0 : Int) <= pc)) (PreH11 : (pc < 4000)) (PreH12 : (((@Zlength Int) (composite_data)) = 31624)) (PreH13 : (PrimePrefixTable2 i prime_data composite_data)) ,
  ((0 : Int) = ((@Zlength Int) ((@List.nil Int))))

noncomputable def solver_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (pc : Int) (count : Int) (factors : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (pc = ((@Zlength Int) (prime_data)))) (PreH9 : ((0 : Int) <= pc)) (PreH10 : (pc < 4000)) (PreH11 : (((@Zlength Int) (composite_data)) = 31624)) (PreH12 : (count = ((@Zlength Int) (factor_data)))) (PreH13 : ((0 : Int) <= count)) (PreH14 : (count <= (i * 10))) (PreH15 : (CompletePrimeTable prime_data)) (PreH16 : (PrimeFactorBagPrefix a i factor_data)) ,
  (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** (intArray.full factors count factor_data)
  ** (intArray.undef_seg factors count (n * 10))
|--
  EX prime_data_2 : (List Int), EX composite_data_2 : (List Int), EX factor_data_2 : (List Int),
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (2 <= ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (a)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= pc) ” &&
  “ (1 <= (Znth i a (0 : Int))) ” &&
  “ ((Znth i a (0 : Int)) <= 1000000000) ” &&
  “ (pc = ((@Zlength Int) (prime_data_2))) ” &&
  “ ((0 : Int) <= pc) ” &&
  “ (pc < 4000) ” &&
  “ (((@Zlength Int) (composite_data_2)) = 31624) ” &&
  “ (count = ((@Zlength Int) (factor_data_2))) ” &&
  “ ((0 : Int) <= count) ” &&
  “ (count <= ((i * 10) + 9)) ” &&
  “ (CompletePrimeTable prime_data_2) ” &&
  “ (FactorScanState a prime_data_2 i (0 : Int) (Znth i a (0 : Int)) factor_data_2) ” &&
  “ (FactorScanState2 a prime_data_2 i (0 : Int) (Znth i a (0 : Int)) factor_data_2) ” &&
  “ (FactorAppendCapacity prime_data_2 i (0 : Int) (Znth i a (0 : Int)) count) ”
  &&  (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data_2)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data_2)
  ** (intArray.full factors count factor_data_2)
  ** (intArray.undef_seg factors count (n * 10))
) ∨
(
forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (pc : Int) (count : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (pc = ((@Zlength Int) (prime_data)))) (PreH9 : ((0 : Int) <= pc)) (PreH10 : (pc < 4000)) (PreH11 : (((@Zlength Int) (composite_data)) = 31624)) (PreH12 : (count = ((@Zlength Int) (factor_data)))) (PreH13 : ((0 : Int) <= count)) (PreH14 : (count <= (i * 10))) (PreH15 : (CompletePrimeTable prime_data)) (PreH16 : (PrimeFactorBagPrefix a i factor_data)) ,
  TT && emp 
|--
  “ (FactorAppendCapacity prime_data i (0 : Int) (Znth i a (0 : Int)) count) ” &&
  “ (FactorScanState2 a prime_data i (0 : Int) (Znth i a (0 : Int)) factor_data) ” &&
  “ (FactorScanState a prime_data i (0 : Int) (Znth i a (0 : Int)) factor_data) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (pc : Int) (count : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (pc = ((@Zlength Int) (prime_data)))) (PreH9 : ((0 : Int) <= pc)) (PreH10 : (pc < 4000)) (PreH11 : (((@Zlength Int) (composite_data)) = 31624)) (PreH12 : (count = ((@Zlength Int) (factor_data)))) (PreH13 : ((0 : Int) <= count)) (PreH14 : (count <= (i * 10))) (PreH15 : (CompletePrimeTable prime_data)) (PreH16 : (PrimeFactorBagPrefix a i factor_data)) ,
  (FactorAppendCapacity prime_data i (0 : Int) (Znth i a (0 : Int)) count)

noncomputable def solver_entail_wit_6_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (pc : Int) (count : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (pc = ((@Zlength Int) (prime_data)))) (PreH9 : ((0 : Int) <= pc)) (PreH10 : (pc < 4000)) (PreH11 : (((@Zlength Int) (composite_data)) = 31624)) (PreH12 : (count = ((@Zlength Int) (factor_data)))) (PreH13 : ((0 : Int) <= count)) (PreH14 : (count <= (i * 10))) (PreH15 : (CompletePrimeTable prime_data)) (PreH16 : (PrimeFactorBagPrefix a i factor_data)) ,
  (FactorScanState2 a prime_data i (0 : Int) (Znth i a (0 : Int)) factor_data)

noncomputable def solver_entail_wit_6_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (pc : Int) (count : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (pc = ((@Zlength Int) (prime_data)))) (PreH9 : ((0 : Int) <= pc)) (PreH10 : (pc < 4000)) (PreH11 : (((@Zlength Int) (composite_data)) = 31624)) (PreH12 : (count = ((@Zlength Int) (factor_data)))) (PreH13 : ((0 : Int) <= count)) (PreH14 : (count <= (i * 10))) (PreH15 : (CompletePrimeTable prime_data)) (PreH16 : (PrimeFactorBagPrefix a i factor_data)) ,
  (FactorScanState a prime_data i (0 : Int) (Znth i a (0 : Int)) factor_data)

noncomputable def solver_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) (factors : Int) ,
forall (PreH1 : ((Z.rem x (Znth j prime_data (0 : Int))) = (0 : Int))) (PreH2 : (((Znth j prime_data (0 : Int)) * (Znth j prime_data (0 : Int))) <= x)) (PreH3 : (j < pc)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (2 <= ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (a)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= pc)) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000000)) (PreH14 : (pc = ((@Zlength Int) (prime_data)))) (PreH15 : ((0 : Int) <= pc)) (PreH16 : (pc < 4000)) (PreH17 : (((@Zlength Int) (composite_data)) = 31624)) (PreH18 : (count = ((@Zlength Int) (factor_data)))) (PreH19 : ((0 : Int) <= count)) (PreH20 : (count <= ((i * 10) + 9))) (PreH21 : (CompletePrimeTable prime_data)) (PreH22 : (FactorScanState a prime_data i j x factor_data)) (PreH23 : (FactorScanState2 a prime_data i j x factor_data)) (PreH24 : (FactorAppendCapacity prime_data i j x count)) ,
  (intArray.full factors (count + 1) (factor_data ++ ((Znth j prime_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg factors (count + 1) (n * 10))
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.full values n a)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
|--
  EX prime_data_2 : (List Int), EX composite_data_2 : (List Int), EX factor_data_2 : (List Int),
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (2 <= ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (a)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < pc) ” &&
  “ (1 <= x) ” &&
  “ (x <= 1000000000) ” &&
  “ (pc = ((@Zlength Int) (prime_data_2))) ” &&
  “ ((0 : Int) <= pc) ” &&
  “ (pc < 4000) ” &&
  “ (((@Zlength Int) (composite_data_2)) = 31624) ” &&
  “ ((count + 1) = ((@Zlength Int) (factor_data_2))) ” &&
  “ (1 <= (count + 1)) ” &&
  “ ((count + 1) <= ((i * 10) + 9)) ” &&
  “ (CompletePrimeTable prime_data_2) ” &&
  “ (FactorDivideState a prime_data_2 i j x factor_data_2) ” &&
  “ (FactorDivideState2 a prime_data_2 i j x factor_data_2) ”
  &&  (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data_2)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data_2)
  ** (intArray.full factors (count + 1) factor_data_2)
  ** (intArray.undef_seg factors (count + 1) (n * 10))
) ∨
(
forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) ,
forall (PreH1 : ((Z.rem x (Znth j prime_data (0 : Int))) = (0 : Int))) (PreH2 : (((Znth j prime_data (0 : Int)) * (Znth j prime_data (0 : Int))) <= x)) (PreH3 : (j < pc)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (2 <= ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (a)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= pc)) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000000)) (PreH14 : (pc = ((@Zlength Int) (prime_data)))) (PreH15 : ((0 : Int) <= pc)) (PreH16 : (pc < 4000)) (PreH17 : (((@Zlength Int) (composite_data)) = 31624)) (PreH18 : (count = ((@Zlength Int) (factor_data)))) (PreH19 : ((0 : Int) <= count)) (PreH20 : (count <= ((i * 10) + 9))) (PreH21 : (CompletePrimeTable prime_data)) (PreH22 : (FactorScanState a prime_data i j x factor_data)) (PreH23 : (FactorScanState2 a prime_data i j x factor_data)) (PreH24 : (FactorAppendCapacity prime_data i j x count)) ,
  TT && emp 
|--
  “ (FactorDivideState2 a prime_data i j x (factor_data ++ ((Znth j prime_data (0 : Int)) :: (@List.nil Int)))) ” &&
  “ (FactorDivideState a prime_data i j x (factor_data ++ ((Znth j prime_data (0 : Int)) :: (@List.nil Int)))) ” &&
  “ ((count + 1) <= ((i * 10) + 9)) ” &&
  “ ((count + 1) = ((@Zlength Int) ((factor_data ++ ((Znth j prime_data (0 : Int)) :: (@List.nil Int)))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) ,
forall (PreH1 : ((Z.rem x (Znth j prime_data (0 : Int))) = (0 : Int))) (PreH2 : (((Znth j prime_data (0 : Int)) * (Znth j prime_data (0 : Int))) <= x)) (PreH3 : (j < pc)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (2 <= ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (a)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= pc)) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000000)) (PreH14 : (pc = ((@Zlength Int) (prime_data)))) (PreH15 : ((0 : Int) <= pc)) (PreH16 : (pc < 4000)) (PreH17 : (((@Zlength Int) (composite_data)) = 31624)) (PreH18 : (count = ((@Zlength Int) (factor_data)))) (PreH19 : ((0 : Int) <= count)) (PreH20 : (count <= ((i * 10) + 9))) (PreH21 : (CompletePrimeTable prime_data)) (PreH22 : (FactorScanState a prime_data i j x factor_data)) (PreH23 : (FactorScanState2 a prime_data i j x factor_data)) (PreH24 : (FactorAppendCapacity prime_data i j x count)) ,
  (FactorDivideState2 a prime_data i j x (factor_data ++ ((Znth j prime_data (0 : Int)) :: (@List.nil Int))))

noncomputable def solver_entail_wit_7_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) ,
forall (PreH1 : ((Z.rem x (Znth j prime_data (0 : Int))) = (0 : Int))) (PreH2 : (((Znth j prime_data (0 : Int)) * (Znth j prime_data (0 : Int))) <= x)) (PreH3 : (j < pc)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (2 <= ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (a)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= pc)) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000000)) (PreH14 : (pc = ((@Zlength Int) (prime_data)))) (PreH15 : ((0 : Int) <= pc)) (PreH16 : (pc < 4000)) (PreH17 : (((@Zlength Int) (composite_data)) = 31624)) (PreH18 : (count = ((@Zlength Int) (factor_data)))) (PreH19 : ((0 : Int) <= count)) (PreH20 : (count <= ((i * 10) + 9))) (PreH21 : (CompletePrimeTable prime_data)) (PreH22 : (FactorScanState a prime_data i j x factor_data)) (PreH23 : (FactorScanState2 a prime_data i j x factor_data)) (PreH24 : (FactorAppendCapacity prime_data i j x count)) ,
  (FactorDivideState a prime_data i j x (factor_data ++ ((Znth j prime_data (0 : Int)) :: (@List.nil Int))))

noncomputable def solver_entail_wit_7_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) ,
forall (PreH1 : ((Z.rem x (Znth j prime_data (0 : Int))) = (0 : Int))) (PreH2 : (((Znth j prime_data (0 : Int)) * (Znth j prime_data (0 : Int))) <= x)) (PreH3 : (j < pc)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (2 <= ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (a)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= pc)) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000000)) (PreH14 : (pc = ((@Zlength Int) (prime_data)))) (PreH15 : ((0 : Int) <= pc)) (PreH16 : (pc < 4000)) (PreH17 : (((@Zlength Int) (composite_data)) = 31624)) (PreH18 : (count = ((@Zlength Int) (factor_data)))) (PreH19 : ((0 : Int) <= count)) (PreH20 : (count <= ((i * 10) + 9))) (PreH21 : (CompletePrimeTable prime_data)) (PreH22 : (FactorScanState a prime_data i j x factor_data)) (PreH23 : (FactorScanState2 a prime_data i j x factor_data)) (PreH24 : (FactorAppendCapacity prime_data i j x count)) ,
  ((count + 1) <= ((i * 10) + 9))

noncomputable def solver_entail_wit_7_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) ,
forall (PreH1 : ((Z.rem x (Znth j prime_data (0 : Int))) = (0 : Int))) (PreH2 : (((Znth j prime_data (0 : Int)) * (Znth j prime_data (0 : Int))) <= x)) (PreH3 : (j < pc)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (2 <= ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (a)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= pc)) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000000)) (PreH14 : (pc = ((@Zlength Int) (prime_data)))) (PreH15 : ((0 : Int) <= pc)) (PreH16 : (pc < 4000)) (PreH17 : (((@Zlength Int) (composite_data)) = 31624)) (PreH18 : (count = ((@Zlength Int) (factor_data)))) (PreH19 : ((0 : Int) <= count)) (PreH20 : (count <= ((i * 10) + 9))) (PreH21 : (CompletePrimeTable prime_data)) (PreH22 : (FactorScanState a prime_data i j x factor_data)) (PreH23 : (FactorScanState2 a prime_data i j x factor_data)) (PreH24 : (FactorAppendCapacity prime_data i j x count)) ,
  ((count + 1) = ((@Zlength Int) ((factor_data ++ ((Znth j prime_data (0 : Int)) :: (@List.nil Int))))))

noncomputable def solver_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) (factors : Int) ,
forall (PreH1 : ((Z.rem x (Znth j prime_data (0 : Int))) = (0 : Int))) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j < pc)) (PreH10 : (1 <= x)) (PreH11 : (x <= 1000000000)) (PreH12 : (pc = ((@Zlength Int) (prime_data)))) (PreH13 : ((0 : Int) <= pc)) (PreH14 : (pc < 4000)) (PreH15 : (((@Zlength Int) (composite_data)) = 31624)) (PreH16 : (count = ((@Zlength Int) (factor_data)))) (PreH17 : (1 <= count)) (PreH18 : (count <= ((i * 10) + 9))) (PreH19 : (CompletePrimeTable prime_data)) (PreH20 : (FactorDivideState a prime_data i j x factor_data)) (PreH21 : (FactorDivideState2 a prime_data i j x factor_data)) ,
  (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.full values n a)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** (intArray.full factors count factor_data)
  ** (intArray.undef_seg factors count (n * 10))
|--
  EX prime_data_2 : (List Int), EX composite_data_2 : (List Int), EX factor_data_2 : (List Int),
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (2 <= ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (a)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < pc) ” &&
  “ (1 <= (Z.quot x (Znth j prime_data (0 : Int)))) ” &&
  “ ((Z.quot x (Znth j prime_data (0 : Int))) <= 1000000000) ” &&
  “ (pc = ((@Zlength Int) (prime_data_2))) ” &&
  “ ((0 : Int) <= pc) ” &&
  “ (pc < 4000) ” &&
  “ (((@Zlength Int) (composite_data_2)) = 31624) ” &&
  “ (count = ((@Zlength Int) (factor_data_2))) ” &&
  “ (1 <= count) ” &&
  “ (count <= ((i * 10) + 9)) ” &&
  “ (CompletePrimeTable prime_data_2) ” &&
  “ (FactorDivideState a prime_data_2 i j (Z.quot x (Znth j prime_data (0 : Int))) factor_data_2) ” &&
  “ (FactorDivideState2 a prime_data_2 i j (Z.quot x (Znth j prime_data (0 : Int))) factor_data_2) ”
  &&  (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data_2)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data_2)
  ** (intArray.full factors count factor_data_2)
  ** (intArray.undef_seg factors count (n * 10))
) ∨
(
forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) ,
forall (PreH1 : ((Z.rem x (Znth j prime_data (0 : Int))) = (0 : Int))) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j < pc)) (PreH10 : (1 <= x)) (PreH11 : (x <= 1000000000)) (PreH12 : (pc = ((@Zlength Int) (prime_data)))) (PreH13 : ((0 : Int) <= pc)) (PreH14 : (pc < 4000)) (PreH15 : (((@Zlength Int) (composite_data)) = 31624)) (PreH16 : (count = ((@Zlength Int) (factor_data)))) (PreH17 : (1 <= count)) (PreH18 : (count <= ((i * 10) + 9))) (PreH19 : (CompletePrimeTable prime_data)) (PreH20 : (FactorDivideState a prime_data i j x factor_data)) (PreH21 : (FactorDivideState2 a prime_data i j x factor_data)) ,
  TT && emp 
|--
  “ (FactorDivideState2 a prime_data i j (Z.quot x (Znth j prime_data (0 : Int))) factor_data) ” &&
  “ (FactorDivideState a prime_data i j (Z.quot x (Znth j prime_data (0 : Int))) factor_data) ” &&
  “ ((Z.quot x (Znth j prime_data (0 : Int))) <= 1000000000) ” &&
  “ (1 <= (Z.quot x (Znth j prime_data (0 : Int)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_8_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) ,
forall (PreH1 : ((Z.rem x (Znth j prime_data (0 : Int))) = (0 : Int))) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j < pc)) (PreH10 : (1 <= x)) (PreH11 : (x <= 1000000000)) (PreH12 : (pc = ((@Zlength Int) (prime_data)))) (PreH13 : ((0 : Int) <= pc)) (PreH14 : (pc < 4000)) (PreH15 : (((@Zlength Int) (composite_data)) = 31624)) (PreH16 : (count = ((@Zlength Int) (factor_data)))) (PreH17 : (1 <= count)) (PreH18 : (count <= ((i * 10) + 9))) (PreH19 : (CompletePrimeTable prime_data)) (PreH20 : (FactorDivideState a prime_data i j x factor_data)) (PreH21 : (FactorDivideState2 a prime_data i j x factor_data)) ,
  (FactorDivideState2 a prime_data i j (Z.quot x (Znth j prime_data (0 : Int))) factor_data)

noncomputable def solver_entail_wit_8_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) ,
forall (PreH1 : ((Z.rem x (Znth j prime_data (0 : Int))) = (0 : Int))) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j < pc)) (PreH10 : (1 <= x)) (PreH11 : (x <= 1000000000)) (PreH12 : (pc = ((@Zlength Int) (prime_data)))) (PreH13 : ((0 : Int) <= pc)) (PreH14 : (pc < 4000)) (PreH15 : (((@Zlength Int) (composite_data)) = 31624)) (PreH16 : (count = ((@Zlength Int) (factor_data)))) (PreH17 : (1 <= count)) (PreH18 : (count <= ((i * 10) + 9))) (PreH19 : (CompletePrimeTable prime_data)) (PreH20 : (FactorDivideState a prime_data i j x factor_data)) (PreH21 : (FactorDivideState2 a prime_data i j x factor_data)) ,
  (FactorDivideState a prime_data i j (Z.quot x (Znth j prime_data (0 : Int))) factor_data)

noncomputable def solver_entail_wit_8_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) ,
forall (PreH1 : ((Z.rem x (Znth j prime_data (0 : Int))) = (0 : Int))) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j < pc)) (PreH10 : (1 <= x)) (PreH11 : (x <= 1000000000)) (PreH12 : (pc = ((@Zlength Int) (prime_data)))) (PreH13 : ((0 : Int) <= pc)) (PreH14 : (pc < 4000)) (PreH15 : (((@Zlength Int) (composite_data)) = 31624)) (PreH16 : (count = ((@Zlength Int) (factor_data)))) (PreH17 : (1 <= count)) (PreH18 : (count <= ((i * 10) + 9))) (PreH19 : (CompletePrimeTable prime_data)) (PreH20 : (FactorDivideState a prime_data i j x factor_data)) (PreH21 : (FactorDivideState2 a prime_data i j x factor_data)) ,
  ((Z.quot x (Znth j prime_data (0 : Int))) <= 1000000000)

noncomputable def solver_entail_wit_8_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) ,
forall (PreH1 : ((Z.rem x (Znth j prime_data (0 : Int))) = (0 : Int))) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j < pc)) (PreH10 : (1 <= x)) (PreH11 : (x <= 1000000000)) (PreH12 : (pc = ((@Zlength Int) (prime_data)))) (PreH13 : ((0 : Int) <= pc)) (PreH14 : (pc < 4000)) (PreH15 : (((@Zlength Int) (composite_data)) = 31624)) (PreH16 : (count = ((@Zlength Int) (factor_data)))) (PreH17 : (1 <= count)) (PreH18 : (count <= ((i * 10) + 9))) (PreH19 : (CompletePrimeTable prime_data)) (PreH20 : (FactorDivideState a prime_data i j x factor_data)) (PreH21 : (FactorDivideState2 a prime_data i j x factor_data)) ,
  (1 <= (Z.quot x (Znth j prime_data (0 : Int))))

noncomputable def solver_entail_wit_9_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) (factors : Int) ,
forall (PreH1 : ((Z.rem x (Znth j prime_data (0 : Int))) ≠ (0 : Int))) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j < pc)) (PreH10 : (1 <= x)) (PreH11 : (x <= 1000000000)) (PreH12 : (pc = ((@Zlength Int) (prime_data)))) (PreH13 : ((0 : Int) <= pc)) (PreH14 : (pc < 4000)) (PreH15 : (((@Zlength Int) (composite_data)) = 31624)) (PreH16 : (count = ((@Zlength Int) (factor_data)))) (PreH17 : (1 <= count)) (PreH18 : (count <= ((i * 10) + 9))) (PreH19 : (CompletePrimeTable prime_data)) (PreH20 : (FactorDivideState a prime_data i j x factor_data)) (PreH21 : (FactorDivideState2 a prime_data i j x factor_data)) ,
  (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.full values n a)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** (intArray.full factors count factor_data)
  ** (intArray.undef_seg factors count (n * 10))
|--
  EX prime_data_2 : (List Int), EX composite_data_2 : (List Int), EX factor_data_2 : (List Int),
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (2 <= ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (a)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= pc) ” &&
  “ (1 <= x) ” &&
  “ (x <= 1000000000) ” &&
  “ (pc = ((@Zlength Int) (prime_data_2))) ” &&
  “ ((0 : Int) <= pc) ” &&
  “ (pc < 4000) ” &&
  “ (((@Zlength Int) (composite_data_2)) = 31624) ” &&
  “ (count = ((@Zlength Int) (factor_data_2))) ” &&
  “ ((0 : Int) <= count) ” &&
  “ (count <= ((i * 10) + 9)) ” &&
  “ (CompletePrimeTable prime_data_2) ” &&
  “ (FactorScanState a prime_data_2 i (j + 1) x factor_data_2) ” &&
  “ (FactorScanState2 a prime_data_2 i (j + 1) x factor_data_2) ” &&
  “ (FactorAppendCapacity prime_data_2 i (j + 1) x count) ”
  &&  (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data_2)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data_2)
  ** (intArray.full factors count factor_data_2)
  ** (intArray.undef_seg factors count (n * 10))
) ∨
(
forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) ,
forall (PreH1 : ((Z.rem x (Znth j prime_data (0 : Int))) ≠ (0 : Int))) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j < pc)) (PreH10 : (1 <= x)) (PreH11 : (x <= 1000000000)) (PreH12 : (pc = ((@Zlength Int) (prime_data)))) (PreH13 : ((0 : Int) <= pc)) (PreH14 : (pc < 4000)) (PreH15 : (((@Zlength Int) (composite_data)) = 31624)) (PreH16 : (count = ((@Zlength Int) (factor_data)))) (PreH17 : (1 <= count)) (PreH18 : (count <= ((i * 10) + 9))) (PreH19 : (CompletePrimeTable prime_data)) (PreH20 : (FactorDivideState a prime_data i j x factor_data)) (PreH21 : (FactorDivideState2 a prime_data i j x factor_data)) ,
  TT && emp 
|--
  “ (FactorAppendCapacity prime_data i (j + 1) x count) ” &&
  “ (FactorScanState2 a prime_data i (j + 1) x factor_data) ” &&
  “ (FactorScanState a prime_data i (j + 1) x factor_data) ”
  &&  emp
)

noncomputable def solver_entail_wit_9_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) ,
forall (PreH1 : ((Z.rem x (Znth j prime_data (0 : Int))) ≠ (0 : Int))) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j < pc)) (PreH10 : (1 <= x)) (PreH11 : (x <= 1000000000)) (PreH12 : (pc = ((@Zlength Int) (prime_data)))) (PreH13 : ((0 : Int) <= pc)) (PreH14 : (pc < 4000)) (PreH15 : (((@Zlength Int) (composite_data)) = 31624)) (PreH16 : (count = ((@Zlength Int) (factor_data)))) (PreH17 : (1 <= count)) (PreH18 : (count <= ((i * 10) + 9))) (PreH19 : (CompletePrimeTable prime_data)) (PreH20 : (FactorDivideState a prime_data i j x factor_data)) (PreH21 : (FactorDivideState2 a prime_data i j x factor_data)) ,
  (FactorAppendCapacity prime_data i (j + 1) x count)

noncomputable def solver_entail_wit_9_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) ,
forall (PreH1 : ((Z.rem x (Znth j prime_data (0 : Int))) ≠ (0 : Int))) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j < pc)) (PreH10 : (1 <= x)) (PreH11 : (x <= 1000000000)) (PreH12 : (pc = ((@Zlength Int) (prime_data)))) (PreH13 : ((0 : Int) <= pc)) (PreH14 : (pc < 4000)) (PreH15 : (((@Zlength Int) (composite_data)) = 31624)) (PreH16 : (count = ((@Zlength Int) (factor_data)))) (PreH17 : (1 <= count)) (PreH18 : (count <= ((i * 10) + 9))) (PreH19 : (CompletePrimeTable prime_data)) (PreH20 : (FactorDivideState a prime_data i j x factor_data)) (PreH21 : (FactorDivideState2 a prime_data i j x factor_data)) ,
  (FactorScanState2 a prime_data i (j + 1) x factor_data)

noncomputable def solver_entail_wit_9_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) ,
forall (PreH1 : ((Z.rem x (Znth j prime_data (0 : Int))) ≠ (0 : Int))) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j < pc)) (PreH10 : (1 <= x)) (PreH11 : (x <= 1000000000)) (PreH12 : (pc = ((@Zlength Int) (prime_data)))) (PreH13 : ((0 : Int) <= pc)) (PreH14 : (pc < 4000)) (PreH15 : (((@Zlength Int) (composite_data)) = 31624)) (PreH16 : (count = ((@Zlength Int) (factor_data)))) (PreH17 : (1 <= count)) (PreH18 : (count <= ((i * 10) + 9))) (PreH19 : (CompletePrimeTable prime_data)) (PreH20 : (FactorDivideState a prime_data i j x factor_data)) (PreH21 : (FactorDivideState2 a prime_data i j x factor_data)) ,
  (FactorScanState a prime_data i (j + 1) x factor_data)

noncomputable def solver_entail_wit_9_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) (factors : Int) ,
forall (PreH1 : ((Z.rem x (Znth j prime_data (0 : Int))) ≠ (0 : Int))) (PreH2 : (((Znth j prime_data (0 : Int)) * (Znth j prime_data (0 : Int))) <= x)) (PreH3 : (j < pc)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (2 <= ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (a)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= pc)) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000000)) (PreH14 : (pc = ((@Zlength Int) (prime_data)))) (PreH15 : ((0 : Int) <= pc)) (PreH16 : (pc < 4000)) (PreH17 : (((@Zlength Int) (composite_data)) = 31624)) (PreH18 : (count = ((@Zlength Int) (factor_data)))) (PreH19 : ((0 : Int) <= count)) (PreH20 : (count <= ((i * 10) + 9))) (PreH21 : (CompletePrimeTable prime_data)) (PreH22 : (FactorScanState a prime_data i j x factor_data)) (PreH23 : (FactorScanState2 a prime_data i j x factor_data)) (PreH24 : (FactorAppendCapacity prime_data i j x count)) ,
  (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.full values n a)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** (intArray.full factors count factor_data)
  ** (intArray.undef_seg factors count (n * 10))
|--
  EX prime_data_2 : (List Int), EX composite_data_2 : (List Int), EX factor_data_2 : (List Int),
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (2 <= ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (a)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= pc) ” &&
  “ (1 <= x) ” &&
  “ (x <= 1000000000) ” &&
  “ (pc = ((@Zlength Int) (prime_data_2))) ” &&
  “ ((0 : Int) <= pc) ” &&
  “ (pc < 4000) ” &&
  “ (((@Zlength Int) (composite_data_2)) = 31624) ” &&
  “ (count = ((@Zlength Int) (factor_data_2))) ” &&
  “ ((0 : Int) <= count) ” &&
  “ (count <= ((i * 10) + 9)) ” &&
  “ (CompletePrimeTable prime_data_2) ” &&
  “ (FactorScanState a prime_data_2 i (j + 1) x factor_data_2) ” &&
  “ (FactorScanState2 a prime_data_2 i (j + 1) x factor_data_2) ” &&
  “ (FactorAppendCapacity prime_data_2 i (j + 1) x count) ”
  &&  (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data_2)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data_2)
  ** (intArray.full factors count factor_data_2)
  ** (intArray.undef_seg factors count (n * 10))
) ∨
(
forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) ,
forall (PreH1 : ((Z.rem x (Znth j prime_data (0 : Int))) ≠ (0 : Int))) (PreH2 : (((Znth j prime_data (0 : Int)) * (Znth j prime_data (0 : Int))) <= x)) (PreH3 : (j < pc)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (2 <= ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (a)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= pc)) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000000)) (PreH14 : (pc = ((@Zlength Int) (prime_data)))) (PreH15 : ((0 : Int) <= pc)) (PreH16 : (pc < 4000)) (PreH17 : (((@Zlength Int) (composite_data)) = 31624)) (PreH18 : (count = ((@Zlength Int) (factor_data)))) (PreH19 : ((0 : Int) <= count)) (PreH20 : (count <= ((i * 10) + 9))) (PreH21 : (CompletePrimeTable prime_data)) (PreH22 : (FactorScanState a prime_data i j x factor_data)) (PreH23 : (FactorScanState2 a prime_data i j x factor_data)) (PreH24 : (FactorAppendCapacity prime_data i j x count)) ,
  TT && emp 
|--
  “ (FactorAppendCapacity prime_data i (j + 1) x count) ” &&
  “ (FactorScanState2 a prime_data i (j + 1) x factor_data) ” &&
  “ (FactorScanState a prime_data i (j + 1) x factor_data) ”
  &&  emp
)

noncomputable def solver_entail_wit_9_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) ,
forall (PreH1 : ((Z.rem x (Znth j prime_data (0 : Int))) ≠ (0 : Int))) (PreH2 : (((Znth j prime_data (0 : Int)) * (Znth j prime_data (0 : Int))) <= x)) (PreH3 : (j < pc)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (2 <= ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (a)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= pc)) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000000)) (PreH14 : (pc = ((@Zlength Int) (prime_data)))) (PreH15 : ((0 : Int) <= pc)) (PreH16 : (pc < 4000)) (PreH17 : (((@Zlength Int) (composite_data)) = 31624)) (PreH18 : (count = ((@Zlength Int) (factor_data)))) (PreH19 : ((0 : Int) <= count)) (PreH20 : (count <= ((i * 10) + 9))) (PreH21 : (CompletePrimeTable prime_data)) (PreH22 : (FactorScanState a prime_data i j x factor_data)) (PreH23 : (FactorScanState2 a prime_data i j x factor_data)) (PreH24 : (FactorAppendCapacity prime_data i j x count)) ,
  (FactorAppendCapacity prime_data i (j + 1) x count)

noncomputable def solver_entail_wit_9_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) ,
forall (PreH1 : ((Z.rem x (Znth j prime_data (0 : Int))) ≠ (0 : Int))) (PreH2 : (((Znth j prime_data (0 : Int)) * (Znth j prime_data (0 : Int))) <= x)) (PreH3 : (j < pc)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (2 <= ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (a)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= pc)) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000000)) (PreH14 : (pc = ((@Zlength Int) (prime_data)))) (PreH15 : ((0 : Int) <= pc)) (PreH16 : (pc < 4000)) (PreH17 : (((@Zlength Int) (composite_data)) = 31624)) (PreH18 : (count = ((@Zlength Int) (factor_data)))) (PreH19 : ((0 : Int) <= count)) (PreH20 : (count <= ((i * 10) + 9))) (PreH21 : (CompletePrimeTable prime_data)) (PreH22 : (FactorScanState a prime_data i j x factor_data)) (PreH23 : (FactorScanState2 a prime_data i j x factor_data)) (PreH24 : (FactorAppendCapacity prime_data i j x count)) ,
  (FactorScanState2 a prime_data i (j + 1) x factor_data)

noncomputable def solver_entail_wit_9_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) ,
forall (PreH1 : ((Z.rem x (Znth j prime_data (0 : Int))) ≠ (0 : Int))) (PreH2 : (((Znth j prime_data (0 : Int)) * (Znth j prime_data (0 : Int))) <= x)) (PreH3 : (j < pc)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (2 <= ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (a)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= pc)) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000000)) (PreH14 : (pc = ((@Zlength Int) (prime_data)))) (PreH15 : ((0 : Int) <= pc)) (PreH16 : (pc < 4000)) (PreH17 : (((@Zlength Int) (composite_data)) = 31624)) (PreH18 : (count = ((@Zlength Int) (factor_data)))) (PreH19 : ((0 : Int) <= count)) (PreH20 : (count <= ((i * 10) + 9))) (PreH21 : (CompletePrimeTable prime_data)) (PreH22 : (FactorScanState a prime_data i j x factor_data)) (PreH23 : (FactorScanState2 a prime_data i j x factor_data)) (PreH24 : (FactorAppendCapacity prime_data i j x count)) ,
  (FactorScanState a prime_data i (j + 1) x factor_data)

noncomputable def solver_entail_wit_10_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) (factors : Int) ,
forall (PreH1 : (x > 1)) (PreH2 : (j >= pc)) (PreH3 : (n = ((@Zlength Int) (a)))) (PreH4 : (2 <= ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (a)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= pc)) (PreH11 : (1 <= x)) (PreH12 : (x <= 1000000000)) (PreH13 : (pc = ((@Zlength Int) (prime_data)))) (PreH14 : ((0 : Int) <= pc)) (PreH15 : (pc < 4000)) (PreH16 : (((@Zlength Int) (composite_data)) = 31624)) (PreH17 : (count = ((@Zlength Int) (factor_data)))) (PreH18 : ((0 : Int) <= count)) (PreH19 : (count <= ((i * 10) + 9))) (PreH20 : (CompletePrimeTable prime_data)) (PreH21 : (FactorScanState a prime_data i j x factor_data)) (PreH22 : (FactorScanState2 a prime_data i j x factor_data)) (PreH23 : (FactorAppendCapacity prime_data i j x count)) ,
  (intArray.full factors (count + 1) (factor_data ++ (x :: (@List.nil Int))))
  ** (intArray.undef_seg factors (count + 1) (n * 10))
  ** (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
|--
  EX prime_data_2 : (List Int), EX composite_data_2 : (List Int), EX factor_data_2 : (List Int),
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (2 <= ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (a)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (pc = ((@Zlength Int) (prime_data_2))) ” &&
  “ ((0 : Int) <= pc) ” &&
  “ (pc < 4000) ” &&
  “ (((@Zlength Int) (composite_data_2)) = 31624) ” &&
  “ ((count + 1) = ((@Zlength Int) (factor_data_2))) ” &&
  “ ((0 : Int) <= (count + 1)) ” &&
  “ ((count + 1) <= ((i + 1) * 10)) ” &&
  “ (CompletePrimeTable prime_data_2) ” &&
  “ (PrimeFactorBagPrefix a (i + 1) factor_data_2) ”
  &&  (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data_2)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data_2)
  ** (intArray.full factors (count + 1) factor_data_2)
  ** (intArray.undef_seg factors (count + 1) (n * 10))
) ∨
(
forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) ,
forall (PreH1 : (x > 1)) (PreH2 : (j >= pc)) (PreH3 : (n = ((@Zlength Int) (a)))) (PreH4 : (2 <= ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (a)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= pc)) (PreH11 : (1 <= x)) (PreH12 : (x <= 1000000000)) (PreH13 : (pc = ((@Zlength Int) (prime_data)))) (PreH14 : ((0 : Int) <= pc)) (PreH15 : (pc < 4000)) (PreH16 : (((@Zlength Int) (composite_data)) = 31624)) (PreH17 : (count = ((@Zlength Int) (factor_data)))) (PreH18 : ((0 : Int) <= count)) (PreH19 : (count <= ((i * 10) + 9))) (PreH20 : (CompletePrimeTable prime_data)) (PreH21 : (FactorScanState a prime_data i j x factor_data)) (PreH22 : (FactorScanState2 a prime_data i j x factor_data)) (PreH23 : (FactorAppendCapacity prime_data i j x count)) ,
  TT && emp 
|--
  “ (PrimeFactorBagPrefix a (i + 1) (factor_data ++ (x :: (@List.nil Int)))) ” &&
  “ ((count + 1) = ((@Zlength Int) ((factor_data ++ (x :: (@List.nil Int)))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_10_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) ,
forall (PreH1 : (x > 1)) (PreH2 : (j >= pc)) (PreH3 : (n = ((@Zlength Int) (a)))) (PreH4 : (2 <= ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (a)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= pc)) (PreH11 : (1 <= x)) (PreH12 : (x <= 1000000000)) (PreH13 : (pc = ((@Zlength Int) (prime_data)))) (PreH14 : ((0 : Int) <= pc)) (PreH15 : (pc < 4000)) (PreH16 : (((@Zlength Int) (composite_data)) = 31624)) (PreH17 : (count = ((@Zlength Int) (factor_data)))) (PreH18 : ((0 : Int) <= count)) (PreH19 : (count <= ((i * 10) + 9))) (PreH20 : (CompletePrimeTable prime_data)) (PreH21 : (FactorScanState a prime_data i j x factor_data)) (PreH22 : (FactorScanState2 a prime_data i j x factor_data)) (PreH23 : (FactorAppendCapacity prime_data i j x count)) ,
  (PrimeFactorBagPrefix a (i + 1) (factor_data ++ (x :: (@List.nil Int))))

noncomputable def solver_entail_wit_10_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) ,
forall (PreH1 : (x > 1)) (PreH2 : (j >= pc)) (PreH3 : (n = ((@Zlength Int) (a)))) (PreH4 : (2 <= ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (a)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= pc)) (PreH11 : (1 <= x)) (PreH12 : (x <= 1000000000)) (PreH13 : (pc = ((@Zlength Int) (prime_data)))) (PreH14 : ((0 : Int) <= pc)) (PreH15 : (pc < 4000)) (PreH16 : (((@Zlength Int) (composite_data)) = 31624)) (PreH17 : (count = ((@Zlength Int) (factor_data)))) (PreH18 : ((0 : Int) <= count)) (PreH19 : (count <= ((i * 10) + 9))) (PreH20 : (CompletePrimeTable prime_data)) (PreH21 : (FactorScanState a prime_data i j x factor_data)) (PreH22 : (FactorScanState2 a prime_data i j x factor_data)) (PreH23 : (FactorAppendCapacity prime_data i j x count)) ,
  ((count + 1) = ((@Zlength Int) ((factor_data ++ (x :: (@List.nil Int))))))

noncomputable def solver_entail_wit_10_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) (factors : Int) ,
forall (PreH1 : (x > 1)) (PreH2 : (((Znth j prime_data (0 : Int)) * (Znth j prime_data (0 : Int))) > x)) (PreH3 : (j < pc)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (2 <= ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (a)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= pc)) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000000)) (PreH14 : (pc = ((@Zlength Int) (prime_data)))) (PreH15 : ((0 : Int) <= pc)) (PreH16 : (pc < 4000)) (PreH17 : (((@Zlength Int) (composite_data)) = 31624)) (PreH18 : (count = ((@Zlength Int) (factor_data)))) (PreH19 : ((0 : Int) <= count)) (PreH20 : (count <= ((i * 10) + 9))) (PreH21 : (CompletePrimeTable prime_data)) (PreH22 : (FactorScanState a prime_data i j x factor_data)) (PreH23 : (FactorScanState2 a prime_data i j x factor_data)) (PreH24 : (FactorAppendCapacity prime_data i j x count)) ,
  (intArray.full factors (count + 1) (factor_data ++ (x :: (@List.nil Int))))
  ** (intArray.undef_seg factors (count + 1) (n * 10))
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.full values n a)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
|--
  EX prime_data_2 : (List Int), EX composite_data_2 : (List Int), EX factor_data_2 : (List Int),
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (2 <= ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (a)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (pc = ((@Zlength Int) (prime_data_2))) ” &&
  “ ((0 : Int) <= pc) ” &&
  “ (pc < 4000) ” &&
  “ (((@Zlength Int) (composite_data_2)) = 31624) ” &&
  “ ((count + 1) = ((@Zlength Int) (factor_data_2))) ” &&
  “ ((0 : Int) <= (count + 1)) ” &&
  “ ((count + 1) <= ((i + 1) * 10)) ” &&
  “ (CompletePrimeTable prime_data_2) ” &&
  “ (PrimeFactorBagPrefix a (i + 1) factor_data_2) ”
  &&  (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data_2)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data_2)
  ** (intArray.full factors (count + 1) factor_data_2)
  ** (intArray.undef_seg factors (count + 1) (n * 10))
) ∨
(
forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) ,
forall (PreH1 : (x > 1)) (PreH2 : (((Znth j prime_data (0 : Int)) * (Znth j prime_data (0 : Int))) > x)) (PreH3 : (j < pc)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (2 <= ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (a)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= pc)) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000000)) (PreH14 : (pc = ((@Zlength Int) (prime_data)))) (PreH15 : ((0 : Int) <= pc)) (PreH16 : (pc < 4000)) (PreH17 : (((@Zlength Int) (composite_data)) = 31624)) (PreH18 : (count = ((@Zlength Int) (factor_data)))) (PreH19 : ((0 : Int) <= count)) (PreH20 : (count <= ((i * 10) + 9))) (PreH21 : (CompletePrimeTable prime_data)) (PreH22 : (FactorScanState a prime_data i j x factor_data)) (PreH23 : (FactorScanState2 a prime_data i j x factor_data)) (PreH24 : (FactorAppendCapacity prime_data i j x count)) ,
  TT && emp 
|--
  “ (PrimeFactorBagPrefix a (i + 1) (factor_data ++ (x :: (@List.nil Int)))) ” &&
  “ ((count + 1) = ((@Zlength Int) ((factor_data ++ (x :: (@List.nil Int)))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_10_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) ,
forall (PreH1 : (x > 1)) (PreH2 : (((Znth j prime_data (0 : Int)) * (Znth j prime_data (0 : Int))) > x)) (PreH3 : (j < pc)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (2 <= ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (a)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= pc)) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000000)) (PreH14 : (pc = ((@Zlength Int) (prime_data)))) (PreH15 : ((0 : Int) <= pc)) (PreH16 : (pc < 4000)) (PreH17 : (((@Zlength Int) (composite_data)) = 31624)) (PreH18 : (count = ((@Zlength Int) (factor_data)))) (PreH19 : ((0 : Int) <= count)) (PreH20 : (count <= ((i * 10) + 9))) (PreH21 : (CompletePrimeTable prime_data)) (PreH22 : (FactorScanState a prime_data i j x factor_data)) (PreH23 : (FactorScanState2 a prime_data i j x factor_data)) (PreH24 : (FactorAppendCapacity prime_data i j x count)) ,
  (PrimeFactorBagPrefix a (i + 1) (factor_data ++ (x :: (@List.nil Int))))

noncomputable def solver_entail_wit_10_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) ,
forall (PreH1 : (x > 1)) (PreH2 : (((Znth j prime_data (0 : Int)) * (Znth j prime_data (0 : Int))) > x)) (PreH3 : (j < pc)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (2 <= ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (a)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= pc)) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000000)) (PreH14 : (pc = ((@Zlength Int) (prime_data)))) (PreH15 : ((0 : Int) <= pc)) (PreH16 : (pc < 4000)) (PreH17 : (((@Zlength Int) (composite_data)) = 31624)) (PreH18 : (count = ((@Zlength Int) (factor_data)))) (PreH19 : ((0 : Int) <= count)) (PreH20 : (count <= ((i * 10) + 9))) (PreH21 : (CompletePrimeTable prime_data)) (PreH22 : (FactorScanState a prime_data i j x factor_data)) (PreH23 : (FactorScanState2 a prime_data i j x factor_data)) (PreH24 : (FactorAppendCapacity prime_data i j x count)) ,
  ((count + 1) = ((@Zlength Int) ((factor_data ++ (x :: (@List.nil Int))))))

noncomputable def solver_entail_wit_10_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) (factors : Int) ,
forall (PreH1 : (x <= 1)) (PreH2 : (j >= pc)) (PreH3 : (n = ((@Zlength Int) (a)))) (PreH4 : (2 <= ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (a)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= pc)) (PreH11 : (1 <= x)) (PreH12 : (x <= 1000000000)) (PreH13 : (pc = ((@Zlength Int) (prime_data)))) (PreH14 : ((0 : Int) <= pc)) (PreH15 : (pc < 4000)) (PreH16 : (((@Zlength Int) (composite_data)) = 31624)) (PreH17 : (count = ((@Zlength Int) (factor_data)))) (PreH18 : ((0 : Int) <= count)) (PreH19 : (count <= ((i * 10) + 9))) (PreH20 : (CompletePrimeTable prime_data)) (PreH21 : (FactorScanState a prime_data i j x factor_data)) (PreH22 : (FactorScanState2 a prime_data i j x factor_data)) (PreH23 : (FactorAppendCapacity prime_data i j x count)) ,
  (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** (intArray.full factors count factor_data)
  ** (intArray.undef_seg factors count (n * 10))
|--
  EX prime_data_2 : (List Int), EX composite_data_2 : (List Int), EX factor_data_2 : (List Int),
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (2 <= ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (a)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (pc = ((@Zlength Int) (prime_data_2))) ” &&
  “ ((0 : Int) <= pc) ” &&
  “ (pc < 4000) ” &&
  “ (((@Zlength Int) (composite_data_2)) = 31624) ” &&
  “ (count = ((@Zlength Int) (factor_data_2))) ” &&
  “ ((0 : Int) <= count) ” &&
  “ (count <= ((i + 1) * 10)) ” &&
  “ (CompletePrimeTable prime_data_2) ” &&
  “ (PrimeFactorBagPrefix a (i + 1) factor_data_2) ”
  &&  (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data_2)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data_2)
  ** (intArray.full factors count factor_data_2)
  ** (intArray.undef_seg factors count (n * 10))
) ∨
(
forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) ,
forall (PreH1 : (x <= 1)) (PreH2 : (j >= pc)) (PreH3 : (n = ((@Zlength Int) (a)))) (PreH4 : (2 <= ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (a)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= pc)) (PreH11 : (1 <= x)) (PreH12 : (x <= 1000000000)) (PreH13 : (pc = ((@Zlength Int) (prime_data)))) (PreH14 : ((0 : Int) <= pc)) (PreH15 : (pc < 4000)) (PreH16 : (((@Zlength Int) (composite_data)) = 31624)) (PreH17 : (count = ((@Zlength Int) (factor_data)))) (PreH18 : ((0 : Int) <= count)) (PreH19 : (count <= ((i * 10) + 9))) (PreH20 : (CompletePrimeTable prime_data)) (PreH21 : (FactorScanState a prime_data i j x factor_data)) (PreH22 : (FactorScanState2 a prime_data i j x factor_data)) (PreH23 : (FactorAppendCapacity prime_data i j x count)) ,
  TT && emp 
|--
  “ (PrimeFactorBagPrefix a (i + 1) factor_data) ”
  &&  emp
)

noncomputable def solver_entail_wit_10_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) ,
forall (PreH1 : (x <= 1)) (PreH2 : (j >= pc)) (PreH3 : (n = ((@Zlength Int) (a)))) (PreH4 : (2 <= ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (a)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= pc)) (PreH11 : (1 <= x)) (PreH12 : (x <= 1000000000)) (PreH13 : (pc = ((@Zlength Int) (prime_data)))) (PreH14 : ((0 : Int) <= pc)) (PreH15 : (pc < 4000)) (PreH16 : (((@Zlength Int) (composite_data)) = 31624)) (PreH17 : (count = ((@Zlength Int) (factor_data)))) (PreH18 : ((0 : Int) <= count)) (PreH19 : (count <= ((i * 10) + 9))) (PreH20 : (CompletePrimeTable prime_data)) (PreH21 : (FactorScanState a prime_data i j x factor_data)) (PreH22 : (FactorScanState2 a prime_data i j x factor_data)) (PreH23 : (FactorAppendCapacity prime_data i j x count)) ,
  (PrimeFactorBagPrefix a (i + 1) factor_data)

noncomputable def solver_entail_wit_10_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) (factors : Int) ,
forall (PreH1 : (x <= 1)) (PreH2 : (((Znth j prime_data (0 : Int)) * (Znth j prime_data (0 : Int))) > x)) (PreH3 : (j < pc)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (2 <= ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (a)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= pc)) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000000)) (PreH14 : (pc = ((@Zlength Int) (prime_data)))) (PreH15 : ((0 : Int) <= pc)) (PreH16 : (pc < 4000)) (PreH17 : (((@Zlength Int) (composite_data)) = 31624)) (PreH18 : (count = ((@Zlength Int) (factor_data)))) (PreH19 : ((0 : Int) <= count)) (PreH20 : (count <= ((i * 10) + 9))) (PreH21 : (CompletePrimeTable prime_data)) (PreH22 : (FactorScanState a prime_data i j x factor_data)) (PreH23 : (FactorScanState2 a prime_data i j x factor_data)) (PreH24 : (FactorAppendCapacity prime_data i j x count)) ,
  (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.full values n a)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** (intArray.full factors count factor_data)
  ** (intArray.undef_seg factors count (n * 10))
|--
  EX prime_data_2 : (List Int), EX composite_data_2 : (List Int), EX factor_data_2 : (List Int),
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (2 <= ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (a)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (pc = ((@Zlength Int) (prime_data_2))) ” &&
  “ ((0 : Int) <= pc) ” &&
  “ (pc < 4000) ” &&
  “ (((@Zlength Int) (composite_data_2)) = 31624) ” &&
  “ (count = ((@Zlength Int) (factor_data_2))) ” &&
  “ ((0 : Int) <= count) ” &&
  “ (count <= ((i + 1) * 10)) ” &&
  “ (CompletePrimeTable prime_data_2) ” &&
  “ (PrimeFactorBagPrefix a (i + 1) factor_data_2) ”
  &&  (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data_2)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data_2)
  ** (intArray.full factors count factor_data_2)
  ** (intArray.undef_seg factors count (n * 10))
) ∨
(
forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) ,
forall (PreH1 : (x <= 1)) (PreH2 : (((Znth j prime_data (0 : Int)) * (Znth j prime_data (0 : Int))) > x)) (PreH3 : (j < pc)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (2 <= ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (a)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= pc)) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000000)) (PreH14 : (pc = ((@Zlength Int) (prime_data)))) (PreH15 : ((0 : Int) <= pc)) (PreH16 : (pc < 4000)) (PreH17 : (((@Zlength Int) (composite_data)) = 31624)) (PreH18 : (count = ((@Zlength Int) (factor_data)))) (PreH19 : ((0 : Int) <= count)) (PreH20 : (count <= ((i * 10) + 9))) (PreH21 : (CompletePrimeTable prime_data)) (PreH22 : (FactorScanState a prime_data i j x factor_data)) (PreH23 : (FactorScanState2 a prime_data i j x factor_data)) (PreH24 : (FactorAppendCapacity prime_data i j x count)) ,
  TT && emp 
|--
  “ (PrimeFactorBagPrefix a (i + 1) factor_data) ”
  &&  emp
)

noncomputable def solver_entail_wit_10_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) ,
forall (PreH1 : (x <= 1)) (PreH2 : (((Znth j prime_data (0 : Int)) * (Znth j prime_data (0 : Int))) > x)) (PreH3 : (j < pc)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (2 <= ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (a)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= pc)) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000000)) (PreH14 : (pc = ((@Zlength Int) (prime_data)))) (PreH15 : ((0 : Int) <= pc)) (PreH16 : (pc < 4000)) (PreH17 : (((@Zlength Int) (composite_data)) = 31624)) (PreH18 : (count = ((@Zlength Int) (factor_data)))) (PreH19 : ((0 : Int) <= count)) (PreH20 : (count <= ((i * 10) + 9))) (PreH21 : (CompletePrimeTable prime_data)) (PreH22 : (FactorScanState a prime_data i j x factor_data)) (PreH23 : (FactorScanState2 a prime_data i j x factor_data)) (PreH24 : (FactorAppendCapacity prime_data i j x count)) ,
  (PrimeFactorBagPrefix a (i + 1) factor_data)

noncomputable def solver_entail_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (pc : Int) (count : Int) (factors : Int) (sorted : (List Int)) ,
forall (PreH1 : (Permutation factor_data sorted)) (PreH2 : (increasing sorted)) (PreH3 : (((@Zlength Int) (sorted)) = count)) (PreH4 : (i >= n)) (PreH5 : (n = ((@Zlength Int) (a)))) (PreH6 : (2 <= ((@Zlength Int) (a)))) (PreH7 : (((@Zlength Int) (a)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (pc = ((@Zlength Int) (prime_data)))) (PreH12 : ((0 : Int) <= pc)) (PreH13 : (pc < 4000)) (PreH14 : (((@Zlength Int) (composite_data)) = 31624)) (PreH15 : (count = ((@Zlength Int) (factor_data)))) (PreH16 : ((0 : Int) <= count)) (PreH17 : (count <= (i * 10))) (PreH18 : (CompletePrimeTable prime_data)) (PreH19 : (PrimeFactorBagPrefix a i factor_data)) ,
  (intArray.full factors count sorted)
  ** (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** (intArray.undef_seg factors count (n * 10))
|--
  EX prime_data_2 : (List Int), EX composite_data_2 : (List Int), EX sorted_2 : (List Int),
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (2 <= ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (a)) <= 100000) ” &&
  “ ((0 : Int) <= count) ” &&
  “ (count <= (n * 10)) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (count + 1)) ” &&
  “ (pc = ((@Zlength Int) (prime_data_2))) ” &&
  “ ((0 : Int) <= pc) ” &&
  “ (pc < 4000) ” &&
  “ (((@Zlength Int) (composite_data_2)) = 31624) ” &&
  “ (((@Zlength Int) (sorted_2)) = count) ” &&
  “ (increasing sorted_2) ” &&
  “ (PrimeFactorBagPrefix a n sorted_2) ” &&
  “ (DuplicateScanLoopState sorted_2 count 1 (0 : Int)) ”
  &&  (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data_2)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data_2)
  ** (intArray.full factors count sorted_2)
  ** (intArray.undef_seg factors count (n * 10))
) ∨
(
forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (pc : Int) (count : Int) (sorted : (List Int)) ,
forall (PreH1 : (Permutation factor_data sorted)) (PreH2 : (increasing sorted)) (PreH3 : (((@Zlength Int) (sorted)) = count)) (PreH4 : (i >= n)) (PreH5 : (n = ((@Zlength Int) (a)))) (PreH6 : (2 <= ((@Zlength Int) (a)))) (PreH7 : (((@Zlength Int) (a)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (pc = ((@Zlength Int) (prime_data)))) (PreH12 : ((0 : Int) <= pc)) (PreH13 : (pc < 4000)) (PreH14 : (((@Zlength Int) (composite_data)) = 31624)) (PreH15 : (count = ((@Zlength Int) (factor_data)))) (PreH16 : ((0 : Int) <= count)) (PreH17 : (count <= (i * 10))) (PreH18 : (CompletePrimeTable prime_data)) (PreH19 : (PrimeFactorBagPrefix a i factor_data)) ,
  TT && emp 
|--
  “ (DuplicateScanLoopState sorted count 1 (0 : Int)) ” &&
  “ (PrimeFactorBagPrefix a n sorted) ”
  &&  emp
)

noncomputable def solver_entail_wit_11_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (pc : Int) (count : Int) (sorted : (List Int)) ,
forall (PreH1 : (Permutation factor_data sorted)) (PreH2 : (increasing sorted)) (PreH3 : (((@Zlength Int) (sorted)) = count)) (PreH4 : (i >= n)) (PreH5 : (n = ((@Zlength Int) (a)))) (PreH6 : (2 <= ((@Zlength Int) (a)))) (PreH7 : (((@Zlength Int) (a)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (pc = ((@Zlength Int) (prime_data)))) (PreH12 : ((0 : Int) <= pc)) (PreH13 : (pc < 4000)) (PreH14 : (((@Zlength Int) (composite_data)) = 31624)) (PreH15 : (count = ((@Zlength Int) (factor_data)))) (PreH16 : ((0 : Int) <= count)) (PreH17 : (count <= (i * 10))) (PreH18 : (CompletePrimeTable prime_data)) (PreH19 : (PrimeFactorBagPrefix a i factor_data)) ,
  (DuplicateScanLoopState sorted count 1 (0 : Int))

noncomputable def solver_entail_wit_11_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (pc : Int) (count : Int) (sorted : (List Int)) ,
forall (PreH1 : (Permutation factor_data sorted)) (PreH2 : (increasing sorted)) (PreH3 : (((@Zlength Int) (sorted)) = count)) (PreH4 : (i >= n)) (PreH5 : (n = ((@Zlength Int) (a)))) (PreH6 : (2 <= ((@Zlength Int) (a)))) (PreH7 : (((@Zlength Int) (a)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (pc = ((@Zlength Int) (prime_data)))) (PreH12 : ((0 : Int) <= pc)) (PreH13 : (pc < 4000)) (PreH14 : (((@Zlength Int) (composite_data)) = 31624)) (PreH15 : (count = ((@Zlength Int) (factor_data)))) (PreH16 : ((0 : Int) <= count)) (PreH17 : (count <= (i * 10))) (PreH18 : (CompletePrimeTable prime_data)) (PreH19 : (PrimeFactorBagPrefix a i factor_data)) ,
  (PrimeFactorBagPrefix a n sorted)

noncomputable def solver_entail_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (sorted : (List Int)) (count : Int) (i : Int) (pc : Int) (ok : Int) (factors : Int) ,
forall (PreH1 : (i >= count)) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : ((0 : Int) <= count)) (PreH6 : (count <= (n * 10))) (PreH7 : (1 <= i)) (PreH8 : (i <= (count + 1))) (PreH9 : (pc = ((@Zlength Int) (prime_data)))) (PreH10 : ((0 : Int) <= pc)) (PreH11 : (pc < 4000)) (PreH12 : (((@Zlength Int) (composite_data)) = 31624)) (PreH13 : (((@Zlength Int) (sorted)) = count)) (PreH14 : (increasing sorted)) (PreH15 : (PrimeFactorBagPrefix a n sorted)) (PreH16 : (DuplicateScanLoopState sorted count i ok)) ,
  (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** (intArray.full factors count sorted)
  ** (intArray.undef_seg factors count (n * 10))
|--
  EX prime_data_2 : (List Int), EX composite_data_2 : (List Int), EX sorted_2 : (List Int),
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (2 <= ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (a)) <= 100000) ” &&
  “ ((0 : Int) <= count) ” &&
  “ (count <= (n * 10)) ” &&
  “ (pc = ((@Zlength Int) (prime_data_2))) ” &&
  “ ((0 : Int) <= pc) ” &&
  “ (pc < 4000) ” &&
  “ (((@Zlength Int) (composite_data_2)) = 31624) ” &&
  “ (((@Zlength Int) (sorted_2)) = count) ” &&
  “ (increasing sorted_2) ” &&
  “ (PrimeFactorBagPrefix a n sorted_2) ” &&
  “ (DuplicatePrefixState sorted_2 count ok) ” &&
  “ (Spec a ok) ”
  &&  (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data_2)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data_2)
  ** (intArray.full factors count sorted_2)
  ** (intArray.undef_seg factors count (n * 10))
) ∨
(
forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (sorted : (List Int)) (count : Int) (i : Int) (pc : Int) (ok : Int) ,
forall (PreH1 : (i >= count)) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : ((0 : Int) <= count)) (PreH6 : (count <= (n * 10))) (PreH7 : (1 <= i)) (PreH8 : (i <= (count + 1))) (PreH9 : (pc = ((@Zlength Int) (prime_data)))) (PreH10 : ((0 : Int) <= pc)) (PreH11 : (pc < 4000)) (PreH12 : (((@Zlength Int) (composite_data)) = 31624)) (PreH13 : (((@Zlength Int) (sorted)) = count)) (PreH14 : (increasing sorted)) (PreH15 : (PrimeFactorBagPrefix a n sorted)) (PreH16 : (DuplicateScanLoopState sorted count i ok)) ,
  TT && emp 
|--
  “ (Spec a ok) ” &&
  “ (DuplicatePrefixState sorted count ok) ”
  &&  emp
)

noncomputable def solver_entail_wit_12_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (sorted : (List Int)) (count : Int) (i : Int) (pc : Int) (ok : Int) ,
forall (PreH1 : (i >= count)) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : ((0 : Int) <= count)) (PreH6 : (count <= (n * 10))) (PreH7 : (1 <= i)) (PreH8 : (i <= (count + 1))) (PreH9 : (pc = ((@Zlength Int) (prime_data)))) (PreH10 : ((0 : Int) <= pc)) (PreH11 : (pc < 4000)) (PreH12 : (((@Zlength Int) (composite_data)) = 31624)) (PreH13 : (((@Zlength Int) (sorted)) = count)) (PreH14 : (increasing sorted)) (PreH15 : (PrimeFactorBagPrefix a n sorted)) (PreH16 : (DuplicateScanLoopState sorted count i ok)) ,
  (Spec a ok)

noncomputable def solver_entail_wit_12_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (sorted : (List Int)) (count : Int) (i : Int) (pc : Int) (ok : Int) ,
forall (PreH1 : (i >= count)) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : ((0 : Int) <= count)) (PreH6 : (count <= (n * 10))) (PreH7 : (1 <= i)) (PreH8 : (i <= (count + 1))) (PreH9 : (pc = ((@Zlength Int) (prime_data)))) (PreH10 : ((0 : Int) <= pc)) (PreH11 : (pc < 4000)) (PreH12 : (((@Zlength Int) (composite_data)) = 31624)) (PreH13 : (((@Zlength Int) (sorted)) = count)) (PreH14 : (increasing sorted)) (PreH15 : (PrimeFactorBagPrefix a n sorted)) (PreH16 : (DuplicateScanLoopState sorted count i ok)) ,
  (DuplicatePrefixState sorted count ok)

noncomputable def solver_entail_wit_13_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (sorted : (List Int)) (count : Int) (i : Int) (pc : Int) (ok : Int) (factors : Int) ,
forall (PreH1 : ((Znth i sorted (0 : Int)) = (Znth (i - 1) sorted (0 : Int)))) (PreH2 : (i < count)) (PreH3 : (n = ((@Zlength Int) (a)))) (PreH4 : (2 <= ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (a)) <= 100000)) (PreH6 : ((0 : Int) <= count)) (PreH7 : (count <= (n * 10))) (PreH8 : (1 <= i)) (PreH9 : (i <= (count + 1))) (PreH10 : (pc = ((@Zlength Int) (prime_data)))) (PreH11 : ((0 : Int) <= pc)) (PreH12 : (pc < 4000)) (PreH13 : (((@Zlength Int) (composite_data)) = 31624)) (PreH14 : (((@Zlength Int) (sorted)) = count)) (PreH15 : (increasing sorted)) (PreH16 : (PrimeFactorBagPrefix a n sorted)) (PreH17 : (DuplicateScanLoopState sorted count i ok)) ,
  (intArray.full factors count sorted)
  ** (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** (intArray.undef_seg factors count (n * 10))
|--
  EX prime_data_2 : (List Int), EX composite_data_2 : (List Int), EX sorted_2 : (List Int),
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (2 <= ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (a)) <= 100000) ” &&
  “ ((0 : Int) <= count) ” &&
  “ (count <= (n * 10)) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= (count + 1)) ” &&
  “ (pc = ((@Zlength Int) (prime_data_2))) ” &&
  “ ((0 : Int) <= pc) ” &&
  “ (pc < 4000) ” &&
  “ (((@Zlength Int) (composite_data_2)) = 31624) ” &&
  “ (((@Zlength Int) (sorted_2)) = count) ” &&
  “ (increasing sorted_2) ” &&
  “ (PrimeFactorBagPrefix a n sorted_2) ” &&
  “ (DuplicateScanLoopState sorted_2 count (i + 1) 1) ”
  &&  (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data_2)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data_2)
  ** (intArray.full factors count sorted_2)
  ** (intArray.undef_seg factors count (n * 10))
) ∨
(
forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (sorted : (List Int)) (count : Int) (i : Int) (pc : Int) (ok : Int) ,
forall (PreH1 : ((Znth i sorted (0 : Int)) = (Znth (i - 1) sorted (0 : Int)))) (PreH2 : (i < count)) (PreH3 : (n = ((@Zlength Int) (a)))) (PreH4 : (2 <= ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (a)) <= 100000)) (PreH6 : ((0 : Int) <= count)) (PreH7 : (count <= (n * 10))) (PreH8 : (1 <= i)) (PreH9 : (i <= (count + 1))) (PreH10 : (pc = ((@Zlength Int) (prime_data)))) (PreH11 : ((0 : Int) <= pc)) (PreH12 : (pc < 4000)) (PreH13 : (((@Zlength Int) (composite_data)) = 31624)) (PreH14 : (((@Zlength Int) (sorted)) = count)) (PreH15 : (increasing sorted)) (PreH16 : (PrimeFactorBagPrefix a n sorted)) (PreH17 : (DuplicateScanLoopState sorted count i ok)) ,
  TT && emp 
|--
  “ (DuplicateScanLoopState sorted count (i + 1) 1) ”
  &&  emp
)

noncomputable def solver_entail_wit_13_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (sorted : (List Int)) (count : Int) (i : Int) (pc : Int) (ok : Int) ,
forall (PreH1 : ((Znth i sorted (0 : Int)) = (Znth (i - 1) sorted (0 : Int)))) (PreH2 : (i < count)) (PreH3 : (n = ((@Zlength Int) (a)))) (PreH4 : (2 <= ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (a)) <= 100000)) (PreH6 : ((0 : Int) <= count)) (PreH7 : (count <= (n * 10))) (PreH8 : (1 <= i)) (PreH9 : (i <= (count + 1))) (PreH10 : (pc = ((@Zlength Int) (prime_data)))) (PreH11 : ((0 : Int) <= pc)) (PreH12 : (pc < 4000)) (PreH13 : (((@Zlength Int) (composite_data)) = 31624)) (PreH14 : (((@Zlength Int) (sorted)) = count)) (PreH15 : (increasing sorted)) (PreH16 : (PrimeFactorBagPrefix a n sorted)) (PreH17 : (DuplicateScanLoopState sorted count i ok)) ,
  (DuplicateScanLoopState sorted count (i + 1) 1)

noncomputable def solver_entail_wit_13_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (sorted : (List Int)) (count : Int) (i : Int) (pc : Int) (ok : Int) (factors : Int) ,
forall (PreH1 : ((Znth i sorted (0 : Int)) ≠ (Znth (i - 1) sorted (0 : Int)))) (PreH2 : (i < count)) (PreH3 : (n = ((@Zlength Int) (a)))) (PreH4 : (2 <= ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (a)) <= 100000)) (PreH6 : ((0 : Int) <= count)) (PreH7 : (count <= (n * 10))) (PreH8 : (1 <= i)) (PreH9 : (i <= (count + 1))) (PreH10 : (pc = ((@Zlength Int) (prime_data)))) (PreH11 : ((0 : Int) <= pc)) (PreH12 : (pc < 4000)) (PreH13 : (((@Zlength Int) (composite_data)) = 31624)) (PreH14 : (((@Zlength Int) (sorted)) = count)) (PreH15 : (increasing sorted)) (PreH16 : (PrimeFactorBagPrefix a n sorted)) (PreH17 : (DuplicateScanLoopState sorted count i ok)) ,
  (intArray.full factors count sorted)
  ** (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** (intArray.undef_seg factors count (n * 10))
|--
  EX prime_data_2 : (List Int), EX composite_data_2 : (List Int), EX sorted_2 : (List Int),
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (2 <= ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (a)) <= 100000) ” &&
  “ ((0 : Int) <= count) ” &&
  “ (count <= (n * 10)) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= (count + 1)) ” &&
  “ (pc = ((@Zlength Int) (prime_data_2))) ” &&
  “ ((0 : Int) <= pc) ” &&
  “ (pc < 4000) ” &&
  “ (((@Zlength Int) (composite_data_2)) = 31624) ” &&
  “ (((@Zlength Int) (sorted_2)) = count) ” &&
  “ (increasing sorted_2) ” &&
  “ (PrimeFactorBagPrefix a n sorted_2) ” &&
  “ (DuplicateScanLoopState sorted_2 count (i + 1) ok) ”
  &&  (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data_2)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data_2)
  ** (intArray.full factors count sorted_2)
  ** (intArray.undef_seg factors count (n * 10))
) ∨
(
forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (sorted : (List Int)) (count : Int) (i : Int) (pc : Int) (ok : Int) ,
forall (PreH1 : ((Znth i sorted (0 : Int)) ≠ (Znth (i - 1) sorted (0 : Int)))) (PreH2 : (i < count)) (PreH3 : (n = ((@Zlength Int) (a)))) (PreH4 : (2 <= ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (a)) <= 100000)) (PreH6 : ((0 : Int) <= count)) (PreH7 : (count <= (n * 10))) (PreH8 : (1 <= i)) (PreH9 : (i <= (count + 1))) (PreH10 : (pc = ((@Zlength Int) (prime_data)))) (PreH11 : ((0 : Int) <= pc)) (PreH12 : (pc < 4000)) (PreH13 : (((@Zlength Int) (composite_data)) = 31624)) (PreH14 : (((@Zlength Int) (sorted)) = count)) (PreH15 : (increasing sorted)) (PreH16 : (PrimeFactorBagPrefix a n sorted)) (PreH17 : (DuplicateScanLoopState sorted count i ok)) ,
  TT && emp 
|--
  “ (DuplicateScanLoopState sorted count (i + 1) ok) ”
  &&  emp
)

noncomputable def solver_entail_wit_13_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (sorted : (List Int)) (count : Int) (i : Int) (pc : Int) (ok : Int) ,
forall (PreH1 : ((Znth i sorted (0 : Int)) ≠ (Znth (i - 1) sorted (0 : Int)))) (PreH2 : (i < count)) (PreH3 : (n = ((@Zlength Int) (a)))) (PreH4 : (2 <= ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (a)) <= 100000)) (PreH6 : ((0 : Int) <= count)) (PreH7 : (count <= (n * 10))) (PreH8 : (1 <= i)) (PreH9 : (i <= (count + 1))) (PreH10 : (pc = ((@Zlength Int) (prime_data)))) (PreH11 : ((0 : Int) <= pc)) (PreH12 : (pc < 4000)) (PreH13 : (((@Zlength Int) (composite_data)) = 31624)) (PreH14 : (((@Zlength Int) (sorted)) = count)) (PreH15 : (increasing sorted)) (PreH16 : (PrimeFactorBagPrefix a n sorted)) (PreH17 : (DuplicateScanLoopState sorted count i ok)) ,
  (DuplicateScanLoopState sorted count (i + 1) ok)

noncomputable def solver_entail_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (sorted : (List Int)) (count : Int) (pc : Int) (ok : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (a)))) (PreH2 : (2 <= ((@Zlength Int) (a)))) (PreH3 : (((@Zlength Int) (a)) <= 100000)) (PreH4 : ((0 : Int) <= count)) (PreH5 : (count <= (n * 10))) (PreH6 : (pc = ((@Zlength Int) (prime_data)))) (PreH7 : ((0 : Int) <= pc)) (PreH8 : (pc < 4000)) (PreH9 : (((@Zlength Int) (composite_data)) = 31624)) (PreH10 : (((@Zlength Int) (sorted)) = count)) (PreH11 : (increasing sorted)) (PreH12 : (PrimeFactorBagPrefix a n sorted)) (PreH13 : (DuplicatePrefixState sorted count ok)) (PreH14 : (Spec a ok)) ,
  (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
|--
  “ (Spec a ok) ”
  &&  (intArray.full values n a)
  ** (intArray.undef_full ( &( "primes" ) ) 4000)
  ** (ucharArray.undef_full ( &( "composite" ) ) 31624)
) ∨
(
forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (sorted : (List Int)) (count : Int) (pc : Int) (ok : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (a)))) (PreH2 : (2 <= ((@Zlength Int) (a)))) (PreH3 : (((@Zlength Int) (a)) <= 100000)) (PreH4 : ((0 : Int) <= count)) (PreH5 : (count <= (n * 10))) (PreH6 : (pc = ((@Zlength Int) (prime_data)))) (PreH7 : ((0 : Int) <= pc)) (PreH8 : (pc < 4000)) (PreH9 : (((@Zlength Int) (composite_data)) = 31624)) (PreH10 : (((@Zlength Int) (sorted)) = count)) (PreH11 : (increasing sorted)) (PreH12 : (PrimeFactorBagPrefix a n sorted)) (PreH13 : (DuplicatePrefixState sorted count ok)) (PreH14 : (Spec a ok)) ,
  (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
|--
  (intArray.undef_full ( &( "primes" ) ) 4000)
)

noncomputable def solver_entail_wit_14_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (sorted : (List Int)) (count : Int) (pc : Int) (ok : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (a)))) (PreH2 : (2 <= ((@Zlength Int) (a)))) (PreH3 : (((@Zlength Int) (a)) <= 100000)) (PreH4 : ((0 : Int) <= count)) (PreH5 : (count <= (n * 10))) (PreH6 : (pc = ((@Zlength Int) (prime_data)))) (PreH7 : ((0 : Int) <= pc)) (PreH8 : (pc < 4000)) (PreH9 : (((@Zlength Int) (composite_data)) = 31624)) (PreH10 : (((@Zlength Int) (sorted)) = count)) (PreH11 : (increasing sorted)) (PreH12 : (PrimeFactorBagPrefix a n sorted)) (PreH13 : (DuplicatePrefixState sorted count ok)) (PreH14 : (Spec a ok)) ,
  (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
|--
  (intArray.undef_full ( &( "primes" ) ) 4000)

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (ok : Int) ,
forall (PreH1 : (Spec a ok)) ,
  (intArray.full values n a)
|--
  “ (Spec a ok) ”
  &&  (intArray.full values n a)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (i : Int) (pc : Int) ,
forall (PreH1 : (i <= 31623)) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH6 : (2 <= i)) (PreH7 : (i <= 31624)) (PreH8 : (pc = ((@Zlength Int) (prime_data)))) (PreH9 : ((0 : Int) <= pc)) (PreH10 : (pc < 4000)) (PreH11 : (((@Zlength Int) (composite_data)) = 31624)) (PreH12 : (PrimePrefixTable2 i prime_data composite_data)) ,
  (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
|--
  “ (i <= 31623) ” &&
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (2 <= ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (a)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000))) ” &&
  “ (2 <= i) ” &&
  “ (i <= 31624) ” &&
  “ (pc = ((@Zlength Int) (prime_data))) ” &&
  “ ((0 : Int) <= pc) ” &&
  “ (pc < 4000) ” &&
  “ (((@Zlength Int) (composite_data)) = 31624) ” &&
  “ (PrimePrefixTable2 i prime_data composite_data) ”
  &&  (((( &( "composite" ) ) + (i * sizeof(UCHAR)))) # UChar |-> ((Znth i composite_data (0 : Int))))
  ** (ucharArray.missing_i ( &( "composite" ) ) i (0 : Int) 31624 composite_data)
  ** (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (i : Int) (pc : Int) ,
forall (PreH1 : ((Znth i composite_data (0 : Int)) = (0 : Int))) (PreH2 : (i <= 31623)) (PreH3 : (n = ((@Zlength Int) (a)))) (PreH4 : (2 <= ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (a)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH7 : (2 <= i)) (PreH8 : (i <= 31624)) (PreH9 : (pc = ((@Zlength Int) (prime_data)))) (PreH10 : ((0 : Int) <= pc)) (PreH11 : (pc < 4000)) (PreH12 : (((@Zlength Int) (composite_data)) = 31624)) (PreH13 : (PrimePrefixTable2 i prime_data composite_data)) ,
  (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
|--
  “ ((Znth i composite_data (0 : Int)) = (0 : Int)) ” &&
  “ (i <= 31623) ” &&
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (2 <= ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (a)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000))) ” &&
  “ (2 <= i) ” &&
  “ (i <= 31624) ” &&
  “ (pc = ((@Zlength Int) (prime_data))) ” &&
  “ ((0 : Int) <= pc) ” &&
  “ (pc < 4000) ” &&
  “ (((@Zlength Int) (composite_data)) = 31624) ” &&
  “ (PrimePrefixTable2 i prime_data composite_data) ”
  &&  (((( &( "primes" ) ) + (pc * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "primes" ) ) (pc + 1) 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (i : Int) (pc : Int) (j : Int) ,
forall (PreH1 : (j <= 31623)) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH6 : (2 <= i)) (PreH7 : (i <= 177)) (PreH8 : (pc = ((@Zlength Int) (prime_data)))) (PreH9 : (1 <= pc)) (PreH10 : (pc < 4000)) (PreH11 : ((i * i) <= j)) (PreH12 : (j <= (31623 + i))) (PreH13 : (((@Zlength Int) (composite_data)) = 31624)) (PreH14 : (PrimeMarkTable2 i j prime_data composite_data)) ,
  (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
|--
  “ (j <= 31623) ” &&
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (2 <= ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (a)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000))) ” &&
  “ (2 <= i) ” &&
  “ (i <= 177) ” &&
  “ (pc = ((@Zlength Int) (prime_data))) ” &&
  “ (1 <= pc) ” &&
  “ (pc < 4000) ” &&
  “ ((i * i) <= j) ” &&
  “ (j <= (31623 + i)) ” &&
  “ (((@Zlength Int) (composite_data)) = 31624) ” &&
  “ (PrimeMarkTable2 i j prime_data composite_data) ”
  &&  (((( &( "composite" ) ) + (j * sizeof(UCHAR)))) # UChar |->_)
  ** (ucharArray.missing_i ( &( "composite" ) ) j (0 : Int) 31624 composite_data)
  ** (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (i : Int) (pc : Int) ,
forall (PreH1 : (i > 31623)) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH6 : (2 <= i)) (PreH7 : (i <= 31624)) (PreH8 : (pc = ((@Zlength Int) (prime_data)))) (PreH9 : ((0 : Int) <= pc)) (PreH10 : (pc < 4000)) (PreH11 : (((@Zlength Int) (composite_data)) = 31624)) (PreH12 : (PrimePrefixTable2 i prime_data composite_data)) ,
  (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
|--
  “ ((0 : Int) <= (n * 10)) ” &&
  “ (((n * 10) * sizeof(INT)) <= UINT_MAX) ” &&
  “ (((n * 10) * sizeof(INT)) = ((n * 10) * sizeof(INT))) ” &&
  “ (i > 31623) ” &&
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (2 <= ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (a)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000))) ” &&
  “ (2 <= i) ” &&
  “ (i <= 31624) ” &&
  “ (pc = ((@Zlength Int) (prime_data))) ” &&
  “ ((0 : Int) <= pc) ” &&
  “ (pc < 4000) ” &&
  “ (((@Zlength Int) (composite_data)) = 31624) ” &&
  “ (PrimePrefixTable2 i prime_data composite_data) ”
  &&  (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (pc : Int) (count : Int) (factors : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (pc = ((@Zlength Int) (prime_data)))) (PreH9 : ((0 : Int) <= pc)) (PreH10 : (pc < 4000)) (PreH11 : (((@Zlength Int) (composite_data)) = 31624)) (PreH12 : (count = ((@Zlength Int) (factor_data)))) (PreH13 : ((0 : Int) <= count)) (PreH14 : (count <= (i * 10))) (PreH15 : (CompletePrimeTable prime_data)) (PreH16 : (PrimeFactorBagPrefix a i factor_data)) ,
  (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** (intArray.full factors count factor_data)
  ** (intArray.undef_seg factors count (n * 10))
|--
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (2 <= ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (a)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (pc = ((@Zlength Int) (prime_data))) ” &&
  “ ((0 : Int) <= pc) ” &&
  “ (pc < 4000) ” &&
  “ (((@Zlength Int) (composite_data)) = 31624) ” &&
  “ (count = ((@Zlength Int) (factor_data))) ” &&
  “ ((0 : Int) <= count) ” &&
  “ (count <= (i * 10)) ” &&
  “ (CompletePrimeTable prime_data) ” &&
  “ (PrimeFactorBagPrefix a i factor_data) ”
  &&  (((values + (i * sizeof(INT)))) # Int |-> ((Znth i a (0 : Int))))
  ** (intArray.missing_i values i (0 : Int) n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** (intArray.full factors count factor_data)
  ** (intArray.undef_seg factors count (n * 10))

noncomputable def solver_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) (factors : Int) ,
forall (PreH1 : (j < pc)) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= pc)) (PreH10 : (1 <= x)) (PreH11 : (x <= 1000000000)) (PreH12 : (pc = ((@Zlength Int) (prime_data)))) (PreH13 : ((0 : Int) <= pc)) (PreH14 : (pc < 4000)) (PreH15 : (((@Zlength Int) (composite_data)) = 31624)) (PreH16 : (count = ((@Zlength Int) (factor_data)))) (PreH17 : ((0 : Int) <= count)) (PreH18 : (count <= ((i * 10) + 9))) (PreH19 : (CompletePrimeTable prime_data)) (PreH20 : (FactorScanState a prime_data i j x factor_data)) (PreH21 : (FactorScanState2 a prime_data i j x factor_data)) (PreH22 : (FactorAppendCapacity prime_data i j x count)) ,
  (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** (intArray.full factors count factor_data)
  ** (intArray.undef_seg factors count (n * 10))
|--
  “ (j < pc) ” &&
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (2 <= ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (a)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= pc) ” &&
  “ (1 <= x) ” &&
  “ (x <= 1000000000) ” &&
  “ (pc = ((@Zlength Int) (prime_data))) ” &&
  “ ((0 : Int) <= pc) ” &&
  “ (pc < 4000) ” &&
  “ (((@Zlength Int) (composite_data)) = 31624) ” &&
  “ (count = ((@Zlength Int) (factor_data))) ” &&
  “ ((0 : Int) <= count) ” &&
  “ (count <= ((i * 10) + 9)) ” &&
  “ (CompletePrimeTable prime_data) ” &&
  “ (FactorScanState a prime_data i j x factor_data) ” &&
  “ (FactorScanState2 a prime_data i j x factor_data) ” &&
  “ (FactorAppendCapacity prime_data i j x count) ”
  &&  (((( &( "primes" ) ) + (j * sizeof(INT)))) # Int |-> ((Znth j prime_data (0 : Int))))
  ** (intArray.missing_i ( &( "primes" ) ) j (0 : Int) pc prime_data)
  ** (intArray.full values n a)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** (intArray.full factors count factor_data)
  ** (intArray.undef_seg factors count (n * 10))

noncomputable def solver_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) (factors : Int) ,
forall (PreH1 : (j < pc)) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= pc)) (PreH10 : (1 <= x)) (PreH11 : (x <= 1000000000)) (PreH12 : (pc = ((@Zlength Int) (prime_data)))) (PreH13 : ((0 : Int) <= pc)) (PreH14 : (pc < 4000)) (PreH15 : (((@Zlength Int) (composite_data)) = 31624)) (PreH16 : (count = ((@Zlength Int) (factor_data)))) (PreH17 : ((0 : Int) <= count)) (PreH18 : (count <= ((i * 10) + 9))) (PreH19 : (CompletePrimeTable prime_data)) (PreH20 : (FactorScanState a prime_data i j x factor_data)) (PreH21 : (FactorScanState2 a prime_data i j x factor_data)) (PreH22 : (FactorAppendCapacity prime_data i j x count)) ,
  (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.full values n a)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** (intArray.full factors count factor_data)
  ** (intArray.undef_seg factors count (n * 10))
|--
  “ (j < pc) ” &&
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (2 <= ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (a)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= pc) ” &&
  “ (1 <= x) ” &&
  “ (x <= 1000000000) ” &&
  “ (pc = ((@Zlength Int) (prime_data))) ” &&
  “ ((0 : Int) <= pc) ” &&
  “ (pc < 4000) ” &&
  “ (((@Zlength Int) (composite_data)) = 31624) ” &&
  “ (count = ((@Zlength Int) (factor_data))) ” &&
  “ ((0 : Int) <= count) ” &&
  “ (count <= ((i * 10) + 9)) ” &&
  “ (CompletePrimeTable prime_data) ” &&
  “ (FactorScanState a prime_data i j x factor_data) ” &&
  “ (FactorScanState2 a prime_data i j x factor_data) ” &&
  “ (FactorAppendCapacity prime_data i j x count) ”
  &&  (((( &( "primes" ) ) + (j * sizeof(INT)))) # Int |-> ((Znth j prime_data (0 : Int))))
  ** (intArray.missing_i ( &( "primes" ) ) j (0 : Int) pc prime_data)
  ** (intArray.full values n a)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** (intArray.full factors count factor_data)
  ** (intArray.undef_seg factors count (n * 10))

noncomputable def solver_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) (factors : Int) ,
forall (PreH1 : (((Znth j prime_data (0 : Int)) * (Znth j prime_data (0 : Int))) <= x)) (PreH2 : (j < pc)) (PreH3 : (n = ((@Zlength Int) (a)))) (PreH4 : (2 <= ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (a)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= pc)) (PreH11 : (1 <= x)) (PreH12 : (x <= 1000000000)) (PreH13 : (pc = ((@Zlength Int) (prime_data)))) (PreH14 : ((0 : Int) <= pc)) (PreH15 : (pc < 4000)) (PreH16 : (((@Zlength Int) (composite_data)) = 31624)) (PreH17 : (count = ((@Zlength Int) (factor_data)))) (PreH18 : ((0 : Int) <= count)) (PreH19 : (count <= ((i * 10) + 9))) (PreH20 : (CompletePrimeTable prime_data)) (PreH21 : (FactorScanState a prime_data i j x factor_data)) (PreH22 : (FactorScanState2 a prime_data i j x factor_data)) (PreH23 : (FactorAppendCapacity prime_data i j x count)) ,
  (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.full values n a)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** (intArray.full factors count factor_data)
  ** (intArray.undef_seg factors count (n * 10))
|--
  “ (((Znth j prime_data (0 : Int)) * (Znth j prime_data (0 : Int))) <= x) ” &&
  “ (j < pc) ” &&
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (2 <= ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (a)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= pc) ” &&
  “ (1 <= x) ” &&
  “ (x <= 1000000000) ” &&
  “ (pc = ((@Zlength Int) (prime_data))) ” &&
  “ ((0 : Int) <= pc) ” &&
  “ (pc < 4000) ” &&
  “ (((@Zlength Int) (composite_data)) = 31624) ” &&
  “ (count = ((@Zlength Int) (factor_data))) ” &&
  “ ((0 : Int) <= count) ” &&
  “ (count <= ((i * 10) + 9)) ” &&
  “ (CompletePrimeTable prime_data) ” &&
  “ (FactorScanState a prime_data i j x factor_data) ” &&
  “ (FactorScanState2 a prime_data i j x factor_data) ” &&
  “ (FactorAppendCapacity prime_data i j x count) ”
  &&  (((( &( "primes" ) ) + (j * sizeof(INT)))) # Int |-> ((Znth j prime_data (0 : Int))))
  ** (intArray.missing_i ( &( "primes" ) ) j (0 : Int) pc prime_data)
  ** (intArray.full values n a)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** (intArray.full factors count factor_data)
  ** (intArray.undef_seg factors count (n * 10))

noncomputable def solver_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) (factors : Int) ,
forall (PreH1 : ((Z.rem x (Znth j prime_data (0 : Int))) = (0 : Int))) (PreH2 : (((Znth j prime_data (0 : Int)) * (Znth j prime_data (0 : Int))) <= x)) (PreH3 : (j < pc)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (2 <= ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (a)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= pc)) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000000)) (PreH14 : (pc = ((@Zlength Int) (prime_data)))) (PreH15 : ((0 : Int) <= pc)) (PreH16 : (pc < 4000)) (PreH17 : (((@Zlength Int) (composite_data)) = 31624)) (PreH18 : (count = ((@Zlength Int) (factor_data)))) (PreH19 : ((0 : Int) <= count)) (PreH20 : (count <= ((i * 10) + 9))) (PreH21 : (CompletePrimeTable prime_data)) (PreH22 : (FactorScanState a prime_data i j x factor_data)) (PreH23 : (FactorScanState2 a prime_data i j x factor_data)) (PreH24 : (FactorAppendCapacity prime_data i j x count)) ,
  (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.full values n a)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** (intArray.full factors count factor_data)
  ** (intArray.undef_seg factors count (n * 10))
|--
  “ ((Z.rem x (Znth j prime_data (0 : Int))) = (0 : Int)) ” &&
  “ (((Znth j prime_data (0 : Int)) * (Znth j prime_data (0 : Int))) <= x) ” &&
  “ (j < pc) ” &&
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (2 <= ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (a)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= pc) ” &&
  “ (1 <= x) ” &&
  “ (x <= 1000000000) ” &&
  “ (pc = ((@Zlength Int) (prime_data))) ” &&
  “ ((0 : Int) <= pc) ” &&
  “ (pc < 4000) ” &&
  “ (((@Zlength Int) (composite_data)) = 31624) ” &&
  “ (count = ((@Zlength Int) (factor_data))) ” &&
  “ ((0 : Int) <= count) ” &&
  “ (count <= ((i * 10) + 9)) ” &&
  “ (CompletePrimeTable prime_data) ” &&
  “ (FactorScanState a prime_data i j x factor_data) ” &&
  “ (FactorScanState2 a prime_data i j x factor_data) ” &&
  “ (FactorAppendCapacity prime_data i j x count) ”
  &&  (((( &( "primes" ) ) + (j * sizeof(INT)))) # Int |-> ((Znth j prime_data (0 : Int))))
  ** (intArray.missing_i ( &( "primes" ) ) j (0 : Int) pc prime_data)
  ** (intArray.full values n a)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** (intArray.full factors count factor_data)
  ** (intArray.undef_seg factors count (n * 10))

noncomputable def solver_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) (factors : Int) ,
forall (PreH1 : ((Z.rem x (Znth j prime_data (0 : Int))) = (0 : Int))) (PreH2 : (((Znth j prime_data (0 : Int)) * (Znth j prime_data (0 : Int))) <= x)) (PreH3 : (j < pc)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (2 <= ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (a)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= pc)) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000000)) (PreH14 : (pc = ((@Zlength Int) (prime_data)))) (PreH15 : ((0 : Int) <= pc)) (PreH16 : (pc < 4000)) (PreH17 : (((@Zlength Int) (composite_data)) = 31624)) (PreH18 : (count = ((@Zlength Int) (factor_data)))) (PreH19 : ((0 : Int) <= count)) (PreH20 : (count <= ((i * 10) + 9))) (PreH21 : (CompletePrimeTable prime_data)) (PreH22 : (FactorScanState a prime_data i j x factor_data)) (PreH23 : (FactorScanState2 a prime_data i j x factor_data)) (PreH24 : (FactorAppendCapacity prime_data i j x count)) ,
  (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.full values n a)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** (intArray.full factors count factor_data)
  ** (intArray.undef_seg factors count (n * 10))
|--
  “ ((Z.rem x (Znth j prime_data (0 : Int))) = (0 : Int)) ” &&
  “ (((Znth j prime_data (0 : Int)) * (Znth j prime_data (0 : Int))) <= x) ” &&
  “ (j < pc) ” &&
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (2 <= ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (a)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= pc) ” &&
  “ (1 <= x) ” &&
  “ (x <= 1000000000) ” &&
  “ (pc = ((@Zlength Int) (prime_data))) ” &&
  “ ((0 : Int) <= pc) ” &&
  “ (pc < 4000) ” &&
  “ (((@Zlength Int) (composite_data)) = 31624) ” &&
  “ (count = ((@Zlength Int) (factor_data))) ” &&
  “ ((0 : Int) <= count) ” &&
  “ (count <= ((i * 10) + 9)) ” &&
  “ (CompletePrimeTable prime_data) ” &&
  “ (FactorScanState a prime_data i j x factor_data) ” &&
  “ (FactorScanState2 a prime_data i j x factor_data) ” &&
  “ (FactorAppendCapacity prime_data i j x count) ”
  &&  (((factors + (count * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg factors (count + 1) (n * 10))
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.full values n a)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** (intArray.full factors count factor_data)

noncomputable def solver_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) (factors : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (a)))) (PreH2 : (2 <= ((@Zlength Int) (a)))) (PreH3 : (((@Zlength Int) (a)) <= 100000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j < pc)) (PreH9 : (1 <= x)) (PreH10 : (x <= 1000000000)) (PreH11 : (pc = ((@Zlength Int) (prime_data)))) (PreH12 : ((0 : Int) <= pc)) (PreH13 : (pc < 4000)) (PreH14 : (((@Zlength Int) (composite_data)) = 31624)) (PreH15 : (count = ((@Zlength Int) (factor_data)))) (PreH16 : (1 <= count)) (PreH17 : (count <= ((i * 10) + 9))) (PreH18 : (CompletePrimeTable prime_data)) (PreH19 : (FactorDivideState a prime_data i j x factor_data)) (PreH20 : (FactorDivideState2 a prime_data i j x factor_data)) ,
  (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** (intArray.full factors count factor_data)
  ** (intArray.undef_seg factors count (n * 10))
|--
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (2 <= ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (a)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < pc) ” &&
  “ (1 <= x) ” &&
  “ (x <= 1000000000) ” &&
  “ (pc = ((@Zlength Int) (prime_data))) ” &&
  “ ((0 : Int) <= pc) ” &&
  “ (pc < 4000) ” &&
  “ (((@Zlength Int) (composite_data)) = 31624) ” &&
  “ (count = ((@Zlength Int) (factor_data))) ” &&
  “ (1 <= count) ” &&
  “ (count <= ((i * 10) + 9)) ” &&
  “ (CompletePrimeTable prime_data) ” &&
  “ (FactorDivideState a prime_data i j x factor_data) ” &&
  “ (FactorDivideState2 a prime_data i j x factor_data) ”
  &&  (((( &( "primes" ) ) + (j * sizeof(INT)))) # Int |-> ((Znth j prime_data (0 : Int))))
  ** (intArray.missing_i ( &( "primes" ) ) j (0 : Int) pc prime_data)
  ** (intArray.full values n a)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** (intArray.full factors count factor_data)
  ** (intArray.undef_seg factors count (n * 10))

noncomputable def solver_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) (factors : Int) ,
forall (PreH1 : ((Z.rem x (Znth j prime_data (0 : Int))) = (0 : Int))) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j < pc)) (PreH10 : (1 <= x)) (PreH11 : (x <= 1000000000)) (PreH12 : (pc = ((@Zlength Int) (prime_data)))) (PreH13 : ((0 : Int) <= pc)) (PreH14 : (pc < 4000)) (PreH15 : (((@Zlength Int) (composite_data)) = 31624)) (PreH16 : (count = ((@Zlength Int) (factor_data)))) (PreH17 : (1 <= count)) (PreH18 : (count <= ((i * 10) + 9))) (PreH19 : (CompletePrimeTable prime_data)) (PreH20 : (FactorDivideState a prime_data i j x factor_data)) (PreH21 : (FactorDivideState2 a prime_data i j x factor_data)) ,
  (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.full values n a)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** (intArray.full factors count factor_data)
  ** (intArray.undef_seg factors count (n * 10))
|--
  “ ((Z.rem x (Znth j prime_data (0 : Int))) = (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (2 <= ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (a)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < pc) ” &&
  “ (1 <= x) ” &&
  “ (x <= 1000000000) ” &&
  “ (pc = ((@Zlength Int) (prime_data))) ” &&
  “ ((0 : Int) <= pc) ” &&
  “ (pc < 4000) ” &&
  “ (((@Zlength Int) (composite_data)) = 31624) ” &&
  “ (count = ((@Zlength Int) (factor_data))) ” &&
  “ (1 <= count) ” &&
  “ (count <= ((i * 10) + 9)) ” &&
  “ (CompletePrimeTable prime_data) ” &&
  “ (FactorDivideState a prime_data i j x factor_data) ” &&
  “ (FactorDivideState2 a prime_data i j x factor_data) ”
  &&  (((( &( "primes" ) ) + (j * sizeof(INT)))) # Int |-> ((Znth j prime_data (0 : Int))))
  ** (intArray.missing_i ( &( "primes" ) ) j (0 : Int) pc prime_data)
  ** (intArray.full values n a)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** (intArray.full factors count factor_data)
  ** (intArray.undef_seg factors count (n * 10))

noncomputable def solver_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) (factors : Int) ,
forall (PreH1 : (x > 1)) (PreH2 : (j >= pc)) (PreH3 : (n = ((@Zlength Int) (a)))) (PreH4 : (2 <= ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (a)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= pc)) (PreH11 : (1 <= x)) (PreH12 : (x <= 1000000000)) (PreH13 : (pc = ((@Zlength Int) (prime_data)))) (PreH14 : ((0 : Int) <= pc)) (PreH15 : (pc < 4000)) (PreH16 : (((@Zlength Int) (composite_data)) = 31624)) (PreH17 : (count = ((@Zlength Int) (factor_data)))) (PreH18 : ((0 : Int) <= count)) (PreH19 : (count <= ((i * 10) + 9))) (PreH20 : (CompletePrimeTable prime_data)) (PreH21 : (FactorScanState a prime_data i j x factor_data)) (PreH22 : (FactorScanState2 a prime_data i j x factor_data)) (PreH23 : (FactorAppendCapacity prime_data i j x count)) ,
  (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** (intArray.full factors count factor_data)
  ** (intArray.undef_seg factors count (n * 10))
|--
  “ (x > 1) ” &&
  “ (j >= pc) ” &&
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (2 <= ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (a)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= pc) ” &&
  “ (1 <= x) ” &&
  “ (x <= 1000000000) ” &&
  “ (pc = ((@Zlength Int) (prime_data))) ” &&
  “ ((0 : Int) <= pc) ” &&
  “ (pc < 4000) ” &&
  “ (((@Zlength Int) (composite_data)) = 31624) ” &&
  “ (count = ((@Zlength Int) (factor_data))) ” &&
  “ ((0 : Int) <= count) ” &&
  “ (count <= ((i * 10) + 9)) ” &&
  “ (CompletePrimeTable prime_data) ” &&
  “ (FactorScanState a prime_data i j x factor_data) ” &&
  “ (FactorScanState2 a prime_data i j x factor_data) ” &&
  “ (FactorAppendCapacity prime_data i j x count) ”
  &&  (((factors + (count * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg factors (count + 1) (n * 10))
  ** (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** (intArray.full factors count factor_data)

noncomputable def solver_partial_solve_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (j : Int) (pc : Int) (x : Int) (count : Int) (factors : Int) ,
forall (PreH1 : (x > 1)) (PreH2 : (((Znth j prime_data (0 : Int)) * (Znth j prime_data (0 : Int))) > x)) (PreH3 : (j < pc)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (2 <= ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (a)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= pc)) (PreH12 : (1 <= x)) (PreH13 : (x <= 1000000000)) (PreH14 : (pc = ((@Zlength Int) (prime_data)))) (PreH15 : ((0 : Int) <= pc)) (PreH16 : (pc < 4000)) (PreH17 : (((@Zlength Int) (composite_data)) = 31624)) (PreH18 : (count = ((@Zlength Int) (factor_data)))) (PreH19 : ((0 : Int) <= count)) (PreH20 : (count <= ((i * 10) + 9))) (PreH21 : (CompletePrimeTable prime_data)) (PreH22 : (FactorScanState a prime_data i j x factor_data)) (PreH23 : (FactorScanState2 a prime_data i j x factor_data)) (PreH24 : (FactorAppendCapacity prime_data i j x count)) ,
  (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.full values n a)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** (intArray.full factors count factor_data)
  ** (intArray.undef_seg factors count (n * 10))
|--
  “ (x > 1) ” &&
  “ (((Znth j prime_data (0 : Int)) * (Znth j prime_data (0 : Int))) > x) ” &&
  “ (j < pc) ” &&
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (2 <= ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (a)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= pc) ” &&
  “ (1 <= x) ” &&
  “ (x <= 1000000000) ” &&
  “ (pc = ((@Zlength Int) (prime_data))) ” &&
  “ ((0 : Int) <= pc) ” &&
  “ (pc < 4000) ” &&
  “ (((@Zlength Int) (composite_data)) = 31624) ” &&
  “ (count = ((@Zlength Int) (factor_data))) ” &&
  “ ((0 : Int) <= count) ” &&
  “ (count <= ((i * 10) + 9)) ” &&
  “ (CompletePrimeTable prime_data) ” &&
  “ (FactorScanState a prime_data i j x factor_data) ” &&
  “ (FactorScanState2 a prime_data i j x factor_data) ” &&
  “ (FactorAppendCapacity prime_data i j x count) ”
  &&  (((factors + (count * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg factors (count + 1) (n * 10))
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.full values n a)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** (intArray.full factors count factor_data)

noncomputable def solver_partial_solve_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (factor_data : (List Int)) (i : Int) (pc : Int) (count : Int) (factors : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (pc = ((@Zlength Int) (prime_data)))) (PreH9 : ((0 : Int) <= pc)) (PreH10 : (pc < 4000)) (PreH11 : (((@Zlength Int) (composite_data)) = 31624)) (PreH12 : (count = ((@Zlength Int) (factor_data)))) (PreH13 : ((0 : Int) <= count)) (PreH14 : (count <= (i * 10))) (PreH15 : (CompletePrimeTable prime_data)) (PreH16 : (PrimeFactorBagPrefix a i factor_data)) ,
  (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** (intArray.full factors count factor_data)
  ** (intArray.undef_seg factors count (n * 10))
|--
  “ (count = ((@Zlength Int) (factor_data))) ” &&
  “ (sizeof(INT) = sizeof(INT)) ” &&
  “ (i >= n) ” &&
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (2 <= ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (a)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (a)))) -> ((1 <= (Znth k a (0 : Int))) ∧ ((Znth k a (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (pc = ((@Zlength Int) (prime_data))) ” &&
  “ ((0 : Int) <= pc) ” &&
  “ (pc < 4000) ” &&
  “ (((@Zlength Int) (composite_data)) = 31624) ” &&
  “ (count = ((@Zlength Int) (factor_data))) ” &&
  “ ((0 : Int) <= count) ” &&
  “ (count <= (i * 10)) ” &&
  “ (CompletePrimeTable prime_data) ” &&
  “ (PrimeFactorBagPrefix a i factor_data) ”
  &&  (intArray.full factors count factor_data)
  ** (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** (intArray.undef_seg factors count (n * 10))

noncomputable def solver_partial_solve_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (sorted : (List Int)) (count : Int) (i : Int) (pc : Int) (ok : Int) (factors : Int) ,
forall (PreH1 : (i < count)) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : ((0 : Int) <= count)) (PreH6 : (count <= (n * 10))) (PreH7 : (1 <= i)) (PreH8 : (i <= (count + 1))) (PreH9 : (pc = ((@Zlength Int) (prime_data)))) (PreH10 : ((0 : Int) <= pc)) (PreH11 : (pc < 4000)) (PreH12 : (((@Zlength Int) (composite_data)) = 31624)) (PreH13 : (((@Zlength Int) (sorted)) = count)) (PreH14 : (increasing sorted)) (PreH15 : (PrimeFactorBagPrefix a n sorted)) (PreH16 : (DuplicateScanLoopState sorted count i ok)) ,
  (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** (intArray.full factors count sorted)
  ** (intArray.undef_seg factors count (n * 10))
|--
  “ (i < count) ” &&
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (2 <= ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (a)) <= 100000) ” &&
  “ ((0 : Int) <= count) ” &&
  “ (count <= (n * 10)) ” &&
  “ (1 <= i) ” &&
  “ (i <= (count + 1)) ” &&
  “ (pc = ((@Zlength Int) (prime_data))) ” &&
  “ ((0 : Int) <= pc) ” &&
  “ (pc < 4000) ” &&
  “ (((@Zlength Int) (composite_data)) = 31624) ” &&
  “ (((@Zlength Int) (sorted)) = count) ” &&
  “ (increasing sorted) ” &&
  “ (PrimeFactorBagPrefix a n sorted) ” &&
  “ (DuplicateScanLoopState sorted count i ok) ”
  &&  (((factors + (i * sizeof(INT)))) # Int |-> ((Znth i sorted (0 : Int))))
  ** (intArray.missing_i factors i (0 : Int) count sorted)
  ** (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** (intArray.undef_seg factors count (n * 10))

noncomputable def solver_partial_solve_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (sorted : (List Int)) (count : Int) (i : Int) (pc : Int) (ok : Int) (factors : Int) ,
forall (PreH1 : (i < count)) (PreH2 : (n = ((@Zlength Int) (a)))) (PreH3 : (2 <= ((@Zlength Int) (a)))) (PreH4 : (((@Zlength Int) (a)) <= 100000)) (PreH5 : ((0 : Int) <= count)) (PreH6 : (count <= (n * 10))) (PreH7 : (1 <= i)) (PreH8 : (i <= (count + 1))) (PreH9 : (pc = ((@Zlength Int) (prime_data)))) (PreH10 : ((0 : Int) <= pc)) (PreH11 : (pc < 4000)) (PreH12 : (((@Zlength Int) (composite_data)) = 31624)) (PreH13 : (((@Zlength Int) (sorted)) = count)) (PreH14 : (increasing sorted)) (PreH15 : (PrimeFactorBagPrefix a n sorted)) (PreH16 : (DuplicateScanLoopState sorted count i ok)) ,
  (intArray.full factors count sorted)
  ** (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** (intArray.undef_seg factors count (n * 10))
|--
  “ (i < count) ” &&
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (2 <= ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (a)) <= 100000) ” &&
  “ ((0 : Int) <= count) ” &&
  “ (count <= (n * 10)) ” &&
  “ (1 <= i) ” &&
  “ (i <= (count + 1)) ” &&
  “ (pc = ((@Zlength Int) (prime_data))) ” &&
  “ ((0 : Int) <= pc) ” &&
  “ (pc < 4000) ” &&
  “ (((@Zlength Int) (composite_data)) = 31624) ” &&
  “ (((@Zlength Int) (sorted)) = count) ” &&
  “ (increasing sorted) ” &&
  “ (PrimeFactorBagPrefix a n sorted) ” &&
  “ (DuplicateScanLoopState sorted count i ok) ”
  &&  (((factors + ((i - 1) * sizeof(INT)))) # Int |-> ((Znth (i - 1) sorted (0 : Int))))
  ** (intArray.missing_i factors (i - 1) (0 : Int) count sorted)
  ** (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** (intArray.undef_seg factors count (n * 10))

noncomputable def solver_partial_solve_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (values : Int) (n : Int) (prime_data : (List Int)) (composite_data : (List Int)) (sorted : (List Int)) (count : Int) (pc : Int) (ok : Int) (factors : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (a)))) (PreH2 : (2 <= ((@Zlength Int) (a)))) (PreH3 : (((@Zlength Int) (a)) <= 100000)) (PreH4 : ((0 : Int) <= count)) (PreH5 : (count <= (n * 10))) (PreH6 : (pc = ((@Zlength Int) (prime_data)))) (PreH7 : ((0 : Int) <= pc)) (PreH8 : (pc < 4000)) (PreH9 : (((@Zlength Int) (composite_data)) = 31624)) (PreH10 : (((@Zlength Int) (sorted)) = count)) (PreH11 : (increasing sorted)) (PreH12 : (PrimeFactorBagPrefix a n sorted)) (PreH13 : (DuplicatePrefixState sorted count ok)) (PreH14 : (Spec a ok)) ,
  (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)
  ** (intArray.full factors count sorted)
  ** (intArray.undef_seg factors count (n * 10))
|--
  “ ((0 : Int) <= count) ” &&
  “ (count <= (n * 10)) ” &&
  “ (((@Zlength Int) (sorted)) = count) ” &&
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (2 <= ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (a)) <= 100000) ” &&
  “ ((0 : Int) <= count) ” &&
  “ (count <= (n * 10)) ” &&
  “ (pc = ((@Zlength Int) (prime_data))) ” &&
  “ ((0 : Int) <= pc) ” &&
  “ (pc < 4000) ” &&
  “ (((@Zlength Int) (composite_data)) = 31624) ” &&
  “ (((@Zlength Int) (sorted)) = count) ” &&
  “ (increasing sorted) ” &&
  “ (PrimeFactorBagPrefix a n sorted) ” &&
  “ (DuplicatePrefixState sorted count ok) ” &&
  “ (Spec a ok) ”
  &&  (intArray.full factors count sorted)
  ** (intArray.undef_seg factors count (n * 10))
  ** (intArray.full values n a)
  ** (intArray.full ( &( "primes" ) ) pc prime_data)
  ** (intArray.undef_seg ( &( "primes" ) ) pc 4000)
  ** (ucharArray.full ( &( "composite" ) ) 31624 composite_data)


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
  proof_of_solver_safety_wit_25 : solver_safety_wit_25 (programVariables := programVariables)
  proof_of_solver_safety_wit_26 : solver_safety_wit_26 (programVariables := programVariables)
  proof_of_solver_safety_wit_27 : solver_safety_wit_27 (programVariables := programVariables)
  proof_of_solver_safety_wit_29 : solver_safety_wit_29 (programVariables := programVariables)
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
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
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
  proof_of_solver_safety_wit_23 : solver_safety_wit_23 (programVariables := programVariables)
  proof_of_solver_safety_wit_24 : solver_safety_wit_24 (programVariables := programVariables)
  proof_of_solver_safety_wit_28 : solver_safety_wit_28 (programVariables := programVariables)
  proof_of_solver_safety_wit_30 : solver_safety_wit_30 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3 : solver_entail_wit_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_1 : solver_entail_wit_4_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_2 : solver_entail_wit_4_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_3 : solver_entail_wit_4_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_5 : solver_entail_wit_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_6 : solver_entail_wit_6 (programVariables := programVariables)
  proof_of_solver_entail_wit_7 : solver_entail_wit_7 (programVariables := programVariables)
  proof_of_solver_entail_wit_8 : solver_entail_wit_8 (programVariables := programVariables)
  proof_of_solver_entail_wit_9_1 : solver_entail_wit_9_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_9_2 : solver_entail_wit_9_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_10_1 : solver_entail_wit_10_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_10_2 : solver_entail_wit_10_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_10_3 : solver_entail_wit_10_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_10_4 : solver_entail_wit_10_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_11 : solver_entail_wit_11 (programVariables := programVariables)
  proof_of_solver_entail_wit_12 : solver_entail_wit_12 (programVariables := programVariables)
  proof_of_solver_entail_wit_13_1 : solver_entail_wit_13_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_13_2 : solver_entail_wit_13_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_14 : solver_entail_wit_14 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P048_1771C_hossam_and_trainees_goal
