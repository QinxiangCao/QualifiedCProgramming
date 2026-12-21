import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program
open CF09P082
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P082_623B_array_gcd_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def add_factors_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (v0 : Int) (k0 : Int) (pre : (List Int)) (v : Int) (primes : Int) (nprime : Int) (all : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (all)) = 256)) (PreH2 : (((@sublist Int) ((0 : Int)) (k0) (all)) = pre)) (PreH3 : (v = v0)) (PreH4 : (1 <= v0)) (PreH5 : (v0 <= 1000000001)) (PreH6 : ((0 : Int) <= k0)) (PreH7 : (k0 <= 200)) (PreH8 : (((@Zlength Int) (pre)) = k0)) ,
  ((( &( "d" ) )) # Int64 |->_)
  ** ((( &( "primes" ) )) # Ptr |-> (primes))
  ** (int64Array.full primes 256 all)
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "nprime" ) )) # Ptr |-> (nprime))
  ** ((nprime) # Int |-> (k0))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def add_factors_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (v0 : Int) (k0 : Int) (pre : (List Int)) (primes : Int) (nprime : Int) (fs : (List Int)) (all : (List Int)) (v : Int) (d : Int) ,
forall (PreH1 : (1 <= v0)) (PreH2 : (v0 <= 1000000001)) (PreH3 : (1 <= v)) (PreH4 : (v <= v0)) (PreH5 : (2 <= d)) (PreH6 : (d <= 31624)) (PreH7 : ((0 : Int) <= k0)) (PreH8 : (k0 <= 200)) (PreH9 : (((@Zlength Int) (pre)) = k0)) (PreH10 : ((0 : Int) <= ((@Zlength Int) (fs)))) (PreH11 : (((@Zlength Int) (fs)) <= 29)) (PreH12 : (((@Zlength Int) (all)) = 256)) (PreH13 : (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs)))) (all)) = (pre ++ fs))) (PreH14 : (AddFactorsScan v0 v d fs)) ,
  ((( &( "primes" ) )) # Ptr |-> (primes))
  ** ((( &( "nprime" ) )) # Ptr |-> (nprime))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "d" ) )) # Int64 |-> (d))
  ** ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs)))))
  ** (int64Array.full primes 256 all)
|--
  “ ((d * d) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (d * d)) ”

noncomputable def add_factors_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (v0 : Int) (k0 : Int) (pre : (List Int)) (primes : Int) (nprime : Int) (fs : (List Int)) (all : (List Int)) (v : Int) (d : Int) ,
forall (PreH1 : ((d * d) <= v)) (PreH2 : (1 <= v0)) (PreH3 : (v0 <= 1000000001)) (PreH4 : (1 <= v)) (PreH5 : (v <= v0)) (PreH6 : (2 <= d)) (PreH7 : (d <= 31624)) (PreH8 : ((0 : Int) <= k0)) (PreH9 : (k0 <= 200)) (PreH10 : (((@Zlength Int) (pre)) = k0)) (PreH11 : ((0 : Int) <= ((@Zlength Int) (fs)))) (PreH12 : (((@Zlength Int) (fs)) <= 29)) (PreH13 : (((@Zlength Int) (all)) = 256)) (PreH14 : (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs)))) (all)) = (pre ++ fs))) (PreH15 : (AddFactorsScan v0 v d fs)) ,
  ((( &( "primes" ) )) # Ptr |-> (primes))
  ** ((( &( "nprime" ) )) # Ptr |-> (nprime))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "d" ) )) # Int64 |-> (d))
  ** ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs)))))
  ** (int64Array.full primes 256 all)
|--
  “ ((v ≠ (-9223372036854775808)) ∨ (d ≠ (-1))) ” &&
  “ (d ≠ (0 : Int)) ”

noncomputable def add_factors_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (v0 : Int) (k0 : Int) (pre : (List Int)) (primes : Int) (nprime : Int) (fs : (List Int)) (all : (List Int)) (v : Int) (d : Int) ,
forall (PreH1 : ((d * d) <= v)) (PreH2 : (1 <= v0)) (PreH3 : (v0 <= 1000000001)) (PreH4 : (1 <= v)) (PreH5 : (v <= v0)) (PreH6 : (2 <= d)) (PreH7 : (d <= 31624)) (PreH8 : ((0 : Int) <= k0)) (PreH9 : (k0 <= 200)) (PreH10 : (((@Zlength Int) (pre)) = k0)) (PreH11 : ((0 : Int) <= ((@Zlength Int) (fs)))) (PreH12 : (((@Zlength Int) (fs)) <= 29)) (PreH13 : (((@Zlength Int) (all)) = 256)) (PreH14 : (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs)))) (all)) = (pre ++ fs))) (PreH15 : (AddFactorsScan v0 v d fs)) ,
  ((( &( "primes" ) )) # Ptr |-> (primes))
  ** ((( &( "nprime" ) )) # Ptr |-> (nprime))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "d" ) )) # Int64 |-> (d))
  ** ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs)))))
  ** (int64Array.full primes 256 all)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def add_factors_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (v0 : Int) (k0 : Int) (pre : (List Int)) (primes : Int) (nprime : Int) (fs : (List Int)) (all : (List Int)) (v : Int) (d : Int) ,
forall (PreH1 : ((Z.rem v d) = (0 : Int))) (PreH2 : ((d * d) <= v)) (PreH3 : (1 <= v0)) (PreH4 : (v0 <= 1000000001)) (PreH5 : (1 <= v)) (PreH6 : (v <= v0)) (PreH7 : (2 <= d)) (PreH8 : (d <= 31624)) (PreH9 : ((0 : Int) <= k0)) (PreH10 : (k0 <= 200)) (PreH11 : (((@Zlength Int) (pre)) = k0)) (PreH12 : ((0 : Int) <= ((@Zlength Int) (fs)))) (PreH13 : (((@Zlength Int) (fs)) <= 29)) (PreH14 : (((@Zlength Int) (all)) = 256)) (PreH15 : (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs)))) (all)) = (pre ++ fs))) (PreH16 : (AddFactorsScan v0 v d fs)) ,
  (int64Array.full primes 256 ((@replace_Znth Int) ((k0 + ((@Zlength Int) (fs)))) (d) (all)))
  ** ((( &( "primes" ) )) # Ptr |-> (primes))
  ** ((( &( "nprime" ) )) # Ptr |-> (nprime))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "d" ) )) # Int64 |-> (d))
  ** ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs)))))
|--
  “ (((k0 + ((@Zlength Int) (fs))) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((k0 + ((@Zlength Int) (fs))) + 1)) ”

noncomputable def add_factors_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (v0 : Int) (k0 : Int) (pre : (List Int)) (primes : Int) (nprime : Int) (fs : (List Int)) (all : (List Int)) (v : Int) (d : Int) ,
forall (PreH1 : ((Z.rem v d) = (0 : Int))) (PreH2 : ((d * d) <= v)) (PreH3 : (1 <= v0)) (PreH4 : (v0 <= 1000000001)) (PreH5 : (1 <= v)) (PreH6 : (v <= v0)) (PreH7 : (2 <= d)) (PreH8 : (d <= 31624)) (PreH9 : ((0 : Int) <= k0)) (PreH10 : (k0 <= 200)) (PreH11 : (((@Zlength Int) (pre)) = k0)) (PreH12 : ((0 : Int) <= ((@Zlength Int) (fs)))) (PreH13 : (((@Zlength Int) (fs)) <= 29)) (PreH14 : (((@Zlength Int) (all)) = 256)) (PreH15 : (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs)))) (all)) = (pre ++ fs))) (PreH16 : (AddFactorsScan v0 v d fs)) ,
  (int64Array.full primes 256 ((@replace_Znth Int) ((k0 + ((@Zlength Int) (fs)))) (d) (all)))
  ** ((( &( "primes" ) )) # Ptr |-> (primes))
  ** ((( &( "nprime" ) )) # Ptr |-> (nprime))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "d" ) )) # Int64 |-> (d))
  ** ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs)))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def add_factors_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (v0 : Int) (k0 : Int) (pre : (List Int)) (primes : Int) (nprime : Int) (fs : (List Int)) (all : (List Int)) (v : Int) (d : Int) ,
forall (PreH1 : (1 <= v0)) (PreH2 : (v0 <= 1000000001)) (PreH3 : (1 <= v)) (PreH4 : (v <= v0)) (PreH5 : (2 <= d)) (PreH6 : (d <= 31624)) (PreH7 : ((d * d) <= v0)) (PreH8 : ((0 : Int) <= k0)) (PreH9 : (k0 <= 200)) (PreH10 : (((@Zlength Int) (pre)) = k0)) (PreH11 : (1 <= ((@Zlength Int) (fs)))) (PreH12 : (((@Zlength Int) (fs)) <= 30)) (PreH13 : (((@Zlength Int) (all)) = 256)) (PreH14 : (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs)))) (all)) = (pre ++ fs))) (PreH15 : (AddFactorsExtract v0 v d fs)) (PreH16 : (AddFactorsScan v0 v d fs)) ,
  ((( &( "primes" ) )) # Ptr |-> (primes))
  ** ((( &( "nprime" ) )) # Ptr |-> (nprime))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "d" ) )) # Int64 |-> (d))
  ** ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs)))))
  ** (int64Array.full primes 256 all)
|--
  “ ((v ≠ (-9223372036854775808)) ∨ (d ≠ (-1))) ” &&
  “ (d ≠ (0 : Int)) ”

noncomputable def add_factors_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (v0 : Int) (k0 : Int) (pre : (List Int)) (primes : Int) (nprime : Int) (fs : (List Int)) (all : (List Int)) (v : Int) (d : Int) ,
forall (PreH1 : (1 <= v0)) (PreH2 : (v0 <= 1000000001)) (PreH3 : (1 <= v)) (PreH4 : (v <= v0)) (PreH5 : (2 <= d)) (PreH6 : (d <= 31624)) (PreH7 : ((d * d) <= v0)) (PreH8 : ((0 : Int) <= k0)) (PreH9 : (k0 <= 200)) (PreH10 : (((@Zlength Int) (pre)) = k0)) (PreH11 : (1 <= ((@Zlength Int) (fs)))) (PreH12 : (((@Zlength Int) (fs)) <= 30)) (PreH13 : (((@Zlength Int) (all)) = 256)) (PreH14 : (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs)))) (all)) = (pre ++ fs))) (PreH15 : (AddFactorsExtract v0 v d fs)) (PreH16 : ((Z.rem v d) = (0 : Int))) ,
  ((( &( "primes" ) )) # Ptr |-> (primes))
  ** ((( &( "nprime" ) )) # Ptr |-> (nprime))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "d" ) )) # Int64 |-> (d))
  ** ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs)))))
  ** (int64Array.full primes 256 all)
|--
  “ ((v ≠ (-9223372036854775808)) ∨ (d ≠ (-1))) ” &&
  “ (d ≠ (0 : Int)) ”

noncomputable def add_factors_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (v0 : Int) (k0 : Int) (pre : (List Int)) (primes : Int) (nprime : Int) (fs : (List Int)) (all : (List Int)) (v : Int) (d : Int) ,
forall (PreH1 : (1 <= v0)) (PreH2 : (v0 <= 1000000001)) (PreH3 : (1 <= v)) (PreH4 : (v <= v0)) (PreH5 : (2 <= d)) (PreH6 : (d <= 31624)) (PreH7 : ((d * d) <= v0)) (PreH8 : ((0 : Int) <= k0)) (PreH9 : (k0 <= 200)) (PreH10 : (((@Zlength Int) (pre)) = k0)) (PreH11 : (1 <= ((@Zlength Int) (fs)))) (PreH12 : (((@Zlength Int) (fs)) <= 30)) (PreH13 : (((@Zlength Int) (all)) = 256)) (PreH14 : (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs)))) (all)) = (pre ++ fs))) (PreH15 : (AddFactorsExtract v0 v d fs)) (PreH16 : ((Z.rem v d) = (0 : Int))) ,
  ((( &( "primes" ) )) # Ptr |-> (primes))
  ** ((( &( "nprime" ) )) # Ptr |-> (nprime))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "d" ) )) # Int64 |-> (d))
  ** ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs)))))
  ** (int64Array.full primes 256 all)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def add_factors_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (v0 : Int) (k0 : Int) (pre : (List Int)) (primes : Int) (nprime : Int) (fs : (List Int)) (all : (List Int)) (v : Int) (d : Int) ,
forall (PreH1 : (1 <= v0)) (PreH2 : (v0 <= 1000000001)) (PreH3 : (1 <= v)) (PreH4 : (v <= v0)) (PreH5 : (2 <= d)) (PreH6 : (d <= 31624)) (PreH7 : ((d * d) <= v0)) (PreH8 : ((0 : Int) <= k0)) (PreH9 : (k0 <= 200)) (PreH10 : (((@Zlength Int) (pre)) = k0)) (PreH11 : (1 <= ((@Zlength Int) (fs)))) (PreH12 : (((@Zlength Int) (fs)) <= 30)) (PreH13 : (((@Zlength Int) (all)) = 256)) (PreH14 : (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs)))) (all)) = (pre ++ fs))) (PreH15 : (AddFactorsExtract v0 v d fs)) (PreH16 : (AddFactorsScan v0 v d fs)) ,
  ((( &( "primes" ) )) # Ptr |-> (primes))
  ** ((( &( "nprime" ) )) # Ptr |-> (nprime))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "d" ) )) # Int64 |-> (d))
  ** ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs)))))
  ** (int64Array.full primes 256 all)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def add_factors_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (v0 : Int) (k0 : Int) (pre : (List Int)) (primes : Int) (nprime : Int) (fs : (List Int)) (all : (List Int)) (v : Int) (d : Int) ,
forall (PreH1 : ((Z.rem v d) ≠ (0 : Int))) (PreH2 : (1 <= v0)) (PreH3 : (v0 <= 1000000001)) (PreH4 : (1 <= v)) (PreH5 : (v <= v0)) (PreH6 : (2 <= d)) (PreH7 : (d <= 31624)) (PreH8 : ((d * d) <= v0)) (PreH9 : ((0 : Int) <= k0)) (PreH10 : (k0 <= 200)) (PreH11 : (((@Zlength Int) (pre)) = k0)) (PreH12 : (1 <= ((@Zlength Int) (fs)))) (PreH13 : (((@Zlength Int) (fs)) <= 30)) (PreH14 : (((@Zlength Int) (all)) = 256)) (PreH15 : (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs)))) (all)) = (pre ++ fs))) (PreH16 : (AddFactorsExtract v0 v d fs)) (PreH17 : ((Z.rem v d) = (0 : Int))) ,
  ((( &( "primes" ) )) # Ptr |-> (primes))
  ** ((( &( "nprime" ) )) # Ptr |-> (nprime))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "d" ) )) # Int64 |-> (d))
  ** ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs)))))
  ** (int64Array.full primes 256 all)
|--
  “ False ”

noncomputable def add_factors_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (v0 : Int) (k0 : Int) (pre : (List Int)) (primes : Int) (nprime : Int) (fs : (List Int)) (all : (List Int)) (v : Int) (d : Int) ,
forall (PreH1 : ((Z.rem v d) = (0 : Int))) (PreH2 : (1 <= v0)) (PreH3 : (v0 <= 1000000001)) (PreH4 : (1 <= v)) (PreH5 : (v <= v0)) (PreH6 : (2 <= d)) (PreH7 : (d <= 31624)) (PreH8 : ((d * d) <= v0)) (PreH9 : ((0 : Int) <= k0)) (PreH10 : (k0 <= 200)) (PreH11 : (((@Zlength Int) (pre)) = k0)) (PreH12 : (1 <= ((@Zlength Int) (fs)))) (PreH13 : (((@Zlength Int) (fs)) <= 30)) (PreH14 : (((@Zlength Int) (all)) = 256)) (PreH15 : (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs)))) (all)) = (pre ++ fs))) (PreH16 : (AddFactorsExtract v0 v d fs)) (PreH17 : ((Z.rem v d) = (0 : Int))) ,
  ((( &( "primes" ) )) # Ptr |-> (primes))
  ** ((( &( "nprime" ) )) # Ptr |-> (nprime))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "d" ) )) # Int64 |-> (d))
  ** ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs)))))
  ** (int64Array.full primes 256 all)
|--
  “ ((v ≠ (-9223372036854775808)) ∨ (d ≠ (-1))) ” &&
  “ (d ≠ (0 : Int)) ”

noncomputable def add_factors_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (v0 : Int) (k0 : Int) (pre : (List Int)) (primes : Int) (nprime : Int) (fs : (List Int)) (all : (List Int)) (v : Int) (d : Int) ,
forall (PreH1 : ((Z.rem v d) = (0 : Int))) (PreH2 : (1 <= v0)) (PreH3 : (v0 <= 1000000001)) (PreH4 : (1 <= v)) (PreH5 : (v <= v0)) (PreH6 : (2 <= d)) (PreH7 : (d <= 31624)) (PreH8 : ((d * d) <= v0)) (PreH9 : ((0 : Int) <= k0)) (PreH10 : (k0 <= 200)) (PreH11 : (((@Zlength Int) (pre)) = k0)) (PreH12 : (1 <= ((@Zlength Int) (fs)))) (PreH13 : (((@Zlength Int) (fs)) <= 30)) (PreH14 : (((@Zlength Int) (all)) = 256)) (PreH15 : (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs)))) (all)) = (pre ++ fs))) (PreH16 : (AddFactorsExtract v0 v d fs)) (PreH17 : (AddFactorsScan v0 v d fs)) ,
  ((( &( "primes" ) )) # Ptr |-> (primes))
  ** ((( &( "nprime" ) )) # Ptr |-> (nprime))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "d" ) )) # Int64 |-> (d))
  ** ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs)))))
  ** (int64Array.full primes 256 all)
|--
  “ ((v ≠ (-9223372036854775808)) ∨ (d ≠ (-1))) ” &&
  “ (d ≠ (0 : Int)) ”

noncomputable def add_factors_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (v0 : Int) (k0 : Int) (pre : (List Int)) (primes : Int) (nprime : Int) (fs : (List Int)) (all : (List Int)) (v : Int) (d : Int) ,
forall (PreH1 : ((Z.rem v d) ≠ (0 : Int))) (PreH2 : (1 <= v0)) (PreH3 : (v0 <= 1000000001)) (PreH4 : (1 <= v)) (PreH5 : (v <= v0)) (PreH6 : (2 <= d)) (PreH7 : (d <= 31624)) (PreH8 : ((d * d) <= v0)) (PreH9 : ((0 : Int) <= k0)) (PreH10 : (k0 <= 200)) (PreH11 : (((@Zlength Int) (pre)) = k0)) (PreH12 : (1 <= ((@Zlength Int) (fs)))) (PreH13 : (((@Zlength Int) (fs)) <= 30)) (PreH14 : (((@Zlength Int) (all)) = 256)) (PreH15 : (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs)))) (all)) = (pre ++ fs))) (PreH16 : (AddFactorsExtract v0 v d fs)) (PreH17 : (AddFactorsScan v0 v d fs)) ,
  ((( &( "primes" ) )) # Ptr |-> (primes))
  ** ((( &( "nprime" ) )) # Ptr |-> (nprime))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "d" ) )) # Int64 |-> (d))
  ** ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs)))))
  ** (int64Array.full primes 256 all)
|--
  “ ((d + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (d + 1)) ”

noncomputable def add_factors_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (v0 : Int) (k0 : Int) (pre : (List Int)) (primes : Int) (nprime : Int) (fs : (List Int)) (all : (List Int)) (v : Int) (d : Int) ,
forall (PreH1 : ((Z.rem v d) ≠ (0 : Int))) (PreH2 : (1 <= v0)) (PreH3 : (v0 <= 1000000001)) (PreH4 : (1 <= v)) (PreH5 : (v <= v0)) (PreH6 : (2 <= d)) (PreH7 : (d <= 31624)) (PreH8 : ((d * d) <= v0)) (PreH9 : ((0 : Int) <= k0)) (PreH10 : (k0 <= 200)) (PreH11 : (((@Zlength Int) (pre)) = k0)) (PreH12 : (1 <= ((@Zlength Int) (fs)))) (PreH13 : (((@Zlength Int) (fs)) <= 30)) (PreH14 : (((@Zlength Int) (all)) = 256)) (PreH15 : (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs)))) (all)) = (pre ++ fs))) (PreH16 : (AddFactorsExtract v0 v d fs)) (PreH17 : (AddFactorsScan v0 v d fs)) ,
  ((( &( "primes" ) )) # Ptr |-> (primes))
  ** ((( &( "nprime" ) )) # Ptr |-> (nprime))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "d" ) )) # Int64 |-> (d))
  ** ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs)))))
  ** (int64Array.full primes 256 all)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def add_factors_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (v0 : Int) (k0 : Int) (pre : (List Int)) (primes : Int) (nprime : Int) (fs : (List Int)) (all : (List Int)) (v : Int) (d : Int) ,
forall (PreH1 : ((Z.rem v d) ≠ (0 : Int))) (PreH2 : ((d * d) <= v)) (PreH3 : (1 <= v0)) (PreH4 : (v0 <= 1000000001)) (PreH5 : (1 <= v)) (PreH6 : (v <= v0)) (PreH7 : (2 <= d)) (PreH8 : (d <= 31624)) (PreH9 : ((0 : Int) <= k0)) (PreH10 : (k0 <= 200)) (PreH11 : (((@Zlength Int) (pre)) = k0)) (PreH12 : ((0 : Int) <= ((@Zlength Int) (fs)))) (PreH13 : (((@Zlength Int) (fs)) <= 29)) (PreH14 : (((@Zlength Int) (all)) = 256)) (PreH15 : (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs)))) (all)) = (pre ++ fs))) (PreH16 : (AddFactorsScan v0 v d fs)) ,
  ((( &( "primes" ) )) # Ptr |-> (primes))
  ** ((( &( "nprime" ) )) # Ptr |-> (nprime))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "d" ) )) # Int64 |-> (d))
  ** ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs)))))
  ** (int64Array.full primes 256 all)
|--
  “ ((d + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (d + 1)) ”

noncomputable def add_factors_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (v0 : Int) (k0 : Int) (pre : (List Int)) (primes : Int) (nprime : Int) (fs : (List Int)) (all : (List Int)) (v : Int) (d : Int) ,
forall (PreH1 : ((Z.rem v d) ≠ (0 : Int))) (PreH2 : ((d * d) <= v)) (PreH3 : (1 <= v0)) (PreH4 : (v0 <= 1000000001)) (PreH5 : (1 <= v)) (PreH6 : (v <= v0)) (PreH7 : (2 <= d)) (PreH8 : (d <= 31624)) (PreH9 : ((0 : Int) <= k0)) (PreH10 : (k0 <= 200)) (PreH11 : (((@Zlength Int) (pre)) = k0)) (PreH12 : ((0 : Int) <= ((@Zlength Int) (fs)))) (PreH13 : (((@Zlength Int) (fs)) <= 29)) (PreH14 : (((@Zlength Int) (all)) = 256)) (PreH15 : (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs)))) (all)) = (pre ++ fs))) (PreH16 : (AddFactorsScan v0 v d fs)) ,
  ((( &( "primes" ) )) # Ptr |-> (primes))
  ** ((( &( "nprime" ) )) # Ptr |-> (nprime))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "d" ) )) # Int64 |-> (d))
  ** ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs)))))
  ** (int64Array.full primes 256 all)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def add_factors_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (v0 : Int) (k0 : Int) (pre : (List Int)) (primes : Int) (nprime : Int) (fs : (List Int)) (all : (List Int)) (v : Int) ,
forall (PreH1 : (1 <= v0)) (PreH2 : (v0 <= 1000000001)) (PreH3 : (1 <= v)) (PreH4 : (v <= v0)) (PreH5 : ((0 : Int) <= k0)) (PreH6 : (k0 <= 200)) (PreH7 : (((@Zlength Int) (pre)) = k0)) (PreH8 : ((0 : Int) <= ((@Zlength Int) (fs)))) (PreH9 : (((@Zlength Int) (fs)) <= 29)) (PreH10 : (((@Zlength Int) (all)) = 256)) (PreH11 : (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs)))) (all)) = (pre ++ fs))) (PreH12 : (AddFactorsResidual v0 v fs)) ,
  ((( &( "primes" ) )) # Ptr |-> (primes))
  ** ((( &( "nprime" ) )) # Ptr |-> (nprime))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs)))))
  ** (int64Array.full primes 256 all)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def add_factors_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (v0 : Int) (k0 : Int) (pre : (List Int)) (primes : Int) (nprime : Int) (fs : (List Int)) (all : (List Int)) (v : Int) ,
forall (PreH1 : (v > 1)) (PreH2 : (1 <= v0)) (PreH3 : (v0 <= 1000000001)) (PreH4 : (1 <= v)) (PreH5 : (v <= v0)) (PreH6 : ((0 : Int) <= k0)) (PreH7 : (k0 <= 200)) (PreH8 : (((@Zlength Int) (pre)) = k0)) (PreH9 : ((0 : Int) <= ((@Zlength Int) (fs)))) (PreH10 : (((@Zlength Int) (fs)) <= 29)) (PreH11 : (((@Zlength Int) (all)) = 256)) (PreH12 : (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs)))) (all)) = (pre ++ fs))) (PreH13 : (AddFactorsResidual v0 v fs)) ,
  (int64Array.full primes 256 ((@replace_Znth Int) ((k0 + ((@Zlength Int) (fs)))) (v) (all)))
  ** ((( &( "primes" ) )) # Ptr |-> (primes))
  ** ((( &( "nprime" ) )) # Ptr |-> (nprime))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs)))))
|--
  “ (((k0 + ((@Zlength Int) (fs))) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((k0 + ((@Zlength Int) (fs))) + 1)) ”

noncomputable def add_factors_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (v0 : Int) (k0 : Int) (pre : (List Int)) (primes : Int) (nprime : Int) (fs : (List Int)) (all : (List Int)) (v : Int) ,
forall (PreH1 : (v > 1)) (PreH2 : (1 <= v0)) (PreH3 : (v0 <= 1000000001)) (PreH4 : (1 <= v)) (PreH5 : (v <= v0)) (PreH6 : ((0 : Int) <= k0)) (PreH7 : (k0 <= 200)) (PreH8 : (((@Zlength Int) (pre)) = k0)) (PreH9 : ((0 : Int) <= ((@Zlength Int) (fs)))) (PreH10 : (((@Zlength Int) (fs)) <= 29)) (PreH11 : (((@Zlength Int) (all)) = 256)) (PreH12 : (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs)))) (all)) = (pre ++ fs))) (PreH13 : (AddFactorsResidual v0 v fs)) ,
  (int64Array.full primes 256 ((@replace_Znth Int) ((k0 + ((@Zlength Int) (fs)))) (v) (all)))
  ** ((( &( "primes" ) )) # Ptr |-> (primes))
  ** ((( &( "nprime" ) )) # Ptr |-> (nprime))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs)))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def add_factors_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (v0 : Int) (k0 : Int) (pre : (List Int)) (v : Int) (primes : Int) (nprime : Int) (all : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (all)) = 256)) (PreH2 : (((@sublist Int) ((0 : Int)) (k0) (all)) = pre)) (PreH3 : (v = v0)) (PreH4 : (1 <= v0)) (PreH5 : (v0 <= 1000000001)) (PreH6 : ((0 : Int) <= k0)) (PreH7 : (k0 <= 200)) (PreH8 : (((@Zlength Int) (pre)) = k0)) ,
  (int64Array.full primes 256 all)
  ** ((nprime) # Int |-> (k0))
|--
  EX fs : (List Int), EX all_2 : (List Int),
  “ (1 <= v0) ” &&
  “ (v0 <= 1000000001) ” &&
  “ (1 <= v) ” &&
  “ (v <= v0) ” &&
  “ (2 <= 2) ” &&
  “ (2 <= 31624) ” &&
  “ ((0 : Int) <= k0) ” &&
  “ (k0 <= 200) ” &&
  “ (((@Zlength Int) (pre)) = k0) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (fs))) ” &&
  “ (((@Zlength Int) (fs)) <= 29) ” &&
  “ (((@Zlength Int) (all_2)) = 256) ” &&
  “ (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs)))) (all_2)) = (pre ++ fs)) ” &&
  “ (AddFactorsScan v0 v 2 fs) ”
  &&  ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs)))))
  ** (int64Array.full primes 256 all_2)
) ∨
(
forall (v0 : Int) (k0 : Int) (pre : (List Int)) (v : Int) (all : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (all)) = 256)) (PreH2 : (((@sublist Int) ((0 : Int)) (k0) (all)) = pre)) (PreH3 : (v = v0)) (PreH4 : (1 <= v0)) (PreH5 : (v0 <= 1000000001)) (PreH6 : ((0 : Int) <= k0)) (PreH7 : (k0 <= 200)) (PreH8 : (((@Zlength Int) (pre)) = k0)) ,
  TT && emp 
|--
  EX fs : (List Int),
  “ (((@Zlength Int) (pre)) = (((@Zlength Int) (pre)) + ((@Zlength Int) (fs)))) ” &&
  “ (v0 <= v0) ” &&
  “ (2 <= 2) ” &&
  “ (2 <= 31624) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (fs))) ” &&
  “ (((@Zlength Int) (fs)) <= 29) ” &&
  “ (((@sublist Int) ((0 : Int)) ((((@Zlength Int) (pre)) + ((@Zlength Int) (fs)))) (all)) = (((@sublist Int) ((0 : Int)) (((@Zlength Int) (pre))) (all)) ++ fs)) ” &&
  “ (AddFactorsScan v0 v0 2 fs) ”
  &&  emp
)

noncomputable def add_factors_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (v0 : Int) (k0 : Int) (pre : (List Int)) (primes : Int) (nprime : Int) (fs : (List Int)) (all : (List Int)) (v : Int) (d : Int) ,
forall (PreH1 : ((Z.rem v d) = (0 : Int))) (PreH2 : ((d * d) <= v)) (PreH3 : (1 <= v0)) (PreH4 : (v0 <= 1000000001)) (PreH5 : (1 <= v)) (PreH6 : (v <= v0)) (PreH7 : (2 <= d)) (PreH8 : (d <= 31624)) (PreH9 : ((0 : Int) <= k0)) (PreH10 : (k0 <= 200)) (PreH11 : (((@Zlength Int) (pre)) = k0)) (PreH12 : ((0 : Int) <= ((@Zlength Int) (fs)))) (PreH13 : (((@Zlength Int) (fs)) <= 29)) (PreH14 : (((@Zlength Int) (all)) = 256)) (PreH15 : (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs)))) (all)) = (pre ++ fs))) (PreH16 : (AddFactorsScan v0 v d fs)) ,
  (int64Array.full primes 256 ((@replace_Znth Int) ((k0 + ((@Zlength Int) (fs)))) (d) (all)))
  ** ((nprime) # Int |-> (((k0 + ((@Zlength Int) (fs))) + 1)))
|--
  (EX fs_2 : (List Int), EX all_2 : (List Int),
  “ (1 <= v0) ” &&
  “ (v0 <= 1000000001) ” &&
  “ (1 <= v) ” &&
  “ (v <= v0) ” &&
  “ (2 <= d) ” &&
  “ (d <= 31624) ” &&
  “ ((d * d) <= v0) ” &&
  “ ((0 : Int) <= k0) ” &&
  “ (k0 <= 200) ” &&
  “ (((@Zlength Int) (pre)) = k0) ” &&
  “ (1 <= ((@Zlength Int) (fs_2))) ” &&
  “ (((@Zlength Int) (fs_2)) <= 30) ” &&
  “ (((@Zlength Int) (all_2)) = 256) ” &&
  “ (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs_2)))) (all_2)) = (pre ++ fs_2)) ” &&
  “ (AddFactorsExtract v0 v d fs_2) ” &&
  “ ((Z.rem v d) = (0 : Int)) ”
  &&  ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs_2)))))
  ** (int64Array.full primes 256 all_2))
  ||
  (EX fs_2 : (List Int), EX all_2 : (List Int),
  “ (1 <= v0) ” &&
  “ (v0 <= 1000000001) ” &&
  “ (1 <= v) ” &&
  “ (v <= v0) ” &&
  “ (2 <= d) ” &&
  “ (d <= 31624) ” &&
  “ ((d * d) <= v0) ” &&
  “ ((0 : Int) <= k0) ” &&
  “ (k0 <= 200) ” &&
  “ (((@Zlength Int) (pre)) = k0) ” &&
  “ (1 <= ((@Zlength Int) (fs_2))) ” &&
  “ (((@Zlength Int) (fs_2)) <= 30) ” &&
  “ (((@Zlength Int) (all_2)) = 256) ” &&
  “ (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs_2)))) (all_2)) = (pre ++ fs_2)) ” &&
  “ (AddFactorsExtract v0 v d fs_2) ” &&
  “ (AddFactorsScan v0 v d fs_2) ”
  &&  ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs_2)))))
  ** (int64Array.full primes 256 all_2))

noncomputable def add_factors_entail_wit_3_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (v0 : Int) (k0 : Int) (pre : (List Int)) (primes : Int) (nprime : Int) (fs : (List Int)) (all : (List Int)) (v : Int) (d : Int) ,
forall (PreH1 : ((Z.rem v d) = (0 : Int))) (PreH2 : (1 <= v0)) (PreH3 : (v0 <= 1000000001)) (PreH4 : (1 <= v)) (PreH5 : (v <= v0)) (PreH6 : (2 <= d)) (PreH7 : (d <= 31624)) (PreH8 : ((d * d) <= v0)) (PreH9 : ((0 : Int) <= k0)) (PreH10 : (k0 <= 200)) (PreH11 : (((@Zlength Int) (pre)) = k0)) (PreH12 : (1 <= ((@Zlength Int) (fs)))) (PreH13 : (((@Zlength Int) (fs)) <= 30)) (PreH14 : (((@Zlength Int) (all)) = 256)) (PreH15 : (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs)))) (all)) = (pre ++ fs))) (PreH16 : (AddFactorsExtract v0 v d fs)) (PreH17 : ((Z.rem v d) = (0 : Int))) ,
  ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs)))))
  ** (int64Array.full primes 256 all)
|--
  (EX fs_2 : (List Int), EX all_2 : (List Int),
  “ (1 <= v0) ” &&
  “ (v0 <= 1000000001) ” &&
  “ (1 <= (Z.quot v d)) ” &&
  “ ((Z.quot v d) <= v0) ” &&
  “ (2 <= d) ” &&
  “ (d <= 31624) ” &&
  “ ((d * d) <= v0) ” &&
  “ ((0 : Int) <= k0) ” &&
  “ (k0 <= 200) ” &&
  “ (((@Zlength Int) (pre)) = k0) ” &&
  “ (1 <= ((@Zlength Int) (fs_2))) ” &&
  “ (((@Zlength Int) (fs_2)) <= 30) ” &&
  “ (((@Zlength Int) (all_2)) = 256) ” &&
  “ (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs_2)))) (all_2)) = (pre ++ fs_2)) ” &&
  “ (AddFactorsExtract v0 (Z.quot v d) d fs_2) ” &&
  “ ((Z.rem (Z.quot v d) d) = (0 : Int)) ”
  &&  ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs_2)))))
  ** (int64Array.full primes 256 all_2))
  ||
  (EX fs_2 : (List Int), EX all_2 : (List Int),
  “ (1 <= v0) ” &&
  “ (v0 <= 1000000001) ” &&
  “ (1 <= (Z.quot v d)) ” &&
  “ ((Z.quot v d) <= v0) ” &&
  “ (2 <= d) ” &&
  “ (d <= 31624) ” &&
  “ ((d * d) <= v0) ” &&
  “ ((0 : Int) <= k0) ” &&
  “ (k0 <= 200) ” &&
  “ (((@Zlength Int) (pre)) = k0) ” &&
  “ (1 <= ((@Zlength Int) (fs_2))) ” &&
  “ (((@Zlength Int) (fs_2)) <= 30) ” &&
  “ (((@Zlength Int) (all_2)) = 256) ” &&
  “ (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs_2)))) (all_2)) = (pre ++ fs_2)) ” &&
  “ (AddFactorsExtract v0 (Z.quot v d) d fs_2) ” &&
  “ (AddFactorsScan v0 (Z.quot v d) d fs_2) ”
  &&  ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs_2)))))
  ** (int64Array.full primes 256 all_2))

noncomputable def add_factors_entail_wit_3_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (v0 : Int) (k0 : Int) (pre : (List Int)) (primes : Int) (nprime : Int) (fs : (List Int)) (all : (List Int)) (v : Int) (d : Int) ,
forall (PreH1 : ((Z.rem v d) = (0 : Int))) (PreH2 : (1 <= v0)) (PreH3 : (v0 <= 1000000001)) (PreH4 : (1 <= v)) (PreH5 : (v <= v0)) (PreH6 : (2 <= d)) (PreH7 : (d <= 31624)) (PreH8 : ((d * d) <= v0)) (PreH9 : ((0 : Int) <= k0)) (PreH10 : (k0 <= 200)) (PreH11 : (((@Zlength Int) (pre)) = k0)) (PreH12 : (1 <= ((@Zlength Int) (fs)))) (PreH13 : (((@Zlength Int) (fs)) <= 30)) (PreH14 : (((@Zlength Int) (all)) = 256)) (PreH15 : (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs)))) (all)) = (pre ++ fs))) (PreH16 : (AddFactorsExtract v0 v d fs)) (PreH17 : (AddFactorsScan v0 v d fs)) ,
  ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs)))))
  ** (int64Array.full primes 256 all)
|--
  (EX fs_2 : (List Int), EX all_2 : (List Int),
  “ (1 <= v0) ” &&
  “ (v0 <= 1000000001) ” &&
  “ (1 <= (Z.quot v d)) ” &&
  “ ((Z.quot v d) <= v0) ” &&
  “ (2 <= d) ” &&
  “ (d <= 31624) ” &&
  “ ((d * d) <= v0) ” &&
  “ ((0 : Int) <= k0) ” &&
  “ (k0 <= 200) ” &&
  “ (((@Zlength Int) (pre)) = k0) ” &&
  “ (1 <= ((@Zlength Int) (fs_2))) ” &&
  “ (((@Zlength Int) (fs_2)) <= 30) ” &&
  “ (((@Zlength Int) (all_2)) = 256) ” &&
  “ (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs_2)))) (all_2)) = (pre ++ fs_2)) ” &&
  “ (AddFactorsExtract v0 (Z.quot v d) d fs_2) ” &&
  “ ((Z.rem (Z.quot v d) d) = (0 : Int)) ”
  &&  ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs_2)))))
  ** (int64Array.full primes 256 all_2))
  ||
  (EX fs_2 : (List Int), EX all_2 : (List Int),
  “ (1 <= v0) ” &&
  “ (v0 <= 1000000001) ” &&
  “ (1 <= (Z.quot v d)) ” &&
  “ ((Z.quot v d) <= v0) ” &&
  “ (2 <= d) ” &&
  “ (d <= 31624) ” &&
  “ ((d * d) <= v0) ” &&
  “ ((0 : Int) <= k0) ” &&
  “ (k0 <= 200) ” &&
  “ (((@Zlength Int) (pre)) = k0) ” &&
  “ (1 <= ((@Zlength Int) (fs_2))) ” &&
  “ (((@Zlength Int) (fs_2)) <= 30) ” &&
  “ (((@Zlength Int) (all_2)) = 256) ” &&
  “ (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs_2)))) (all_2)) = (pre ++ fs_2)) ” &&
  “ (AddFactorsExtract v0 (Z.quot v d) d fs_2) ” &&
  “ (AddFactorsScan v0 (Z.quot v d) d fs_2) ”
  &&  ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs_2)))))
  ** (int64Array.full primes 256 all_2))

noncomputable def add_factors_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (v0 : Int) (k0 : Int) (pre : (List Int)) (primes : Int) (nprime : Int) (fs : (List Int)) (all : (List Int)) (v : Int) (d : Int) ,
forall (PreH1 : ((d * d) > v)) (PreH2 : (1 <= v0)) (PreH3 : (v0 <= 1000000001)) (PreH4 : (1 <= v)) (PreH5 : (v <= v0)) (PreH6 : (2 <= d)) (PreH7 : (d <= 31624)) (PreH8 : ((0 : Int) <= k0)) (PreH9 : (k0 <= 200)) (PreH10 : (((@Zlength Int) (pre)) = k0)) (PreH11 : ((0 : Int) <= ((@Zlength Int) (fs)))) (PreH12 : (((@Zlength Int) (fs)) <= 29)) (PreH13 : (((@Zlength Int) (all)) = 256)) (PreH14 : (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs)))) (all)) = (pre ++ fs))) (PreH15 : (AddFactorsScan v0 v d fs)) ,
  ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs)))))
  ** (int64Array.full primes 256 all)
|--
  EX fs_2 : (List Int), EX all_2 : (List Int),
  “ (1 <= v0) ” &&
  “ (v0 <= 1000000001) ” &&
  “ (1 <= v) ” &&
  “ (v <= v0) ” &&
  “ ((0 : Int) <= k0) ” &&
  “ (k0 <= 200) ” &&
  “ (((@Zlength Int) (pre)) = k0) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (fs_2))) ” &&
  “ (((@Zlength Int) (fs_2)) <= 29) ” &&
  “ (((@Zlength Int) (all_2)) = 256) ” &&
  “ (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs_2)))) (all_2)) = (pre ++ fs_2)) ” &&
  “ (AddFactorsResidual v0 v fs_2) ”
  &&  ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs_2)))))
  ** (int64Array.full primes 256 all_2)
) ∨
(
forall (v0 : Int) (k0 : Int) (pre : (List Int)) (fs : (List Int)) (all : (List Int)) (v : Int) (d : Int) ,
forall (PreH1 : ((d * d) > v)) (PreH2 : (1 <= v0)) (PreH3 : (v0 <= 1000000001)) (PreH4 : (1 <= v)) (PreH5 : (v <= v0)) (PreH6 : (2 <= d)) (PreH7 : (d <= 31624)) (PreH8 : ((0 : Int) <= k0)) (PreH9 : (k0 <= 200)) (PreH10 : (((@Zlength Int) (pre)) = k0)) (PreH11 : ((0 : Int) <= ((@Zlength Int) (fs)))) (PreH12 : (((@Zlength Int) (fs)) <= 29)) (PreH13 : (((@Zlength Int) (all)) = 256)) (PreH14 : (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs)))) (all)) = (pre ++ fs))) (PreH15 : (AddFactorsScan v0 v d fs)) ,
  TT && emp 
|--
  “ (AddFactorsResidual v0 v fs) ”
  &&  emp
)

noncomputable def add_factors_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (v0 : Int) (k0 : Int) (pre : (List Int)) (fs : (List Int)) (all : (List Int)) (v : Int) (d : Int) ,
forall (PreH1 : ((d * d) > v)) (PreH2 : (1 <= v0)) (PreH3 : (v0 <= 1000000001)) (PreH4 : (1 <= v)) (PreH5 : (v <= v0)) (PreH6 : (2 <= d)) (PreH7 : (d <= 31624)) (PreH8 : ((0 : Int) <= k0)) (PreH9 : (k0 <= 200)) (PreH10 : (((@Zlength Int) (pre)) = k0)) (PreH11 : ((0 : Int) <= ((@Zlength Int) (fs)))) (PreH12 : (((@Zlength Int) (fs)) <= 29)) (PreH13 : (((@Zlength Int) (all)) = 256)) (PreH14 : (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs)))) (all)) = (pre ++ fs))) (PreH15 : (AddFactorsScan v0 v d fs)) ,
  (AddFactorsResidual v0 v fs)

noncomputable def add_factors_entail_wit_5_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (v0 : Int) (k0 : Int) (pre : (List Int)) (primes : Int) (nprime : Int) (fs : (List Int)) (all : (List Int)) (v : Int) (d : Int) ,
forall (PreH1 : ((Z.rem v d) ≠ (0 : Int))) (PreH2 : (1 <= v0)) (PreH3 : (v0 <= 1000000001)) (PreH4 : (1 <= v)) (PreH5 : (v <= v0)) (PreH6 : (2 <= d)) (PreH7 : (d <= 31624)) (PreH8 : ((d * d) <= v0)) (PreH9 : ((0 : Int) <= k0)) (PreH10 : (k0 <= 200)) (PreH11 : (((@Zlength Int) (pre)) = k0)) (PreH12 : (1 <= ((@Zlength Int) (fs)))) (PreH13 : (((@Zlength Int) (fs)) <= 30)) (PreH14 : (((@Zlength Int) (all)) = 256)) (PreH15 : (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs)))) (all)) = (pre ++ fs))) (PreH16 : (AddFactorsExtract v0 v d fs)) (PreH17 : (AddFactorsScan v0 v d fs)) ,
  ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs)))))
  ** (int64Array.full primes 256 all)
|--
  EX fs_2 : (List Int), EX all_2 : (List Int),
  “ (1 <= v0) ” &&
  “ (v0 <= 1000000001) ” &&
  “ (1 <= v) ” &&
  “ (v <= v0) ” &&
  “ (2 <= (d + 1)) ” &&
  “ ((d + 1) <= 31624) ” &&
  “ ((0 : Int) <= k0) ” &&
  “ (k0 <= 200) ” &&
  “ (((@Zlength Int) (pre)) = k0) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (fs_2))) ” &&
  “ (((@Zlength Int) (fs_2)) <= 29) ” &&
  “ (((@Zlength Int) (all_2)) = 256) ” &&
  “ (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs_2)))) (all_2)) = (pre ++ fs_2)) ” &&
  “ (AddFactorsScan v0 v (d + 1) fs_2) ”
  &&  ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs_2)))))
  ** (int64Array.full primes 256 all_2)
) ∨
(
forall (v0 : Int) (k0 : Int) (pre : (List Int)) (fs : (List Int)) (all : (List Int)) (v : Int) (d : Int) ,
forall (PreH1 : ((Z.rem v d) ≠ (0 : Int))) (PreH2 : (1 <= v0)) (PreH3 : (v0 <= 1000000001)) (PreH4 : (1 <= v)) (PreH5 : (v <= v0)) (PreH6 : (2 <= d)) (PreH7 : (d <= 31624)) (PreH8 : ((d * d) <= v0)) (PreH9 : ((0 : Int) <= k0)) (PreH10 : (k0 <= 200)) (PreH11 : (((@Zlength Int) (pre)) = k0)) (PreH12 : (1 <= ((@Zlength Int) (fs)))) (PreH13 : (((@Zlength Int) (fs)) <= 30)) (PreH14 : (((@Zlength Int) (all)) = 256)) (PreH15 : (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs)))) (all)) = (pre ++ fs))) (PreH16 : (AddFactorsExtract v0 v d fs)) (PreH17 : (AddFactorsScan v0 v d fs)) ,
  TT && emp 
|--
  “ (AddFactorsScan v0 v (d + 1) fs) ” &&
  “ (((@Zlength Int) (fs)) <= 29) ”
  &&  emp
)

noncomputable def add_factors_entail_wit_5_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (v0 : Int) (k0 : Int) (pre : (List Int)) (fs : (List Int)) (all : (List Int)) (v : Int) (d : Int) ,
forall (PreH1 : ((Z.rem v d) ≠ (0 : Int))) (PreH2 : (1 <= v0)) (PreH3 : (v0 <= 1000000001)) (PreH4 : (1 <= v)) (PreH5 : (v <= v0)) (PreH6 : (2 <= d)) (PreH7 : (d <= 31624)) (PreH8 : ((d * d) <= v0)) (PreH9 : ((0 : Int) <= k0)) (PreH10 : (k0 <= 200)) (PreH11 : (((@Zlength Int) (pre)) = k0)) (PreH12 : (1 <= ((@Zlength Int) (fs)))) (PreH13 : (((@Zlength Int) (fs)) <= 30)) (PreH14 : (((@Zlength Int) (all)) = 256)) (PreH15 : (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs)))) (all)) = (pre ++ fs))) (PreH16 : (AddFactorsExtract v0 v d fs)) (PreH17 : (AddFactorsScan v0 v d fs)) ,
  (AddFactorsScan v0 v (d + 1) fs)

noncomputable def add_factors_entail_wit_5_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (v0 : Int) (k0 : Int) (pre : (List Int)) (fs : (List Int)) (all : (List Int)) (v : Int) (d : Int) ,
forall (PreH1 : ((Z.rem v d) ≠ (0 : Int))) (PreH2 : (1 <= v0)) (PreH3 : (v0 <= 1000000001)) (PreH4 : (1 <= v)) (PreH5 : (v <= v0)) (PreH6 : (2 <= d)) (PreH7 : (d <= 31624)) (PreH8 : ((d * d) <= v0)) (PreH9 : ((0 : Int) <= k0)) (PreH10 : (k0 <= 200)) (PreH11 : (((@Zlength Int) (pre)) = k0)) (PreH12 : (1 <= ((@Zlength Int) (fs)))) (PreH13 : (((@Zlength Int) (fs)) <= 30)) (PreH14 : (((@Zlength Int) (all)) = 256)) (PreH15 : (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs)))) (all)) = (pre ++ fs))) (PreH16 : (AddFactorsExtract v0 v d fs)) (PreH17 : (AddFactorsScan v0 v d fs)) ,
  (((@Zlength Int) (fs)) <= 29)

noncomputable def add_factors_entail_wit_5_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (v0 : Int) (k0 : Int) (pre : (List Int)) (primes : Int) (nprime : Int) (fs : (List Int)) (all : (List Int)) (v : Int) (d : Int) ,
forall (PreH1 : ((Z.rem v d) ≠ (0 : Int))) (PreH2 : ((d * d) <= v)) (PreH3 : (1 <= v0)) (PreH4 : (v0 <= 1000000001)) (PreH5 : (1 <= v)) (PreH6 : (v <= v0)) (PreH7 : (2 <= d)) (PreH8 : (d <= 31624)) (PreH9 : ((0 : Int) <= k0)) (PreH10 : (k0 <= 200)) (PreH11 : (((@Zlength Int) (pre)) = k0)) (PreH12 : ((0 : Int) <= ((@Zlength Int) (fs)))) (PreH13 : (((@Zlength Int) (fs)) <= 29)) (PreH14 : (((@Zlength Int) (all)) = 256)) (PreH15 : (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs)))) (all)) = (pre ++ fs))) (PreH16 : (AddFactorsScan v0 v d fs)) ,
  ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs)))))
  ** (int64Array.full primes 256 all)
|--
  EX fs_2 : (List Int), EX all_2 : (List Int),
  “ (1 <= v0) ” &&
  “ (v0 <= 1000000001) ” &&
  “ (1 <= v) ” &&
  “ (v <= v0) ” &&
  “ (2 <= (d + 1)) ” &&
  “ ((d + 1) <= 31624) ” &&
  “ ((0 : Int) <= k0) ” &&
  “ (k0 <= 200) ” &&
  “ (((@Zlength Int) (pre)) = k0) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (fs_2))) ” &&
  “ (((@Zlength Int) (fs_2)) <= 29) ” &&
  “ (((@Zlength Int) (all_2)) = 256) ” &&
  “ (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs_2)))) (all_2)) = (pre ++ fs_2)) ” &&
  “ (AddFactorsScan v0 v (d + 1) fs_2) ”
  &&  ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs_2)))))
  ** (int64Array.full primes 256 all_2)
) ∨
(
forall (v0 : Int) (k0 : Int) (pre : (List Int)) (fs : (List Int)) (all : (List Int)) (v : Int) (d : Int) ,
forall (PreH1 : ((Z.rem v d) ≠ (0 : Int))) (PreH2 : ((d * d) <= v)) (PreH3 : (1 <= v0)) (PreH4 : (v0 <= 1000000001)) (PreH5 : (1 <= v)) (PreH6 : (v <= v0)) (PreH7 : (2 <= d)) (PreH8 : (d <= 31624)) (PreH9 : ((0 : Int) <= k0)) (PreH10 : (k0 <= 200)) (PreH11 : (((@Zlength Int) (pre)) = k0)) (PreH12 : ((0 : Int) <= ((@Zlength Int) (fs)))) (PreH13 : (((@Zlength Int) (fs)) <= 29)) (PreH14 : (((@Zlength Int) (all)) = 256)) (PreH15 : (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs)))) (all)) = (pre ++ fs))) (PreH16 : (AddFactorsScan v0 v d fs)) ,
  TT && emp 
|--
  “ (AddFactorsScan v0 v (d + 1) fs) ”
  &&  emp
)

noncomputable def add_factors_entail_wit_5_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (v0 : Int) (k0 : Int) (pre : (List Int)) (fs : (List Int)) (all : (List Int)) (v : Int) (d : Int) ,
forall (PreH1 : ((Z.rem v d) ≠ (0 : Int))) (PreH2 : ((d * d) <= v)) (PreH3 : (1 <= v0)) (PreH4 : (v0 <= 1000000001)) (PreH5 : (1 <= v)) (PreH6 : (v <= v0)) (PreH7 : (2 <= d)) (PreH8 : (d <= 31624)) (PreH9 : ((0 : Int) <= k0)) (PreH10 : (k0 <= 200)) (PreH11 : (((@Zlength Int) (pre)) = k0)) (PreH12 : ((0 : Int) <= ((@Zlength Int) (fs)))) (PreH13 : (((@Zlength Int) (fs)) <= 29)) (PreH14 : (((@Zlength Int) (all)) = 256)) (PreH15 : (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs)))) (all)) = (pre ++ fs))) (PreH16 : (AddFactorsScan v0 v d fs)) ,
  (AddFactorsScan v0 v (d + 1) fs)

noncomputable def add_factors_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (v0 : Int) (k0 : Int) (pre : (List Int)) (primes : Int) (nprime : Int) (fs : (List Int)) (all : (List Int)) (v : Int) ,
forall (PreH1 : (v > 1)) (PreH2 : (1 <= v0)) (PreH3 : (v0 <= 1000000001)) (PreH4 : (1 <= v)) (PreH5 : (v <= v0)) (PreH6 : ((0 : Int) <= k0)) (PreH7 : (k0 <= 200)) (PreH8 : (((@Zlength Int) (pre)) = k0)) (PreH9 : ((0 : Int) <= ((@Zlength Int) (fs)))) (PreH10 : (((@Zlength Int) (fs)) <= 29)) (PreH11 : (((@Zlength Int) (all)) = 256)) (PreH12 : (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs)))) (all)) = (pre ++ fs))) (PreH13 : (AddFactorsResidual v0 v fs)) ,
  ((nprime) # Int |-> (((k0 + ((@Zlength Int) (fs))) + 1)))
  ** (int64Array.seg primes (0 : Int) ((k0 + ((@Zlength Int) (fs))) + 1) ((@sublist Int) ((0 : Int)) (((k0 + ((@Zlength Int) (fs))) + 1)) (((@replace_Znth Int) ((k0 + ((@Zlength Int) (fs)))) (v) (all)))))
  ** (int64Array.seg_shape primes ((k0 + ((@Zlength Int) (fs))) + 1) 256)
|--
  EX fs_2 : (List Int),
  “ (AddFactorsResult v0 fs_2) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (fs_2))) ” &&
  “ (((@Zlength Int) (fs_2)) <= 30) ”
  &&  ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs_2)))))
  ** (int64Array.seg primes (0 : Int) (k0 + ((@Zlength Int) (fs_2))) (pre ++ fs_2))
  ** (int64Array.seg_shape primes (k0 + ((@Zlength Int) (fs_2))) 256)
) ∨
(
forall (v0 : Int) (k0 : Int) (pre : (List Int)) (primes : Int) (fs : (List Int)) (all : (List Int)) (v : Int) ,
forall (PreH1 : (v > 1)) (PreH2 : (1 <= v0)) (PreH3 : (v0 <= 1000000001)) (PreH4 : (1 <= v)) (PreH5 : (v <= v0)) (PreH6 : ((0 : Int) <= k0)) (PreH7 : (k0 <= 200)) (PreH8 : (((@Zlength Int) (pre)) = k0)) (PreH9 : ((0 : Int) <= ((@Zlength Int) (fs)))) (PreH10 : (((@Zlength Int) (fs)) <= 29)) (PreH11 : (((@Zlength Int) (all)) = 256)) (PreH12 : (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs)))) (all)) = (pre ++ fs))) (PreH13 : (AddFactorsResidual v0 v fs)) ,
  (int64Array.seg primes (0 : Int) ((k0 + ((@Zlength Int) (fs))) + 1) ((@sublist Int) ((0 : Int)) (((k0 + ((@Zlength Int) (fs))) + 1)) (((@replace_Znth Int) ((k0 + ((@Zlength Int) (fs)))) (v) (all)))))
  ** (int64Array.seg_shape primes ((k0 + ((@Zlength Int) (fs))) + 1) 256)
|--
  EX fs_2 : (List Int),
  “ (((k0 + ((@Zlength Int) (fs))) + 1) = (k0 + ((@Zlength Int) (fs_2)))) ” &&
  “ (AddFactorsResult v0 fs_2) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (fs_2))) ” &&
  “ (((@Zlength Int) (fs_2)) <= 30) ”
  &&  (int64Array.seg primes (0 : Int) (k0 + ((@Zlength Int) (fs_2))) (pre ++ fs_2))
  ** (int64Array.seg_shape primes (k0 + ((@Zlength Int) (fs_2))) 256)
)

noncomputable def add_factors_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (v0 : Int) (k0 : Int) (pre : (List Int)) (primes : Int) (nprime : Int) (fs : (List Int)) (all : (List Int)) (v : Int) ,
forall (PreH1 : (v <= 1)) (PreH2 : (1 <= v0)) (PreH3 : (v0 <= 1000000001)) (PreH4 : (1 <= v)) (PreH5 : (v <= v0)) (PreH6 : ((0 : Int) <= k0)) (PreH7 : (k0 <= 200)) (PreH8 : (((@Zlength Int) (pre)) = k0)) (PreH9 : ((0 : Int) <= ((@Zlength Int) (fs)))) (PreH10 : (((@Zlength Int) (fs)) <= 29)) (PreH11 : (((@Zlength Int) (all)) = 256)) (PreH12 : (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs)))) (all)) = (pre ++ fs))) (PreH13 : (AddFactorsResidual v0 v fs)) ,
  ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs)))))
  ** (int64Array.seg primes (0 : Int) (k0 + ((@Zlength Int) (fs))) ((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs)))) (all)))
  ** (int64Array.seg_shape primes (k0 + ((@Zlength Int) (fs))) 256)
|--
  EX fs_2 : (List Int),
  “ (AddFactorsResult v0 fs_2) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (fs_2))) ” &&
  “ (((@Zlength Int) (fs_2)) <= 30) ”
  &&  ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs_2)))))
  ** (int64Array.seg primes (0 : Int) (k0 + ((@Zlength Int) (fs_2))) (pre ++ fs_2))
  ** (int64Array.seg_shape primes (k0 + ((@Zlength Int) (fs_2))) 256)
) ∨
(
forall (v0 : Int) (k0 : Int) (pre : (List Int)) (primes : Int) (fs : (List Int)) (all : (List Int)) (v : Int) ,
forall (PreH1 : (v <= 1)) (PreH2 : (1 <= v0)) (PreH3 : (v0 <= 1000000001)) (PreH4 : (1 <= v)) (PreH5 : (v <= v0)) (PreH6 : ((0 : Int) <= k0)) (PreH7 : (k0 <= 200)) (PreH8 : (((@Zlength Int) (pre)) = k0)) (PreH9 : ((0 : Int) <= ((@Zlength Int) (fs)))) (PreH10 : (((@Zlength Int) (fs)) <= 29)) (PreH11 : (((@Zlength Int) (all)) = 256)) (PreH12 : (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs)))) (all)) = (pre ++ fs))) (PreH13 : (AddFactorsResidual v0 v fs)) ,
  (int64Array.seg primes (0 : Int) (k0 + ((@Zlength Int) (fs))) ((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs)))) (all)))
  ** (int64Array.seg_shape primes (k0 + ((@Zlength Int) (fs))) 256)
|--
  EX fs_2 : (List Int),
  “ ((k0 + ((@Zlength Int) (fs))) = (k0 + ((@Zlength Int) (fs_2)))) ” &&
  “ (AddFactorsResult v0 fs_2) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (fs_2))) ” &&
  “ (((@Zlength Int) (fs_2)) <= 30) ”
  &&  (int64Array.seg primes (0 : Int) (k0 + ((@Zlength Int) (fs_2))) (pre ++ fs_2))
  ** (int64Array.seg_shape primes (k0 + ((@Zlength Int) (fs_2))) 256)
)

noncomputable def add_factors_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (v0 : Int) (k0 : Int) (pre : (List Int)) (v : Int) (primes : Int) (nprime : Int) ,
forall (PreH1 : (v = v0)) (PreH2 : (1 <= v0)) (PreH3 : (v0 <= 1000000001)) (PreH4 : ((0 : Int) <= k0)) (PreH5 : (k0 <= 200)) (PreH6 : (((@Zlength Int) (pre)) = k0)) ,
  ((nprime) # Int |-> (k0))
  ** (int64Array.seg primes (0 : Int) k0 pre)
  ** (int64Array.seg_shape primes k0 256)
|--
  “ ((0 : Int) <= k0) ” &&
  “ (k0 <= 200) ” &&
  “ (((@Zlength Int) (pre)) = k0) ” &&
  “ (v = v0) ” &&
  “ (1 <= v0) ” &&
  “ (v0 <= 1000000001) ” &&
  “ ((0 : Int) <= k0) ” &&
  “ (k0 <= 200) ” &&
  “ (((@Zlength Int) (pre)) = k0) ”
  &&  (int64Array.seg primes (0 : Int) k0 pre)
  ** (int64Array.seg_shape primes k0 256)
  ** ((nprime) # Int |-> (k0))

noncomputable def add_factors_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (v0 : Int) (k0 : Int) (pre : (List Int)) (primes : Int) (nprime : Int) (fs : (List Int)) (all : (List Int)) (v : Int) (d : Int) ,
forall (PreH1 : ((Z.rem v d) = (0 : Int))) (PreH2 : ((d * d) <= v)) (PreH3 : (1 <= v0)) (PreH4 : (v0 <= 1000000001)) (PreH5 : (1 <= v)) (PreH6 : (v <= v0)) (PreH7 : (2 <= d)) (PreH8 : (d <= 31624)) (PreH9 : ((0 : Int) <= k0)) (PreH10 : (k0 <= 200)) (PreH11 : (((@Zlength Int) (pre)) = k0)) (PreH12 : ((0 : Int) <= ((@Zlength Int) (fs)))) (PreH13 : (((@Zlength Int) (fs)) <= 29)) (PreH14 : (((@Zlength Int) (all)) = 256)) (PreH15 : (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs)))) (all)) = (pre ++ fs))) (PreH16 : (AddFactorsScan v0 v d fs)) ,
  ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs)))))
  ** (int64Array.full primes 256 all)
|--
  “ ((Z.rem v d) = (0 : Int)) ” &&
  “ ((d * d) <= v) ” &&
  “ (1 <= v0) ” &&
  “ (v0 <= 1000000001) ” &&
  “ (1 <= v) ” &&
  “ (v <= v0) ” &&
  “ (2 <= d) ” &&
  “ (d <= 31624) ” &&
  “ ((0 : Int) <= k0) ” &&
  “ (k0 <= 200) ” &&
  “ (((@Zlength Int) (pre)) = k0) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (fs))) ” &&
  “ (((@Zlength Int) (fs)) <= 29) ” &&
  “ (((@Zlength Int) (all)) = 256) ” &&
  “ (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs)))) (all)) = (pre ++ fs)) ” &&
  “ (AddFactorsScan v0 v d fs) ”
  &&  (((primes + ((k0 + ((@Zlength Int) (fs))) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i primes (k0 + ((@Zlength Int) (fs))) (0 : Int) 256 all)
  ** ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs)))))

noncomputable def add_factors_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (v0 : Int) (k0 : Int) (pre : (List Int)) (primes : Int) (nprime : Int) (fs : (List Int)) (all : (List Int)) (v : Int) ,
forall (PreH1 : (v > 1)) (PreH2 : (1 <= v0)) (PreH3 : (v0 <= 1000000001)) (PreH4 : (1 <= v)) (PreH5 : (v <= v0)) (PreH6 : ((0 : Int) <= k0)) (PreH7 : (k0 <= 200)) (PreH8 : (((@Zlength Int) (pre)) = k0)) (PreH9 : ((0 : Int) <= ((@Zlength Int) (fs)))) (PreH10 : (((@Zlength Int) (fs)) <= 29)) (PreH11 : (((@Zlength Int) (all)) = 256)) (PreH12 : (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs)))) (all)) = (pre ++ fs))) (PreH13 : (AddFactorsResidual v0 v fs)) ,
  ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs)))))
  ** (int64Array.full primes 256 all)
|--
  “ (v > 1) ” &&
  “ (1 <= v0) ” &&
  “ (v0 <= 1000000001) ” &&
  “ (1 <= v) ” &&
  “ (v <= v0) ” &&
  “ ((0 : Int) <= k0) ” &&
  “ (k0 <= 200) ” &&
  “ (((@Zlength Int) (pre)) = k0) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (fs))) ” &&
  “ (((@Zlength Int) (fs)) <= 29) ” &&
  “ (((@Zlength Int) (all)) = 256) ” &&
  “ (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs)))) (all)) = (pre ++ fs)) ” &&
  “ (AddFactorsResidual v0 v fs) ”
  &&  (((primes + ((k0 + ((@Zlength Int) (fs))) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i primes (k0 + ((@Zlength Int) (fs))) (0 : Int) 256 all)
  ** ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs)))))

noncomputable def add_factors_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (v0 : Int) (k0 : Int) (pre : (List Int)) (primes : Int) (nprime : Int) (fs : (List Int)) (all : (List Int)) (v : Int) ,
forall (PreH1 : (v <= 1)) (PreH2 : (1 <= v0)) (PreH3 : (v0 <= 1000000001)) (PreH4 : (1 <= v)) (PreH5 : (v <= v0)) (PreH6 : ((0 : Int) <= k0)) (PreH7 : (k0 <= 200)) (PreH8 : (((@Zlength Int) (pre)) = k0)) (PreH9 : ((0 : Int) <= ((@Zlength Int) (fs)))) (PreH10 : (((@Zlength Int) (fs)) <= 29)) (PreH11 : (((@Zlength Int) (all)) = 256)) (PreH12 : (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs)))) (all)) = (pre ++ fs))) (PreH13 : (AddFactorsResidual v0 v fs)) ,
  ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs)))))
  ** (int64Array.full primes 256 all)
|--
  “ ((0 : Int) <= (k0 + ((@Zlength Int) (fs)))) ” &&
  “ ((k0 + ((@Zlength Int) (fs))) <= 256) ” &&
  “ (((@Zlength Int) (all)) = 256) ” &&
  “ (v <= 1) ” &&
  “ (1 <= v0) ” &&
  “ (v0 <= 1000000001) ” &&
  “ (1 <= v) ” &&
  “ (v <= v0) ” &&
  “ ((0 : Int) <= k0) ” &&
  “ (k0 <= 200) ” &&
  “ (((@Zlength Int) (pre)) = k0) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (fs))) ” &&
  “ (((@Zlength Int) (fs)) <= 29) ” &&
  “ (((@Zlength Int) (all)) = 256) ” &&
  “ (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs)))) (all)) = (pre ++ fs)) ” &&
  “ (AddFactorsResidual v0 v fs) ”
  &&  ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs)))))
  ** (int64Array.full primes 256 all)

noncomputable def add_factors_partial_solve_wit_5_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (v0 : Int) (k0 : Int) (pre : (List Int)) (primes : Int) (nprime : Int) (fs : (List Int)) (all : (List Int)) (v : Int) ,
forall (PreH1 : (v > 1)) (PreH2 : (1 <= v0)) (PreH3 : (v0 <= 1000000001)) (PreH4 : (1 <= v)) (PreH5 : (v <= v0)) (PreH6 : ((0 : Int) <= k0)) (PreH7 : (k0 <= 200)) (PreH8 : (((@Zlength Int) (pre)) = k0)) (PreH9 : ((0 : Int) <= ((@Zlength Int) (fs)))) (PreH10 : (((@Zlength Int) (fs)) <= 29)) (PreH11 : (((@Zlength Int) (all)) = 256)) (PreH12 : (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs)))) (all)) = (pre ++ fs))) (PreH13 : (AddFactorsResidual v0 v fs)) ,
  (int64Array.full primes 256 ((@replace_Znth Int) ((k0 + ((@Zlength Int) (fs)))) (v) (all)))
  ** ((( &( "primes" ) )) # Ptr |-> (primes))
  ** ((( &( "nprime" ) )) # Ptr |-> (nprime))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((nprime) # Int |-> (((k0 + ((@Zlength Int) (fs))) + 1)))
|--
  “ (((@Zlength Int) (((@replace_Znth Int) ((k0 + ((@Zlength Int) (fs)))) (v) (all)))) = 256) ”
) ∨
(
forall (v0 : Int) (k0 : Int) (pre : (List Int)) (primes : Int) (nprime : Int) (fs : (List Int)) (all : (List Int)) (v : Int) ,
forall (PreH1 : (v <= 9223372036854775807)) (PreH2 : (v >= (-9223372036854775808))) (PreH3 : (((k0 + ((@Zlength Int) (fs))) + 1) <= INT_MAX)) (PreH4 : (((k0 + ((@Zlength Int) (fs))) + 1) >= INT_MIN)) (PreH5 : (v > 1)) (PreH6 : (1 <= v0)) (PreH7 : (v0 <= 1000000001)) (PreH8 : (1 <= v)) (PreH9 : (v <= v0)) (PreH10 : ((0 : Int) <= k0)) (PreH11 : (k0 <= 200)) (PreH12 : (((@Zlength Int) (pre)) = k0)) (PreH13 : ((0 : Int) <= ((@Zlength Int) (fs)))) (PreH14 : (((@Zlength Int) (fs)) <= 29)) (PreH15 : (((@Zlength Int) (all)) = 256)) (PreH16 : (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs)))) (all)) = (pre ++ fs))) (PreH17 : (AddFactorsResidual v0 v fs)) ,
  (int64Array.full primes 256 ((@replace_Znth Int) ((k0 + ((@Zlength Int) (fs)))) (v) (all)))
  ** ((( &( "primes" ) )) # Ptr |-> (primes))
  ** ((( &( "nprime" ) )) # Ptr |-> (nprime))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((nprime) # Int |-> (((k0 + ((@Zlength Int) (fs))) + 1)))
|--
  “ (((@Zlength Int) (((@replace_Znth Int) ((k0 + ((@Zlength Int) (fs)))) (v) (all)))) = 256) ”
)

noncomputable def add_factors_partial_solve_wit_5_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (v0 : Int) (k0 : Int) (pre : (List Int)) (primes : Int) (nprime : Int) (fs : (List Int)) (all : (List Int)) (v : Int) ,
forall (PreH1 : (v <= 9223372036854775807)) (PreH2 : (v >= (-9223372036854775808))) (PreH3 : (((k0 + ((@Zlength Int) (fs))) + 1) <= INT_MAX)) (PreH4 : (((k0 + ((@Zlength Int) (fs))) + 1) >= INT_MIN)) (PreH5 : (v > 1)) (PreH6 : (1 <= v0)) (PreH7 : (v0 <= 1000000001)) (PreH8 : (1 <= v)) (PreH9 : (v <= v0)) (PreH10 : ((0 : Int) <= k0)) (PreH11 : (k0 <= 200)) (PreH12 : (((@Zlength Int) (pre)) = k0)) (PreH13 : ((0 : Int) <= ((@Zlength Int) (fs)))) (PreH14 : (((@Zlength Int) (fs)) <= 29)) (PreH15 : (((@Zlength Int) (all)) = 256)) (PreH16 : (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs)))) (all)) = (pre ++ fs))) (PreH17 : (AddFactorsResidual v0 v fs)) ,
  (int64Array.full primes 256 ((@replace_Znth Int) ((k0 + ((@Zlength Int) (fs)))) (v) (all)))
  ** ((( &( "primes" ) )) # Ptr |-> (primes))
  ** ((( &( "nprime" ) )) # Ptr |-> (nprime))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((nprime) # Int |-> (((k0 + ((@Zlength Int) (fs))) + 1)))
|--
  “ (((@Zlength Int) (((@replace_Znth Int) ((k0 + ((@Zlength Int) (fs)))) (v) (all)))) = 256) ”

noncomputable def add_factors_partial_solve_wit_5_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (v0 : Int) (k0 : Int) (pre : (List Int)) (primes : Int) (nprime : Int) (fs : (List Int)) (all : (List Int)) (v : Int) ,
forall (PreH1 : (v > 1)) (PreH2 : (1 <= v0)) (PreH3 : (v0 <= 1000000001)) (PreH4 : (1 <= v)) (PreH5 : (v <= v0)) (PreH6 : ((0 : Int) <= k0)) (PreH7 : (k0 <= 200)) (PreH8 : (((@Zlength Int) (pre)) = k0)) (PreH9 : ((0 : Int) <= ((@Zlength Int) (fs)))) (PreH10 : (((@Zlength Int) (fs)) <= 29)) (PreH11 : (((@Zlength Int) (all)) = 256)) (PreH12 : (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs)))) (all)) = (pre ++ fs))) (PreH13 : (AddFactorsResidual v0 v fs)) ,
  (int64Array.full primes 256 ((@replace_Znth Int) ((k0 + ((@Zlength Int) (fs)))) (v) (all)))
  ** ((nprime) # Int |-> (((k0 + ((@Zlength Int) (fs))) + 1)))
|--
  “ ((0 : Int) <= ((k0 + ((@Zlength Int) (fs))) + 1)) ” &&
  “ (((k0 + ((@Zlength Int) (fs))) + 1) <= 256) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) ((k0 + ((@Zlength Int) (fs)))) (v) (all)))) = 256) ” &&
  “ (v > 1) ” &&
  “ (1 <= v0) ” &&
  “ (v0 <= 1000000001) ” &&
  “ (1 <= v) ” &&
  “ (v <= v0) ” &&
  “ ((0 : Int) <= k0) ” &&
  “ (k0 <= 200) ” &&
  “ (((@Zlength Int) (pre)) = k0) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (fs))) ” &&
  “ (((@Zlength Int) (fs)) <= 29) ” &&
  “ (((@Zlength Int) (all)) = 256) ” &&
  “ (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs)))) (all)) = (pre ++ fs)) ” &&
  “ (AddFactorsResidual v0 v fs) ”
  &&  ((nprime) # Int |-> (((k0 + ((@Zlength Int) (fs))) + 1)))
  ** (int64Array.full primes 256 ((@replace_Znth Int) ((k0 + ((@Zlength Int) (fs)))) (v) (all)))

noncomputable def add_factors_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  add_factors_partial_solve_wit_5_pure (programVariables := programVariables) -> add_factors_partial_solve_wit_5_aux (programVariables := programVariables)

noncomputable def add_factors_which_implies_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (k0 : Int) (pre : (List Int)) (primes : Int) ,
forall (PreH1 : ((0 : Int) <= k0)) (PreH2 : (k0 <= 200)) (PreH3 : (((@Zlength Int) (pre)) = k0)) ,
  (int64Array.seg primes (0 : Int) k0 pre)
  ** (int64Array.seg_shape primes k0 256)
|--
  EX all : (List Int),
  “ (((@Zlength Int) (all)) = 256) ” &&
  “ (((@sublist Int) ((0 : Int)) (k0) (all)) = pre) ”
  &&  (int64Array.full primes 256 all)
) ∨
(
forall (k0 : Int) (pre : (List Int)) (primes : Int) ,
forall (PreH1 : ((0 : Int) <= k0)) (PreH2 : (k0 <= 200)) (PreH3 : (((@Zlength Int) (pre)) = k0)) ,
  (int64Array.seg primes (0 : Int) k0 pre)
  ** (int64Array.seg_shape primes k0 256)
|--
  EX all : (List Int),
  “ (((@Zlength Int) (all)) = 256) ” &&
  “ (((@sublist Int) ((0 : Int)) (k0) (all)) = pre) ”
  &&  (int64Array.full primes 256 all)
)

noncomputable def add_factors_which_implies_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (all : (List Int)) (m : Int) (nprime : Int) (primes : Int) ,
forall (PreH1 : ((0 : Int) <= m)) (PreH2 : (m <= 256)) (PreH3 : (((@Zlength Int) (all)) = 256)) ,
  ((nprime) # Int |-> (m))
  ** (int64Array.full primes 256 all)
|--
  ((nprime) # Int |-> (m))
  ** (int64Array.seg primes (0 : Int) m ((@sublist Int) ((0 : Int)) (m) (all)))
  ** (int64Array.seg_shape primes m 256)
) ∨
(
forall (all : (List Int)) (m : Int) (primes : Int) ,
forall (PreH1 : ((0 : Int) <= m)) (PreH2 : (m <= 256)) (PreH3 : (((@Zlength Int) (all)) = 256)) ,
  (int64Array.full primes 256 all)
|--
  (int64Array.seg primes (0 : Int) m ((@sublist Int) ((0 : Int)) (m) (all)))
  ** (int64Array.seg_shape primes m 256)
)

noncomputable def add_factors_which_implies_wit_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (all : (List Int)) (m : Int) (primes : Int) ,
forall (PreH1 : ((0 : Int) <= m)) (PreH2 : (m <= 256)) (PreH3 : (((@Zlength Int) (all)) = 256)) ,
  (int64Array.full primes 256 all)
|--
  (int64Array.seg primes (0 : Int) m ((@sublist Int) ((0 : Int)) (m) (all)))
  ** (int64Array.seg_shape primes m 256)

noncomputable def cost_for_prime_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : ((0 : Int) <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((2 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH9 : (2 <= p)) ,
  ((( &( "after" ) )) # Int64 |->_)
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> ((Z.shiftl 1 62)))
  ** ((( &( "cutFresh" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "keep" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** (intArray.full arr n values)
|--
  “ ((Z.shiftl 1 62) <= ((Z.pow (2) (63)) - 1)) ” &&
  “ ((-(Z.pow (2) (63))) <= (Z.shiftl 1 62)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (62 <= 63) ” &&
  “ ((0 : Int) <= 62) ”

noncomputable def cost_for_prime_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : ((0 : Int) <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((2 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH9 : (2 <= p)) ,
  ((( &( "after" ) )) # Int64 |->_)
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> ((Z.shiftl 1 62)))
  ** ((( &( "cutFresh" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "keep" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** (intArray.full arr n values)
|--
  “ (1 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 1) ”

noncomputable def cost_for_prime_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : ((0 : Int) <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((2 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH9 : (2 <= p)) ,
  ((( &( "after" ) )) # Int64 |->_)
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> ((Z.shiftl 1 62)))
  ** ((( &( "cutFresh" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "keep" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** (intArray.full arr n values)
|--
  “ (62 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 62) ”

noncomputable def cost_for_prime_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : ((0 : Int) <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((2 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH9 : (2 <= p)) ,
  ((( &( "cutAfterKeep" ) )) # Int64 |->_)
  ** ((( &( "cutFresh" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "keep" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** (intArray.full arr n values)
|--
  “ ((Z.shiftl 1 62) <= ((Z.pow (2) (63)) - 1)) ” &&
  “ ((-(Z.pow (2) (63))) <= (Z.shiftl 1 62)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (62 <= 63) ” &&
  “ ((0 : Int) <= 62) ”

noncomputable def cost_for_prime_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : ((0 : Int) <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((2 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH9 : (2 <= p)) ,
  ((( &( "cutAfterKeep" ) )) # Int64 |->_)
  ** ((( &( "cutFresh" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "keep" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** (intArray.full arr n values)
|--
  “ (1 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 1) ”

noncomputable def cost_for_prime_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : ((0 : Int) <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((2 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH9 : (2 <= p)) ,
  ((( &( "cutAfterKeep" ) )) # Int64 |->_)
  ** ((( &( "cutFresh" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "keep" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** (intArray.full arr n values)
|--
  “ (62 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 62) ”

noncomputable def cost_for_prime_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : ((0 : Int) <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((2 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH9 : (2 <= p)) ,
  ((( &( "cutFresh" ) )) # Int64 |->_)
  ** ((( &( "keep" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** (intArray.full arr n values)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def cost_for_prime_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : ((0 : Int) <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((2 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH9 : (2 <= p)) ,
  ((( &( "keep" ) )) # Int64 |->_)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** (intArray.full arr n values)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def cost_for_prime_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : ((0 : Int) <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((2 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH9 : (2 <= p)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "after" ) )) # Int64 |-> ((Z.shiftl 1 62)))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> ((Z.shiftl 1 62)))
  ** ((( &( "cutFresh" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "keep" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** (intArray.full arr n values)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def cost_for_prime_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= keep)) (PreH14 : (keep <= 4611686018427387904)) (PreH15 : ((0 : Int) <= cutFresh)) (PreH16 : (cutFresh <= 4611686018427387904)) (PreH17 : ((0 : Int) <= cutAfterKeep)) (PreH18 : (cutAfterKeep <= 4611686018427387904)) (PreH19 : ((0 : Int) <= after)) (PreH20 : (after <= 4611686018427387904)) (PreH21 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "cost" ) )) # Int64 |->_)
  ** (intArray.full arr n values)
  ** ((( &( "v" ) )) # Int64 |-> ((Znth i values (0 : Int))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
|--
  “ (((Znth i values (0 : Int)) ≠ (-9223372036854775808)) ∨ (p ≠ (-1))) ” &&
  “ (p ≠ (0 : Int)) ”

noncomputable def cost_for_prime_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= keep)) (PreH14 : (keep <= 4611686018427387904)) (PreH15 : ((0 : Int) <= cutFresh)) (PreH16 : (cutFresh <= 4611686018427387904)) (PreH17 : ((0 : Int) <= cutAfterKeep)) (PreH18 : (cutAfterKeep <= 4611686018427387904)) (PreH19 : ((0 : Int) <= after)) (PreH20 : (after <= 4611686018427387904)) (PreH21 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "cost" ) )) # Int64 |->_)
  ** (intArray.full arr n values)
  ** ((( &( "v" ) )) # Int64 |-> ((Znth i values (0 : Int))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def cost_for_prime_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((Z.rem (Znth i values (0 : Int)) p) = (0 : Int))) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= keep)) (PreH15 : (keep <= 4611686018427387904)) (PreH16 : ((0 : Int) <= cutFresh)) (PreH17 : (cutFresh <= 4611686018427387904)) (PreH18 : ((0 : Int) <= cutAfterKeep)) (PreH19 : (cutAfterKeep <= 4611686018427387904)) (PreH20 : ((0 : Int) <= after)) (PreH21 : (after <= 4611686018427387904)) (PreH22 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "cost" ) )) # Int64 |->_)
  ** (intArray.full arr n values)
  ** ((( &( "v" ) )) # Int64 |-> ((Znth i values (0 : Int))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def cost_for_prime_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((Z.rem (Znth i values (0 : Int)) p) ≠ (0 : Int))) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= keep)) (PreH15 : (keep <= 4611686018427387904)) (PreH16 : ((0 : Int) <= cutFresh)) (PreH17 : (cutFresh <= 4611686018427387904)) (PreH18 : ((0 : Int) <= cutAfterKeep)) (PreH19 : (cutAfterKeep <= 4611686018427387904)) (PreH20 : ((0 : Int) <= after)) (PreH21 : (after <= 4611686018427387904)) (PreH22 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "cost" ) )) # Int64 |->_)
  ** (intArray.full arr n values)
  ** ((( &( "v" ) )) # Int64 |-> ((Znth i values (0 : Int))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
|--
  “ ((((Znth i values (0 : Int)) - 1) ≠ (-9223372036854775808)) ∨ (p ≠ (-1))) ” &&
  “ (p ≠ (0 : Int)) ”

noncomputable def cost_for_prime_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((Z.rem (Znth i values (0 : Int)) p) ≠ (0 : Int))) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= keep)) (PreH15 : (keep <= 4611686018427387904)) (PreH16 : ((0 : Int) <= cutFresh)) (PreH17 : (cutFresh <= 4611686018427387904)) (PreH18 : ((0 : Int) <= cutAfterKeep)) (PreH19 : (cutAfterKeep <= 4611686018427387904)) (PreH20 : ((0 : Int) <= after)) (PreH21 : (after <= 4611686018427387904)) (PreH22 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "cost" ) )) # Int64 |->_)
  ** (intArray.full arr n values)
  ** ((( &( "v" ) )) # Int64 |-> ((Znth i values (0 : Int))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
|--
  “ (((Znth i values (0 : Int)) - 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth i values (0 : Int)) - 1)) ”

noncomputable def cost_for_prime_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((Z.rem (Znth i values (0 : Int)) p) ≠ (0 : Int))) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= keep)) (PreH15 : (keep <= 4611686018427387904)) (PreH16 : ((0 : Int) <= cutFresh)) (PreH17 : (cutFresh <= 4611686018427387904)) (PreH18 : ((0 : Int) <= cutAfterKeep)) (PreH19 : (cutAfterKeep <= 4611686018427387904)) (PreH20 : ((0 : Int) <= after)) (PreH21 : (after <= 4611686018427387904)) (PreH22 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "cost" ) )) # Int64 |->_)
  ** (intArray.full arr n values)
  ** ((( &( "v" ) )) # Int64 |-> ((Znth i values (0 : Int))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cost_for_prime_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((Z.rem (Znth i values (0 : Int)) p) ≠ (0 : Int))) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= keep)) (PreH15 : (keep <= 4611686018427387904)) (PreH16 : ((0 : Int) <= cutFresh)) (PreH17 : (cutFresh <= 4611686018427387904)) (PreH18 : ((0 : Int) <= cutAfterKeep)) (PreH19 : (cutAfterKeep <= 4611686018427387904)) (PreH20 : ((0 : Int) <= after)) (PreH21 : (after <= 4611686018427387904)) (PreH22 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "cost" ) )) # Int64 |->_)
  ** (intArray.full arr n values)
  ** ((( &( "v" ) )) # Int64 |-> ((Znth i values (0 : Int))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def cost_for_prime_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((Z.rem ((Znth i values (0 : Int)) - 1) p) ≠ (0 : Int))) (PreH2 : ((Z.rem (Znth i values (0 : Int)) p) ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= keep)) (PreH16 : (keep <= 4611686018427387904)) (PreH17 : ((0 : Int) <= cutFresh)) (PreH18 : (cutFresh <= 4611686018427387904)) (PreH19 : ((0 : Int) <= cutAfterKeep)) (PreH20 : (cutAfterKeep <= 4611686018427387904)) (PreH21 : ((0 : Int) <= after)) (PreH22 : (after <= 4611686018427387904)) (PreH23 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "cost" ) )) # Int64 |->_)
  ** (intArray.full arr n values)
  ** ((( &( "v" ) )) # Int64 |-> ((Znth i values (0 : Int))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
|--
  “ ((((Znth i values (0 : Int)) + 1) ≠ (-9223372036854775808)) ∨ (p ≠ (-1))) ” &&
  “ (p ≠ (0 : Int)) ”

noncomputable def cost_for_prime_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((Z.rem ((Znth i values (0 : Int)) - 1) p) ≠ (0 : Int))) (PreH2 : ((Z.rem (Znth i values (0 : Int)) p) ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= keep)) (PreH16 : (keep <= 4611686018427387904)) (PreH17 : ((0 : Int) <= cutFresh)) (PreH18 : (cutFresh <= 4611686018427387904)) (PreH19 : ((0 : Int) <= cutAfterKeep)) (PreH20 : (cutAfterKeep <= 4611686018427387904)) (PreH21 : ((0 : Int) <= after)) (PreH22 : (after <= 4611686018427387904)) (PreH23 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "cost" ) )) # Int64 |->_)
  ** (intArray.full arr n values)
  ** ((( &( "v" ) )) # Int64 |-> ((Znth i values (0 : Int))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
|--
  “ (((Znth i values (0 : Int)) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth i values (0 : Int)) + 1)) ”

noncomputable def cost_for_prime_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((Z.rem ((Znth i values (0 : Int)) - 1) p) ≠ (0 : Int))) (PreH2 : ((Z.rem (Znth i values (0 : Int)) p) ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= keep)) (PreH16 : (keep <= 4611686018427387904)) (PreH17 : ((0 : Int) <= cutFresh)) (PreH18 : (cutFresh <= 4611686018427387904)) (PreH19 : ((0 : Int) <= cutAfterKeep)) (PreH20 : (cutAfterKeep <= 4611686018427387904)) (PreH21 : ((0 : Int) <= after)) (PreH22 : (after <= 4611686018427387904)) (PreH23 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "cost" ) )) # Int64 |->_)
  ** (intArray.full arr n values)
  ** ((( &( "v" ) )) # Int64 |-> ((Znth i values (0 : Int))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cost_for_prime_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((Z.rem ((Znth i values (0 : Int)) - 1) p) ≠ (0 : Int))) (PreH2 : ((Z.rem (Znth i values (0 : Int)) p) ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= keep)) (PreH16 : (keep <= 4611686018427387904)) (PreH17 : ((0 : Int) <= cutFresh)) (PreH18 : (cutFresh <= 4611686018427387904)) (PreH19 : ((0 : Int) <= cutAfterKeep)) (PreH20 : (cutAfterKeep <= 4611686018427387904)) (PreH21 : ((0 : Int) <= after)) (PreH22 : (after <= 4611686018427387904)) (PreH23 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "cost" ) )) # Int64 |->_)
  ** (intArray.full arr n values)
  ** ((( &( "v" ) )) # Int64 |-> ((Znth i values (0 : Int))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def cost_for_prime_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((Z.rem ((Znth i values (0 : Int)) + 1) p) ≠ (0 : Int))) (PreH2 : ((Z.rem ((Znth i values (0 : Int)) - 1) p) ≠ (0 : Int))) (PreH3 : ((Z.rem (Znth i values (0 : Int)) p) ≠ (0 : Int))) (PreH4 : (i < n)) (PreH5 : ((0 : Int) <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= keep)) (PreH17 : (keep <= 4611686018427387904)) (PreH18 : ((0 : Int) <= cutFresh)) (PreH19 : (cutFresh <= 4611686018427387904)) (PreH20 : ((0 : Int) <= cutAfterKeep)) (PreH21 : (cutAfterKeep <= 4611686018427387904)) (PreH22 : ((0 : Int) <= after)) (PreH23 : (after <= 4611686018427387904)) (PreH24 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "cost" ) )) # Int64 |->_)
  ** (intArray.full arr n values)
  ** ((( &( "v" ) )) # Int64 |-> ((Znth i values (0 : Int))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
|--
  “ ((Z.shiftl 1 62) <= ((Z.pow (2) (63)) - 1)) ” &&
  “ ((-(Z.pow (2) (63))) <= (Z.shiftl 1 62)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (62 <= 63) ” &&
  “ ((0 : Int) <= 62) ”

noncomputable def cost_for_prime_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((Z.rem ((Znth i values (0 : Int)) + 1) p) ≠ (0 : Int))) (PreH2 : ((Z.rem ((Znth i values (0 : Int)) - 1) p) ≠ (0 : Int))) (PreH3 : ((Z.rem (Znth i values (0 : Int)) p) ≠ (0 : Int))) (PreH4 : (i < n)) (PreH5 : ((0 : Int) <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= keep)) (PreH17 : (keep <= 4611686018427387904)) (PreH18 : ((0 : Int) <= cutFresh)) (PreH19 : (cutFresh <= 4611686018427387904)) (PreH20 : ((0 : Int) <= cutAfterKeep)) (PreH21 : (cutAfterKeep <= 4611686018427387904)) (PreH22 : ((0 : Int) <= after)) (PreH23 : (after <= 4611686018427387904)) (PreH24 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "cost" ) )) # Int64 |->_)
  ** (intArray.full arr n values)
  ** ((( &( "v" ) )) # Int64 |-> ((Znth i values (0 : Int))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
|--
  “ (1 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 1) ”

noncomputable def cost_for_prime_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((Z.rem ((Znth i values (0 : Int)) + 1) p) ≠ (0 : Int))) (PreH2 : ((Z.rem ((Znth i values (0 : Int)) - 1) p) ≠ (0 : Int))) (PreH3 : ((Z.rem (Znth i values (0 : Int)) p) ≠ (0 : Int))) (PreH4 : (i < n)) (PreH5 : ((0 : Int) <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= keep)) (PreH17 : (keep <= 4611686018427387904)) (PreH18 : ((0 : Int) <= cutFresh)) (PreH19 : (cutFresh <= 4611686018427387904)) (PreH20 : ((0 : Int) <= cutAfterKeep)) (PreH21 : (cutAfterKeep <= 4611686018427387904)) (PreH22 : ((0 : Int) <= after)) (PreH23 : (after <= 4611686018427387904)) (PreH24 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "cost" ) )) # Int64 |->_)
  ** (intArray.full arr n values)
  ** ((( &( "v" ) )) # Int64 |-> ((Znth i values (0 : Int))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
|--
  “ (62 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 62) ”

noncomputable def cost_for_prime_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : ((0 : Int) <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH9 : (2 <= p)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (v = (Znth i values (0 : Int)))) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (cost = (ElemCost (b) (p) (v)))) (PreH16 : ((0 : Int) <= cost)) (PreH17 : (cost <= 4611686018427387904)) (PreH18 : ((0 : Int) <= keep)) (PreH19 : (keep <= 4611686018427387904)) (PreH20 : ((0 : Int) <= cutFresh)) (PreH21 : (cutFresh <= 4611686018427387904)) (PreH22 : ((0 : Int) <= cutAfterKeep)) (PreH23 : (cutAfterKeep <= 4611686018427387904)) (PreH24 : ((0 : Int) <= after)) (PreH25 : (after <= 4611686018427387904)) (PreH26 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "nkeep" ) )) # Int64 |->_)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ ((Z.shiftl 1 62) <= ((Z.pow (2) (63)) - 1)) ” &&
  “ ((-(Z.pow (2) (63))) <= (Z.shiftl 1 62)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (62 <= 63) ” &&
  “ ((0 : Int) <= 62) ”

noncomputable def cost_for_prime_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : ((0 : Int) <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH9 : (2 <= p)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (v = (Znth i values (0 : Int)))) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (cost = (ElemCost (b) (p) (v)))) (PreH16 : ((0 : Int) <= cost)) (PreH17 : (cost <= 4611686018427387904)) (PreH18 : ((0 : Int) <= keep)) (PreH19 : (keep <= 4611686018427387904)) (PreH20 : ((0 : Int) <= cutFresh)) (PreH21 : (cutFresh <= 4611686018427387904)) (PreH22 : ((0 : Int) <= cutAfterKeep)) (PreH23 : (cutAfterKeep <= 4611686018427387904)) (PreH24 : ((0 : Int) <= after)) (PreH25 : (after <= 4611686018427387904)) (PreH26 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "nkeep" ) )) # Int64 |->_)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ (1 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 1) ”

noncomputable def cost_for_prime_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : ((0 : Int) <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH9 : (2 <= p)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (v = (Znth i values (0 : Int)))) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (cost = (ElemCost (b) (p) (v)))) (PreH16 : ((0 : Int) <= cost)) (PreH17 : (cost <= 4611686018427387904)) (PreH18 : ((0 : Int) <= keep)) (PreH19 : (keep <= 4611686018427387904)) (PreH20 : ((0 : Int) <= cutFresh)) (PreH21 : (cutFresh <= 4611686018427387904)) (PreH22 : ((0 : Int) <= cutAfterKeep)) (PreH23 : (cutAfterKeep <= 4611686018427387904)) (PreH24 : ((0 : Int) <= after)) (PreH25 : (after <= 4611686018427387904)) (PreH26 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "nkeep" ) )) # Int64 |->_)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ (62 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 62) ”

noncomputable def cost_for_prime_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (keep ≠ (Z.shiftl 1 62))) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : ((0 : Int) <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : ((0 : Int) <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : ((0 : Int) <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : ((0 : Int) <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "nkeep" ) )) # Int64 |->_)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ ((Z.shiftl 1 62) <= ((Z.pow (2) (63)) - 1)) ” &&
  “ ((-(Z.pow (2) (63))) <= (Z.shiftl 1 62)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (62 <= 63) ” &&
  “ ((0 : Int) <= 62) ”

noncomputable def cost_for_prime_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (keep ≠ (Z.shiftl 1 62))) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : ((0 : Int) <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : ((0 : Int) <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : ((0 : Int) <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : ((0 : Int) <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "nkeep" ) )) # Int64 |->_)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ (1 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 1) ”

noncomputable def cost_for_prime_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (keep ≠ (Z.shiftl 1 62))) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : ((0 : Int) <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : ((0 : Int) <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : ((0 : Int) <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : ((0 : Int) <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "nkeep" ) )) # Int64 |->_)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ (62 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 62) ”

noncomputable def cost_for_prime_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (keep = (Z.shiftl 1 62))) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : ((0 : Int) <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : ((0 : Int) <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : ((0 : Int) <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : ((0 : Int) <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "nkeep" ) )) # Int64 |->_)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ ((Z.shiftl 1 62) <= ((Z.pow (2) (63)) - 1)) ” &&
  “ ((-(Z.pow (2) (63))) <= (Z.shiftl 1 62)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (62 <= 63) ” &&
  “ ((0 : Int) <= 62) ”

noncomputable def cost_for_prime_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (keep = (Z.shiftl 1 62))) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : ((0 : Int) <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : ((0 : Int) <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : ((0 : Int) <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : ((0 : Int) <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "nkeep" ) )) # Int64 |->_)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ (1 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 1) ”

noncomputable def cost_for_prime_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (keep = (Z.shiftl 1 62))) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : ((0 : Int) <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : ((0 : Int) <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : ((0 : Int) <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : ((0 : Int) <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "nkeep" ) )) # Int64 |->_)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ (62 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 62) ”

noncomputable def cost_for_prime_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cost = (Z.shiftl 1 62))) (PreH2 : (keep ≠ (Z.shiftl 1 62))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values (0 : Int)))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : ((0 : Int) <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : ((0 : Int) <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : ((0 : Int) <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : ((0 : Int) <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "nkeep" ) )) # Int64 |->_)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ ((Z.shiftl 1 62) <= ((Z.pow (2) (63)) - 1)) ” &&
  “ ((-(Z.pow (2) (63))) <= (Z.shiftl 1 62)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (62 <= 63) ” &&
  “ ((0 : Int) <= 62) ”

noncomputable def cost_for_prime_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cost = (Z.shiftl 1 62))) (PreH2 : (keep ≠ (Z.shiftl 1 62))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values (0 : Int)))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : ((0 : Int) <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : ((0 : Int) <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : ((0 : Int) <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : ((0 : Int) <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "nkeep" ) )) # Int64 |->_)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ (1 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 1) ”

noncomputable def cost_for_prime_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cost = (Z.shiftl 1 62))) (PreH2 : (keep ≠ (Z.shiftl 1 62))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values (0 : Int)))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : ((0 : Int) <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : ((0 : Int) <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : ((0 : Int) <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : ((0 : Int) <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "nkeep" ) )) # Int64 |->_)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ (62 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 62) ”

noncomputable def cost_for_prime_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cost ≠ (Z.shiftl 1 62))) (PreH2 : (keep ≠ (Z.shiftl 1 62))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values (0 : Int)))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : ((0 : Int) <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : ((0 : Int) <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : ((0 : Int) <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : ((0 : Int) <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "nkeep" ) )) # Int64 |->_)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ ((keep + cost) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (keep + cost)) ”

noncomputable def cost_for_prime_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost))) = ((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost))))) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : ((0 : Int) <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : ((0 : Int) <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : ((0 : Int) <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : ((0 : Int) <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "ncutFresh" ) )) # Int64 |->_)
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ ((Z.shiftl 1 62) <= ((Z.pow (2) (63)) - 1)) ” &&
  “ ((-(Z.pow (2) (63))) <= (Z.shiftl 1 62)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (62 <= 63) ” &&
  “ ((0 : Int) <= 62) ”

noncomputable def cost_for_prime_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost))) = ((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost))))) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : ((0 : Int) <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : ((0 : Int) <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : ((0 : Int) <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : ((0 : Int) <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "ncutFresh" ) )) # Int64 |->_)
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ (1 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 1) ”

noncomputable def cost_for_prime_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost))) = ((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost))))) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : ((0 : Int) <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : ((0 : Int) <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : ((0 : Int) <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : ((0 : Int) <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "ncutFresh" ) )) # Int64 |->_)
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ (62 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 62) ”

noncomputable def cost_for_prime_safety_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cutFresh = (Z.shiftl 1 62))) (PreH2 : (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost))) = ((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost))))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values (0 : Int)))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : ((0 : Int) <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : ((0 : Int) <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : ((0 : Int) <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : ((0 : Int) <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "ncutFresh" ) )) # Int64 |->_)
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ ((Z.shiftl 1 62) <= ((Z.pow (2) (63)) - 1)) ” &&
  “ ((-(Z.pow (2) (63))) <= (Z.shiftl 1 62)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (62 <= 63) ” &&
  “ ((0 : Int) <= 62) ”

noncomputable def cost_for_prime_safety_wit_41 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cutFresh = (Z.shiftl 1 62))) (PreH2 : (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost))) = ((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost))))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values (0 : Int)))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : ((0 : Int) <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : ((0 : Int) <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : ((0 : Int) <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : ((0 : Int) <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "ncutFresh" ) )) # Int64 |->_)
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ (1 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 1) ”

noncomputable def cost_for_prime_safety_wit_42 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cutFresh = (Z.shiftl 1 62))) (PreH2 : (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost))) = ((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost))))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values (0 : Int)))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : ((0 : Int) <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : ((0 : Int) <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : ((0 : Int) <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : ((0 : Int) <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "ncutFresh" ) )) # Int64 |->_)
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ (62 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 62) ”

noncomputable def cost_for_prime_safety_wit_43 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cutFresh ≠ (Z.shiftl 1 62))) (PreH2 : (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost))) = ((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost))))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values (0 : Int)))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : ((0 : Int) <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : ((0 : Int) <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : ((0 : Int) <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : ((0 : Int) <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "ncutFresh" ) )) # Int64 |->_)
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ ((cutFresh + a) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (cutFresh + a)) ”

noncomputable def cost_for_prime_safety_wit_44 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))) = ((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))))) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : ((0 : Int) <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : ((0 : Int) <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : ((0 : Int) <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : ((0 : Int) <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "ncutAfterKeep" ) )) # Int64 |->_)
  ** ((( &( "from" ) )) # Int64 |-> (keep))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ ((Z.shiftl 1 62) <= ((Z.pow (2) (63)) - 1)) ” &&
  “ ((-(Z.pow (2) (63))) <= (Z.shiftl 1 62)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (62 <= 63) ” &&
  “ ((0 : Int) <= 62) ”

noncomputable def cost_for_prime_safety_wit_45 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))) = ((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))))) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : ((0 : Int) <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : ((0 : Int) <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : ((0 : Int) <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : ((0 : Int) <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "ncutAfterKeep" ) )) # Int64 |->_)
  ** ((( &( "from" ) )) # Int64 |-> (keep))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ (1 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 1) ”

noncomputable def cost_for_prime_safety_wit_46 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))) = ((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))))) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : ((0 : Int) <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : ((0 : Int) <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : ((0 : Int) <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : ((0 : Int) <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "ncutAfterKeep" ) )) # Int64 |->_)
  ** ((( &( "from" ) )) # Int64 |-> (keep))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ (62 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 62) ”

noncomputable def cost_for_prime_safety_wit_47 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))) = ((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))))) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : ((0 : Int) <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : ((0 : Int) <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : ((0 : Int) <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : ((0 : Int) <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "ncutAfterKeep" ) )) # Int64 |-> ((Z.shiftl 1 62)))
  ** ((( &( "from" ) )) # Int64 |-> (keep))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def cost_for_prime_safety_wit_48 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))) = ((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values (0 : Int)))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : ((0 : Int) <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : ((0 : Int) <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : ((0 : Int) <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : ((0 : Int) <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "ncutAfterKeep" ) )) # Int64 |-> ((Z.shiftl 1 62)))
  ** ((( &( "from" ) )) # Int64 |-> (keep))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ ((Z.shiftl 1 62) <= ((Z.pow (2) (63)) - 1)) ” &&
  “ ((-(Z.pow (2) (63))) <= (Z.shiftl 1 62)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (62 <= 63) ” &&
  “ ((0 : Int) <= 62) ”

noncomputable def cost_for_prime_safety_wit_49 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))) = ((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values (0 : Int)))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : ((0 : Int) <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : ((0 : Int) <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : ((0 : Int) <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : ((0 : Int) <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "ncutAfterKeep" ) )) # Int64 |-> ((Z.shiftl 1 62)))
  ** ((( &( "from" ) )) # Int64 |-> (keep))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ (1 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 1) ”

noncomputable def cost_for_prime_safety_wit_50 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))) = ((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values (0 : Int)))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : ((0 : Int) <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : ((0 : Int) <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : ((0 : Int) <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : ((0 : Int) <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "ncutAfterKeep" ) )) # Int64 |-> ((Z.shiftl 1 62)))
  ** ((( &( "from" ) )) # Int64 |-> (keep))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ (62 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 62) ”

noncomputable def cost_for_prime_safety_wit_51 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (keep ≠ (Z.shiftl 1 62))) (PreH2 : (i > (0 : Int))) (PreH3 : (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))) = ((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))))) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values (0 : Int)))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : ((0 : Int) <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : ((0 : Int) <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : ((0 : Int) <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : ((0 : Int) <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "ncutAfterKeep" ) )) # Int64 |-> ((Z.shiftl 1 62)))
  ** ((( &( "from" ) )) # Int64 |-> (keep))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ ((keep + a) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (keep + a)) ”

noncomputable def cost_for_prime_safety_wit_52 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (keep = (Z.shiftl 1 62))) (PreH2 : (i > (0 : Int))) (PreH3 : (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))) = ((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))))) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values (0 : Int)))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : ((0 : Int) <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : ((0 : Int) <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : ((0 : Int) <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : ((0 : Int) <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "ncutAfterKeep" ) )) # Int64 |-> ((Z.shiftl 1 62)))
  ** ((( &( "from" ) )) # Int64 |-> (keep))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ ((Z.shiftl 1 62) <= ((Z.pow (2) (63)) - 1)) ” &&
  “ ((-(Z.pow (2) (63))) <= (Z.shiftl 1 62)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (62 <= 63) ” &&
  “ ((0 : Int) <= 62) ”

noncomputable def cost_for_prime_safety_wit_53 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (i <= (0 : Int))) (PreH2 : (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))) = ((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values (0 : Int)))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : ((0 : Int) <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : ((0 : Int) <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : ((0 : Int) <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : ((0 : Int) <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "ncutAfterKeep" ) )) # Int64 |-> ((Z.shiftl 1 62)))
  ** ((( &( "from" ) )) # Int64 |-> (keep))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ ((Z.shiftl 1 62) <= ((Z.pow (2) (63)) - 1)) ” &&
  “ ((-(Z.pow (2) (63))) <= (Z.shiftl 1 62)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (62 <= 63) ” &&
  “ ((0 : Int) <= 62) ”

noncomputable def cost_for_prime_safety_wit_54 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (keep ≠ (Z.shiftl 1 62))) (PreH2 : (i > (0 : Int))) (PreH3 : (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))) = ((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))))) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values (0 : Int)))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : ((0 : Int) <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : ((0 : Int) <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : ((0 : Int) <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : ((0 : Int) <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "ncutAfterKeep" ) )) # Int64 |-> ((keep + a)))
  ** ((( &( "from" ) )) # Int64 |-> (keep))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ ((Z.shiftl 1 62) <= ((Z.pow (2) (63)) - 1)) ” &&
  “ ((-(Z.pow (2) (63))) <= (Z.shiftl 1 62)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (62 <= 63) ” &&
  “ ((0 : Int) <= 62) ”

noncomputable def cost_for_prime_safety_wit_55 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (keep ≠ (Z.shiftl 1 62))) (PreH2 : (i > (0 : Int))) (PreH3 : (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))) = ((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))))) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values (0 : Int)))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : ((0 : Int) <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : ((0 : Int) <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : ((0 : Int) <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : ((0 : Int) <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "ncutAfterKeep" ) )) # Int64 |-> ((keep + a)))
  ** ((( &( "from" ) )) # Int64 |-> (keep))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ (1 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 1) ”

noncomputable def cost_for_prime_safety_wit_56 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (i <= (0 : Int))) (PreH2 : (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))) = ((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values (0 : Int)))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : ((0 : Int) <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : ((0 : Int) <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : ((0 : Int) <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : ((0 : Int) <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "ncutAfterKeep" ) )) # Int64 |-> ((Z.shiftl 1 62)))
  ** ((( &( "from" ) )) # Int64 |-> (keep))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ (1 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 1) ”

noncomputable def cost_for_prime_safety_wit_57 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (keep = (Z.shiftl 1 62))) (PreH2 : (i > (0 : Int))) (PreH3 : (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))) = ((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))))) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values (0 : Int)))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : ((0 : Int) <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : ((0 : Int) <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : ((0 : Int) <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : ((0 : Int) <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "ncutAfterKeep" ) )) # Int64 |-> ((Z.shiftl 1 62)))
  ** ((( &( "from" ) )) # Int64 |-> (keep))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ (1 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 1) ”

noncomputable def cost_for_prime_safety_wit_58 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (keep ≠ (Z.shiftl 1 62))) (PreH2 : (i > (0 : Int))) (PreH3 : (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))) = ((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))))) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values (0 : Int)))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : ((0 : Int) <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : ((0 : Int) <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : ((0 : Int) <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : ((0 : Int) <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "ncutAfterKeep" ) )) # Int64 |-> ((keep + a)))
  ** ((( &( "from" ) )) # Int64 |-> (keep))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ (62 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 62) ”

noncomputable def cost_for_prime_safety_wit_59 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (i <= (0 : Int))) (PreH2 : (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))) = ((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values (0 : Int)))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : ((0 : Int) <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : ((0 : Int) <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : ((0 : Int) <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : ((0 : Int) <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "ncutAfterKeep" ) )) # Int64 |-> ((Z.shiftl 1 62)))
  ** ((( &( "from" ) )) # Int64 |-> (keep))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ (62 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 62) ”

noncomputable def cost_for_prime_safety_wit_60 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (keep = (Z.shiftl 1 62))) (PreH2 : (i > (0 : Int))) (PreH3 : (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))) = ((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))))) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values (0 : Int)))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : ((0 : Int) <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : ((0 : Int) <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : ((0 : Int) <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : ((0 : Int) <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "ncutAfterKeep" ) )) # Int64 |-> ((Z.shiftl 1 62)))
  ** ((( &( "from" ) )) # Int64 |-> (keep))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ (62 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 62) ”

noncomputable def cost_for_prime_safety_wit_61 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cutAfterKeep ≠ (Z.shiftl 1 62))) (PreH2 : (keep ≠ (Z.shiftl 1 62))) (PreH3 : (i > (0 : Int))) (PreH4 : (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))) = ((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))))) (PreH5 : ((0 : Int) <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (v = (Znth i values (0 : Int)))) (PreH17 : (2 <= v)) (PreH18 : (v <= 1000000000)) (PreH19 : (cost = (ElemCost (b) (p) (v)))) (PreH20 : ((0 : Int) <= cost)) (PreH21 : (cost <= 4611686018427387904)) (PreH22 : ((0 : Int) <= keep)) (PreH23 : (keep <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutFresh)) (PreH25 : (cutFresh <= 4611686018427387904)) (PreH26 : ((0 : Int) <= cutAfterKeep)) (PreH27 : (cutAfterKeep <= 4611686018427387904)) (PreH28 : ((0 : Int) <= after)) (PreH29 : (after <= 4611686018427387904)) (PreH30 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "ncutAfterKeep" ) )) # Int64 |-> ((keep + a)))
  ** ((( &( "from" ) )) # Int64 |-> (keep))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ ((cutAfterKeep + a) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (cutAfterKeep + a)) ”

noncomputable def cost_for_prime_safety_wit_62 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cutAfterKeep ≠ (Z.shiftl 1 62))) (PreH2 : (i <= (0 : Int))) (PreH3 : (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))) = ((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))))) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values (0 : Int)))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : ((0 : Int) <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : ((0 : Int) <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : ((0 : Int) <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : ((0 : Int) <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "ncutAfterKeep" ) )) # Int64 |-> ((Z.shiftl 1 62)))
  ** ((( &( "from" ) )) # Int64 |-> (keep))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ ((cutAfterKeep + a) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (cutAfterKeep + a)) ”

noncomputable def cost_for_prime_safety_wit_63 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cutAfterKeep ≠ (Z.shiftl 1 62))) (PreH2 : (keep = (Z.shiftl 1 62))) (PreH3 : (i > (0 : Int))) (PreH4 : (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))) = ((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))))) (PreH5 : ((0 : Int) <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (v = (Znth i values (0 : Int)))) (PreH17 : (2 <= v)) (PreH18 : (v <= 1000000000)) (PreH19 : (cost = (ElemCost (b) (p) (v)))) (PreH20 : ((0 : Int) <= cost)) (PreH21 : (cost <= 4611686018427387904)) (PreH22 : ((0 : Int) <= keep)) (PreH23 : (keep <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutFresh)) (PreH25 : (cutFresh <= 4611686018427387904)) (PreH26 : ((0 : Int) <= cutAfterKeep)) (PreH27 : (cutAfterKeep <= 4611686018427387904)) (PreH28 : ((0 : Int) <= after)) (PreH29 : (after <= 4611686018427387904)) (PreH30 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "ncutAfterKeep" ) )) # Int64 |-> ((Z.shiftl 1 62)))
  ** ((( &( "from" ) )) # Int64 |-> (keep))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ ((cutAfterKeep + a) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (cutAfterKeep + a)) ”

noncomputable def cost_for_prime_safety_wit_64 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((cutAfterKeep + a) < (keep + a))) (PreH2 : (cutAfterKeep ≠ (Z.shiftl 1 62))) (PreH3 : (keep ≠ (Z.shiftl 1 62))) (PreH4 : (i > (0 : Int))) (PreH5 : (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))) = ((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))))) (PreH6 : ((0 : Int) <= a)) (PreH7 : (a <= 1000000000)) (PreH8 : ((0 : Int) <= b)) (PreH9 : (b <= 1000000000)) (PreH10 : (1 <= n)) (PreH11 : (n <= 1000000)) (PreH12 : (n = ((@Zlength Int) (values)))) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH14 : (2 <= p)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : (v = (Znth i values (0 : Int)))) (PreH18 : (2 <= v)) (PreH19 : (v <= 1000000000)) (PreH20 : (cost = (ElemCost (b) (p) (v)))) (PreH21 : ((0 : Int) <= cost)) (PreH22 : (cost <= 4611686018427387904)) (PreH23 : ((0 : Int) <= keep)) (PreH24 : (keep <= 4611686018427387904)) (PreH25 : ((0 : Int) <= cutFresh)) (PreH26 : (cutFresh <= 4611686018427387904)) (PreH27 : ((0 : Int) <= cutAfterKeep)) (PreH28 : (cutAfterKeep <= 4611686018427387904)) (PreH29 : ((0 : Int) <= after)) (PreH30 : (after <= 4611686018427387904)) (PreH31 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "ncutAfterKeep" ) )) # Int64 |-> ((keep + a)))
  ** ((( &( "from" ) )) # Int64 |-> (keep))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ ((cutAfterKeep + a) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (cutAfterKeep + a)) ”

noncomputable def cost_for_prime_safety_wit_65 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((cutAfterKeep + a) < (Z.shiftl 1 62))) (PreH2 : (cutAfterKeep ≠ (Z.shiftl 1 62))) (PreH3 : (i <= (0 : Int))) (PreH4 : (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))) = ((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))))) (PreH5 : ((0 : Int) <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (v = (Znth i values (0 : Int)))) (PreH17 : (2 <= v)) (PreH18 : (v <= 1000000000)) (PreH19 : (cost = (ElemCost (b) (p) (v)))) (PreH20 : ((0 : Int) <= cost)) (PreH21 : (cost <= 4611686018427387904)) (PreH22 : ((0 : Int) <= keep)) (PreH23 : (keep <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutFresh)) (PreH25 : (cutFresh <= 4611686018427387904)) (PreH26 : ((0 : Int) <= cutAfterKeep)) (PreH27 : (cutAfterKeep <= 4611686018427387904)) (PreH28 : ((0 : Int) <= after)) (PreH29 : (after <= 4611686018427387904)) (PreH30 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "ncutAfterKeep" ) )) # Int64 |-> ((Z.shiftl 1 62)))
  ** ((( &( "from" ) )) # Int64 |-> (keep))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ ((cutAfterKeep + a) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (cutAfterKeep + a)) ”

noncomputable def cost_for_prime_safety_wit_66 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((cutAfterKeep + a) < (Z.shiftl 1 62))) (PreH2 : (cutAfterKeep ≠ (Z.shiftl 1 62))) (PreH3 : (keep = (Z.shiftl 1 62))) (PreH4 : (i > (0 : Int))) (PreH5 : (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))) = ((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))))) (PreH6 : ((0 : Int) <= a)) (PreH7 : (a <= 1000000000)) (PreH8 : ((0 : Int) <= b)) (PreH9 : (b <= 1000000000)) (PreH10 : (1 <= n)) (PreH11 : (n <= 1000000)) (PreH12 : (n = ((@Zlength Int) (values)))) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH14 : (2 <= p)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : (v = (Znth i values (0 : Int)))) (PreH18 : (2 <= v)) (PreH19 : (v <= 1000000000)) (PreH20 : (cost = (ElemCost (b) (p) (v)))) (PreH21 : ((0 : Int) <= cost)) (PreH22 : (cost <= 4611686018427387904)) (PreH23 : ((0 : Int) <= keep)) (PreH24 : (keep <= 4611686018427387904)) (PreH25 : ((0 : Int) <= cutFresh)) (PreH26 : (cutFresh <= 4611686018427387904)) (PreH27 : ((0 : Int) <= cutAfterKeep)) (PreH28 : (cutAfterKeep <= 4611686018427387904)) (PreH29 : ((0 : Int) <= after)) (PreH30 : (after <= 4611686018427387904)) (PreH31 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "ncutAfterKeep" ) )) # Int64 |-> ((Z.shiftl 1 62)))
  ** ((( &( "from" ) )) # Int64 |-> (keep))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ ((cutAfterKeep + a) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (cutAfterKeep + a)) ”

noncomputable def cost_for_prime_safety_wit_67 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) = ((min (α := Int)) (cutFresh) (cutAfterKeep)))) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : ((0 : Int) <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : ((0 : Int) <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : ((0 : Int) <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : ((0 : Int) <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "nafter" ) )) # Int64 |->_)
  ** ((( &( "best_prev_cut" ) )) # Int64 |-> (((min (α := Int)) (cutFresh) (cutAfterKeep))))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "ncutAfterKeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "from" ) )) # Int64 |-> (keep))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ ((Z.shiftl 1 62) <= ((Z.pow (2) (63)) - 1)) ” &&
  “ ((-(Z.pow (2) (63))) <= (Z.shiftl 1 62)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (62 <= 63) ” &&
  “ ((0 : Int) <= 62) ”

noncomputable def cost_for_prime_safety_wit_68 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) = ((min (α := Int)) (cutFresh) (cutAfterKeep)))) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : ((0 : Int) <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : ((0 : Int) <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : ((0 : Int) <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : ((0 : Int) <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "nafter" ) )) # Int64 |->_)
  ** ((( &( "best_prev_cut" ) )) # Int64 |-> (((min (α := Int)) (cutFresh) (cutAfterKeep))))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "ncutAfterKeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "from" ) )) # Int64 |-> (keep))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ (1 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 1) ”

noncomputable def cost_for_prime_safety_wit_69 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) = ((min (α := Int)) (cutFresh) (cutAfterKeep)))) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : ((0 : Int) <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : ((0 : Int) <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : ((0 : Int) <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : ((0 : Int) <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "nafter" ) )) # Int64 |->_)
  ** ((( &( "best_prev_cut" ) )) # Int64 |-> (((min (α := Int)) (cutFresh) (cutAfterKeep))))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "ncutAfterKeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "from" ) )) # Int64 |-> (keep))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ (62 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 62) ”

noncomputable def cost_for_prime_safety_wit_70 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) = ((min (α := Int)) (cutFresh) (cutAfterKeep)))) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : ((0 : Int) <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : ((0 : Int) <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : ((0 : Int) <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : ((0 : Int) <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "nafter" ) )) # Int64 |-> ((Z.shiftl 1 62)))
  ** ((( &( "best_prev_cut" ) )) # Int64 |-> (((min (α := Int)) (cutFresh) (cutAfterKeep))))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "ncutAfterKeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "from" ) )) # Int64 |-> (keep))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ ((Z.shiftl 1 62) <= ((Z.pow (2) (63)) - 1)) ” &&
  “ ((-(Z.pow (2) (63))) <= (Z.shiftl 1 62)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (62 <= 63) ” &&
  “ ((0 : Int) <= 62) ”

noncomputable def cost_for_prime_safety_wit_71 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) = ((min (α := Int)) (cutFresh) (cutAfterKeep)))) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : ((0 : Int) <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : ((0 : Int) <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : ((0 : Int) <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : ((0 : Int) <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "nafter" ) )) # Int64 |-> ((Z.shiftl 1 62)))
  ** ((( &( "best_prev_cut" ) )) # Int64 |-> (((min (α := Int)) (cutFresh) (cutAfterKeep))))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "ncutAfterKeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "from" ) )) # Int64 |-> (keep))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ (1 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 1) ”

noncomputable def cost_for_prime_safety_wit_72 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) = ((min (α := Int)) (cutFresh) (cutAfterKeep)))) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : ((0 : Int) <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : ((0 : Int) <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : ((0 : Int) <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : ((0 : Int) <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "nafter" ) )) # Int64 |-> ((Z.shiftl 1 62)))
  ** ((( &( "best_prev_cut" ) )) # Int64 |-> (((min (α := Int)) (cutFresh) (cutAfterKeep))))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "ncutAfterKeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "from" ) )) # Int64 |-> (keep))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ (62 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 62) ”

noncomputable def cost_for_prime_safety_wit_73 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cost ≠ (Z.shiftl 1 62))) (PreH2 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) = ((min (α := Int)) (cutFresh) (cutAfterKeep)))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values (0 : Int)))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : ((0 : Int) <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : ((0 : Int) <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : ((0 : Int) <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : ((0 : Int) <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "nafter" ) )) # Int64 |-> ((Z.shiftl 1 62)))
  ** ((( &( "best_prev_cut" ) )) # Int64 |-> (((min (α := Int)) (cutFresh) (cutAfterKeep))))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "ncutAfterKeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "from" ) )) # Int64 |-> (keep))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ ((Z.shiftl 1 62) <= ((Z.pow (2) (63)) - 1)) ” &&
  “ ((-(Z.pow (2) (63))) <= (Z.shiftl 1 62)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (62 <= 63) ” &&
  “ ((0 : Int) <= 62) ”

noncomputable def cost_for_prime_safety_wit_74 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cost ≠ (Z.shiftl 1 62))) (PreH2 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) = ((min (α := Int)) (cutFresh) (cutAfterKeep)))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values (0 : Int)))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : ((0 : Int) <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : ((0 : Int) <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : ((0 : Int) <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : ((0 : Int) <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "nafter" ) )) # Int64 |-> ((Z.shiftl 1 62)))
  ** ((( &( "best_prev_cut" ) )) # Int64 |-> (((min (α := Int)) (cutFresh) (cutAfterKeep))))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "ncutAfterKeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "from" ) )) # Int64 |-> (keep))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ (1 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 1) ”

noncomputable def cost_for_prime_safety_wit_75 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cost ≠ (Z.shiftl 1 62))) (PreH2 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) = ((min (α := Int)) (cutFresh) (cutAfterKeep)))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values (0 : Int)))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : ((0 : Int) <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : ((0 : Int) <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : ((0 : Int) <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : ((0 : Int) <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "nafter" ) )) # Int64 |-> ((Z.shiftl 1 62)))
  ** ((( &( "best_prev_cut" ) )) # Int64 |-> (((min (α := Int)) (cutFresh) (cutAfterKeep))))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "ncutAfterKeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "from" ) )) # Int64 |-> (keep))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ (62 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 62) ”

noncomputable def cost_for_prime_safety_wit_76 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) ≠ (Z.shiftl 1 62))) (PreH2 : (cost ≠ (Z.shiftl 1 62))) (PreH3 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) = ((min (α := Int)) (cutFresh) (cutAfterKeep)))) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values (0 : Int)))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : ((0 : Int) <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : ((0 : Int) <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : ((0 : Int) <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : ((0 : Int) <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "nafter" ) )) # Int64 |-> ((Z.shiftl 1 62)))
  ** ((( &( "best_prev_cut" ) )) # Int64 |-> (((min (α := Int)) (cutFresh) (cutAfterKeep))))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "ncutAfterKeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "from" ) )) # Int64 |-> (keep))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) ”
) ∨
(
forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) ≠ (Z.shiftl 1 62))) (PreH2 : (cost ≠ (Z.shiftl 1 62))) (PreH3 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) = ((min (α := Int)) (cutFresh) (cutAfterKeep)))) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values (0 : Int)))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : ((0 : Int) <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : ((0 : Int) <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : ((0 : Int) <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : ((0 : Int) <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "nafter" ) )) # Int64 |-> ((Z.shiftl 1 62)))
  ** ((( &( "best_prev_cut" ) )) # Int64 |-> (((min (α := Int)) (cutFresh) (cutAfterKeep))))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "ncutAfterKeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "from" ) )) # Int64 |-> (keep))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) ”
)

noncomputable def cost_for_prime_safety_wit_76_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) ≠ (Z.shiftl 1 62))) (PreH2 : (cost ≠ (Z.shiftl 1 62))) (PreH3 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) = ((min (α := Int)) (cutFresh) (cutAfterKeep)))) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values (0 : Int)))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : ((0 : Int) <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : ((0 : Int) <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : ((0 : Int) <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : ((0 : Int) <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "nafter" ) )) # Int64 |-> ((Z.shiftl 1 62)))
  ** ((( &( "best_prev_cut" ) )) # Int64 |-> (((min (α := Int)) (cutFresh) (cutAfterKeep))))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "ncutAfterKeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "from" ) )) # Int64 |-> (keep))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost) <= 9223372036854775807) ”

noncomputable def cost_for_prime_safety_wit_76_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) ≠ (Z.shiftl 1 62))) (PreH2 : (cost ≠ (Z.shiftl 1 62))) (PreH3 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) = ((min (α := Int)) (cutFresh) (cutAfterKeep)))) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values (0 : Int)))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : ((0 : Int) <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : ((0 : Int) <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : ((0 : Int) <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : ((0 : Int) <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "nafter" ) )) # Int64 |-> ((Z.shiftl 1 62)))
  ** ((( &( "best_prev_cut" ) )) # Int64 |-> (((min (α := Int)) (cutFresh) (cutAfterKeep))))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "ncutAfterKeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "from" ) )) # Int64 |-> (keep))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ ((-9223372036854775808) <= (((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) ”

noncomputable def cost_for_prime_safety_wit_77 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) = (Z.shiftl 1 62))) (PreH2 : (cost ≠ (Z.shiftl 1 62))) (PreH3 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) = ((min (α := Int)) (cutFresh) (cutAfterKeep)))) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values (0 : Int)))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : ((0 : Int) <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : ((0 : Int) <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : ((0 : Int) <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : ((0 : Int) <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "nafter" ) )) # Int64 |-> ((Z.shiftl 1 62)))
  ** ((( &( "best_prev_cut" ) )) # Int64 |-> (((min (α := Int)) (cutFresh) (cutAfterKeep))))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "ncutAfterKeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "from" ) )) # Int64 |-> (keep))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ ((Z.shiftl 1 62) <= ((Z.pow (2) (63)) - 1)) ” &&
  “ ((-(Z.pow (2) (63))) <= (Z.shiftl 1 62)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (62 <= 63) ” &&
  “ ((0 : Int) <= 62) ”

noncomputable def cost_for_prime_safety_wit_78 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) ≠ (Z.shiftl 1 62))) (PreH2 : (cost ≠ (Z.shiftl 1 62))) (PreH3 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) = ((min (α := Int)) (cutFresh) (cutAfterKeep)))) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values (0 : Int)))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : ((0 : Int) <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : ((0 : Int) <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : ((0 : Int) <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : ((0 : Int) <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "nafter" ) )) # Int64 |-> ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)))
  ** ((( &( "best_prev_cut" ) )) # Int64 |-> (((min (α := Int)) (cutFresh) (cutAfterKeep))))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "ncutAfterKeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "from" ) )) # Int64 |-> (keep))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ ((Z.shiftl 1 62) <= ((Z.pow (2) (63)) - 1)) ” &&
  “ ((-(Z.pow (2) (63))) <= (Z.shiftl 1 62)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (62 <= 63) ” &&
  “ ((0 : Int) <= 62) ”

noncomputable def cost_for_prime_safety_wit_79 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) ≠ (Z.shiftl 1 62))) (PreH2 : (cost ≠ (Z.shiftl 1 62))) (PreH3 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) = ((min (α := Int)) (cutFresh) (cutAfterKeep)))) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values (0 : Int)))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : ((0 : Int) <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : ((0 : Int) <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : ((0 : Int) <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : ((0 : Int) <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "nafter" ) )) # Int64 |-> ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)))
  ** ((( &( "best_prev_cut" ) )) # Int64 |-> (((min (α := Int)) (cutFresh) (cutAfterKeep))))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "ncutAfterKeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "from" ) )) # Int64 |-> (keep))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ (1 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 1) ”

noncomputable def cost_for_prime_safety_wit_80 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) = (Z.shiftl 1 62))) (PreH2 : (cost ≠ (Z.shiftl 1 62))) (PreH3 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) = ((min (α := Int)) (cutFresh) (cutAfterKeep)))) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values (0 : Int)))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : ((0 : Int) <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : ((0 : Int) <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : ((0 : Int) <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : ((0 : Int) <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "nafter" ) )) # Int64 |-> ((Z.shiftl 1 62)))
  ** ((( &( "best_prev_cut" ) )) # Int64 |-> (((min (α := Int)) (cutFresh) (cutAfterKeep))))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "ncutAfterKeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "from" ) )) # Int64 |-> (keep))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ (1 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 1) ”

noncomputable def cost_for_prime_safety_wit_81 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) ≠ (Z.shiftl 1 62))) (PreH2 : (cost ≠ (Z.shiftl 1 62))) (PreH3 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) = ((min (α := Int)) (cutFresh) (cutAfterKeep)))) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values (0 : Int)))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : ((0 : Int) <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : ((0 : Int) <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : ((0 : Int) <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : ((0 : Int) <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "nafter" ) )) # Int64 |-> ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)))
  ** ((( &( "best_prev_cut" ) )) # Int64 |-> (((min (α := Int)) (cutFresh) (cutAfterKeep))))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "ncutAfterKeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "from" ) )) # Int64 |-> (keep))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ (62 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 62) ”

noncomputable def cost_for_prime_safety_wit_82 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) = (Z.shiftl 1 62))) (PreH2 : (cost ≠ (Z.shiftl 1 62))) (PreH3 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) = ((min (α := Int)) (cutFresh) (cutAfterKeep)))) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values (0 : Int)))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : ((0 : Int) <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : ((0 : Int) <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : ((0 : Int) <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : ((0 : Int) <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "nafter" ) )) # Int64 |-> ((Z.shiftl 1 62)))
  ** ((( &( "best_prev_cut" ) )) # Int64 |-> (((min (α := Int)) (cutFresh) (cutAfterKeep))))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "ncutAfterKeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "from" ) )) # Int64 |-> (keep))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ (62 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 62) ”

noncomputable def cost_for_prime_safety_wit_83 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (after ≠ (Z.shiftl 1 62))) (PreH2 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) ≠ (Z.shiftl 1 62))) (PreH3 : (cost ≠ (Z.shiftl 1 62))) (PreH4 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) = ((min (α := Int)) (cutFresh) (cutAfterKeep)))) (PreH5 : ((0 : Int) <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (v = (Znth i values (0 : Int)))) (PreH17 : (2 <= v)) (PreH18 : (v <= 1000000000)) (PreH19 : (cost = (ElemCost (b) (p) (v)))) (PreH20 : ((0 : Int) <= cost)) (PreH21 : (cost <= 4611686018427387904)) (PreH22 : ((0 : Int) <= keep)) (PreH23 : (keep <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutFresh)) (PreH25 : (cutFresh <= 4611686018427387904)) (PreH26 : ((0 : Int) <= cutAfterKeep)) (PreH27 : (cutAfterKeep <= 4611686018427387904)) (PreH28 : ((0 : Int) <= after)) (PreH29 : (after <= 4611686018427387904)) (PreH30 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "nafter" ) )) # Int64 |-> ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)))
  ** ((( &( "best_prev_cut" ) )) # Int64 |-> (((min (α := Int)) (cutFresh) (cutAfterKeep))))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "ncutAfterKeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "from" ) )) # Int64 |-> (keep))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ ((after + cost) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (after + cost)) ”

noncomputable def cost_for_prime_safety_wit_84 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (after ≠ (Z.shiftl 1 62))) (PreH2 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) = (Z.shiftl 1 62))) (PreH3 : (cost ≠ (Z.shiftl 1 62))) (PreH4 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) = ((min (α := Int)) (cutFresh) (cutAfterKeep)))) (PreH5 : ((0 : Int) <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (v = (Znth i values (0 : Int)))) (PreH17 : (2 <= v)) (PreH18 : (v <= 1000000000)) (PreH19 : (cost = (ElemCost (b) (p) (v)))) (PreH20 : ((0 : Int) <= cost)) (PreH21 : (cost <= 4611686018427387904)) (PreH22 : ((0 : Int) <= keep)) (PreH23 : (keep <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutFresh)) (PreH25 : (cutFresh <= 4611686018427387904)) (PreH26 : ((0 : Int) <= cutAfterKeep)) (PreH27 : (cutAfterKeep <= 4611686018427387904)) (PreH28 : ((0 : Int) <= after)) (PreH29 : (after <= 4611686018427387904)) (PreH30 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "nafter" ) )) # Int64 |-> ((Z.shiftl 1 62)))
  ** ((( &( "best_prev_cut" ) )) # Int64 |-> (((min (α := Int)) (cutFresh) (cutAfterKeep))))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "ncutAfterKeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "from" ) )) # Int64 |-> (keep))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ ((after + cost) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (after + cost)) ”

noncomputable def cost_for_prime_safety_wit_85 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((after + cost) < (((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost))) (PreH2 : (after ≠ (Z.shiftl 1 62))) (PreH3 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) ≠ (Z.shiftl 1 62))) (PreH4 : (cost ≠ (Z.shiftl 1 62))) (PreH5 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) = ((min (α := Int)) (cutFresh) (cutAfterKeep)))) (PreH6 : ((0 : Int) <= a)) (PreH7 : (a <= 1000000000)) (PreH8 : ((0 : Int) <= b)) (PreH9 : (b <= 1000000000)) (PreH10 : (1 <= n)) (PreH11 : (n <= 1000000)) (PreH12 : (n = ((@Zlength Int) (values)))) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH14 : (2 <= p)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : (v = (Znth i values (0 : Int)))) (PreH18 : (2 <= v)) (PreH19 : (v <= 1000000000)) (PreH20 : (cost = (ElemCost (b) (p) (v)))) (PreH21 : ((0 : Int) <= cost)) (PreH22 : (cost <= 4611686018427387904)) (PreH23 : ((0 : Int) <= keep)) (PreH24 : (keep <= 4611686018427387904)) (PreH25 : ((0 : Int) <= cutFresh)) (PreH26 : (cutFresh <= 4611686018427387904)) (PreH27 : ((0 : Int) <= cutAfterKeep)) (PreH28 : (cutAfterKeep <= 4611686018427387904)) (PreH29 : ((0 : Int) <= after)) (PreH30 : (after <= 4611686018427387904)) (PreH31 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "nafter" ) )) # Int64 |-> ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)))
  ** ((( &( "best_prev_cut" ) )) # Int64 |-> (((min (α := Int)) (cutFresh) (cutAfterKeep))))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "ncutAfterKeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "from" ) )) # Int64 |-> (keep))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ ((after + cost) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (after + cost)) ”

noncomputable def cost_for_prime_safety_wit_86 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((after + cost) < (Z.shiftl 1 62))) (PreH2 : (after ≠ (Z.shiftl 1 62))) (PreH3 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) = (Z.shiftl 1 62))) (PreH4 : (cost ≠ (Z.shiftl 1 62))) (PreH5 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) = ((min (α := Int)) (cutFresh) (cutAfterKeep)))) (PreH6 : ((0 : Int) <= a)) (PreH7 : (a <= 1000000000)) (PreH8 : ((0 : Int) <= b)) (PreH9 : (b <= 1000000000)) (PreH10 : (1 <= n)) (PreH11 : (n <= 1000000)) (PreH12 : (n = ((@Zlength Int) (values)))) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH14 : (2 <= p)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : (v = (Znth i values (0 : Int)))) (PreH18 : (2 <= v)) (PreH19 : (v <= 1000000000)) (PreH20 : (cost = (ElemCost (b) (p) (v)))) (PreH21 : ((0 : Int) <= cost)) (PreH22 : (cost <= 4611686018427387904)) (PreH23 : ((0 : Int) <= keep)) (PreH24 : (keep <= 4611686018427387904)) (PreH25 : ((0 : Int) <= cutFresh)) (PreH26 : (cutFresh <= 4611686018427387904)) (PreH27 : ((0 : Int) <= cutAfterKeep)) (PreH28 : (cutAfterKeep <= 4611686018427387904)) (PreH29 : ((0 : Int) <= after)) (PreH30 : (after <= 4611686018427387904)) (PreH31 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "nafter" ) )) # Int64 |-> ((Z.shiftl 1 62)))
  ** ((( &( "best_prev_cut" ) )) # Int64 |-> (((min (α := Int)) (cutFresh) (cutAfterKeep))))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "ncutAfterKeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "from" ) )) # Int64 |-> (keep))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (intArray.full arr n values)
|--
  “ ((after + cost) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (after + cost)) ”

noncomputable def cost_for_prime_safety_wit_87 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) ((after + cost))))) = ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) ((after + cost))))))) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : ((0 : Int) <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : ((0 : Int) <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : ((0 : Int) <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : ((0 : Int) <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "after" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) ((after + cost)))))))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "keep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** (intArray.full arr n values)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def cost_for_prime_safety_wit_88 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) ((after + cost))))) = ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) ((after + cost))))))) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : ((0 : Int) <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : ((0 : Int) <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : ((0 : Int) <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : ((0 : Int) <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "after" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) ((after + cost)))))))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "keep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** (intArray.full arr n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cost_for_prime_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : ((0 : Int) <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((2 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH9 : (2 <= p)) ,
  (intArray.full arr n values)
|--
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (2 <= p) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 4611686018427387904) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 4611686018427387904) ” &&
  “ ((0 : Int) <= (Z.shiftl 1 62)) ” &&
  “ ((Z.shiftl 1 62) <= 4611686018427387904) ” &&
  “ ((0 : Int) <= (Z.shiftl 1 62)) ” &&
  “ ((Z.shiftl 1 62) <= 4611686018427387904) ” &&
  “ (CostForPrimeState values a b p (0 : Int) (0 : Int) (0 : Int) (Z.shiftl 1 62) (Z.shiftl 1 62)) ”
  &&  (intArray.full arr n values)
) ∨
(
forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : ((0 : Int) <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((2 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH9 : (2 <= p)) ,
  TT && emp 
|--
  “ (CostForPrimeState values a b p (0 : Int) (0 : Int) (0 : Int) (Z.shiftl 1 62) (Z.shiftl 1 62)) ”
  &&  emp
)

noncomputable def cost_for_prime_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : ((0 : Int) <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((2 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH9 : (2 <= p)) ,
  (CostForPrimeState values a b p (0 : Int) (0 : Int) (0 : Int) (Z.shiftl 1 62) (Z.shiftl 1 62))

noncomputable def cost_for_prime_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((Z.rem (Znth i values (0 : Int)) p) = (0 : Int))) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= keep)) (PreH15 : (keep <= 4611686018427387904)) (PreH16 : ((0 : Int) <= cutFresh)) (PreH17 : (cutFresh <= 4611686018427387904)) (PreH18 : ((0 : Int) <= cutAfterKeep)) (PreH19 : (cutAfterKeep <= 4611686018427387904)) (PreH20 : ((0 : Int) <= after)) (PreH21 : (after <= 4611686018427387904)) (PreH22 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  (intArray.full arr n values)
|--
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (2 <= p) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((Znth i values (0 : Int)) = (Znth i values (0 : Int))) ” &&
  “ (2 <= (Znth i values (0 : Int))) ” &&
  “ ((Znth i values (0 : Int)) <= 1000000000) ” &&
  “ ((0 : Int) = (ElemCost (b) (p) ((Znth i values (0 : Int))))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 4611686018427387904) ” &&
  “ ((0 : Int) <= keep) ” &&
  “ (keep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutFresh) ” &&
  “ (cutFresh <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutAfterKeep) ” &&
  “ (cutAfterKeep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= after) ” &&
  “ (after <= 4611686018427387904) ” &&
  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after) ”
  &&  (intArray.full arr n values)
) ∨
(
forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((Z.rem (Znth i values (0 : Int)) p) = (0 : Int))) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= keep)) (PreH15 : (keep <= 4611686018427387904)) (PreH16 : ((0 : Int) <= cutFresh)) (PreH17 : (cutFresh <= 4611686018427387904)) (PreH18 : ((0 : Int) <= cutAfterKeep)) (PreH19 : (cutAfterKeep <= 4611686018427387904)) (PreH20 : ((0 : Int) <= after)) (PreH21 : (after <= 4611686018427387904)) (PreH22 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  TT && emp 
|--
  “ ((0 : Int) = (ElemCost (b) (p) ((Znth i values (0 : Int))))) ”
  &&  emp
)

noncomputable def cost_for_prime_entail_wit_2_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((Z.rem (Znth i values (0 : Int)) p) = (0 : Int))) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= keep)) (PreH15 : (keep <= 4611686018427387904)) (PreH16 : ((0 : Int) <= cutFresh)) (PreH17 : (cutFresh <= 4611686018427387904)) (PreH18 : ((0 : Int) <= cutAfterKeep)) (PreH19 : (cutAfterKeep <= 4611686018427387904)) (PreH20 : ((0 : Int) <= after)) (PreH21 : (after <= 4611686018427387904)) (PreH22 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((0 : Int) = (ElemCost (b) (p) ((Znth i values (0 : Int)))))

noncomputable def cost_for_prime_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((Z.rem ((Znth i values (0 : Int)) - 1) p) = (0 : Int))) (PreH2 : ((Z.rem (Znth i values (0 : Int)) p) ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= keep)) (PreH16 : (keep <= 4611686018427387904)) (PreH17 : ((0 : Int) <= cutFresh)) (PreH18 : (cutFresh <= 4611686018427387904)) (PreH19 : ((0 : Int) <= cutAfterKeep)) (PreH20 : (cutAfterKeep <= 4611686018427387904)) (PreH21 : ((0 : Int) <= after)) (PreH22 : (after <= 4611686018427387904)) (PreH23 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  (intArray.full arr n values)
|--
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (2 <= p) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((Znth i values (0 : Int)) = (Znth i values (0 : Int))) ” &&
  “ (2 <= (Znth i values (0 : Int))) ” &&
  “ ((Znth i values (0 : Int)) <= 1000000000) ” &&
  “ (b = (ElemCost (b) (p) ((Znth i values (0 : Int))))) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 4611686018427387904) ” &&
  “ ((0 : Int) <= keep) ” &&
  “ (keep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutFresh) ” &&
  “ (cutFresh <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutAfterKeep) ” &&
  “ (cutAfterKeep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= after) ” &&
  “ (after <= 4611686018427387904) ” &&
  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after) ”
  &&  (intArray.full arr n values)
) ∨
(
forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((Z.rem ((Znth i values (0 : Int)) - 1) p) = (0 : Int))) (PreH2 : ((Z.rem (Znth i values (0 : Int)) p) ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= keep)) (PreH16 : (keep <= 4611686018427387904)) (PreH17 : ((0 : Int) <= cutFresh)) (PreH18 : (cutFresh <= 4611686018427387904)) (PreH19 : ((0 : Int) <= cutAfterKeep)) (PreH20 : (cutAfterKeep <= 4611686018427387904)) (PreH21 : ((0 : Int) <= after)) (PreH22 : (after <= 4611686018427387904)) (PreH23 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  TT && emp 
|--
  “ (b = (ElemCost (b) (p) ((Znth i values (0 : Int))))) ”
  &&  emp
)

noncomputable def cost_for_prime_entail_wit_2_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((Z.rem ((Znth i values (0 : Int)) - 1) p) = (0 : Int))) (PreH2 : ((Z.rem (Znth i values (0 : Int)) p) ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= keep)) (PreH16 : (keep <= 4611686018427387904)) (PreH17 : ((0 : Int) <= cutFresh)) (PreH18 : (cutFresh <= 4611686018427387904)) (PreH19 : ((0 : Int) <= cutAfterKeep)) (PreH20 : (cutAfterKeep <= 4611686018427387904)) (PreH21 : ((0 : Int) <= after)) (PreH22 : (after <= 4611686018427387904)) (PreH23 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  (b = (ElemCost (b) (p) ((Znth i values (0 : Int)))))

noncomputable def cost_for_prime_entail_wit_2_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((Z.rem ((Znth i values (0 : Int)) + 1) p) = (0 : Int))) (PreH2 : ((Z.rem ((Znth i values (0 : Int)) - 1) p) ≠ (0 : Int))) (PreH3 : ((Z.rem (Znth i values (0 : Int)) p) ≠ (0 : Int))) (PreH4 : (i < n)) (PreH5 : ((0 : Int) <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= keep)) (PreH17 : (keep <= 4611686018427387904)) (PreH18 : ((0 : Int) <= cutFresh)) (PreH19 : (cutFresh <= 4611686018427387904)) (PreH20 : ((0 : Int) <= cutAfterKeep)) (PreH21 : (cutAfterKeep <= 4611686018427387904)) (PreH22 : ((0 : Int) <= after)) (PreH23 : (after <= 4611686018427387904)) (PreH24 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  (intArray.full arr n values)
|--
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (2 <= p) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((Znth i values (0 : Int)) = (Znth i values (0 : Int))) ” &&
  “ (2 <= (Znth i values (0 : Int))) ” &&
  “ ((Znth i values (0 : Int)) <= 1000000000) ” &&
  “ (b = (ElemCost (b) (p) ((Znth i values (0 : Int))))) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 4611686018427387904) ” &&
  “ ((0 : Int) <= keep) ” &&
  “ (keep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutFresh) ” &&
  “ (cutFresh <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutAfterKeep) ” &&
  “ (cutAfterKeep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= after) ” &&
  “ (after <= 4611686018427387904) ” &&
  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after) ”
  &&  (intArray.full arr n values)
) ∨
(
forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((Z.rem ((Znth i values (0 : Int)) + 1) p) = (0 : Int))) (PreH2 : ((Z.rem ((Znth i values (0 : Int)) - 1) p) ≠ (0 : Int))) (PreH3 : ((Z.rem (Znth i values (0 : Int)) p) ≠ (0 : Int))) (PreH4 : (i < n)) (PreH5 : ((0 : Int) <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= keep)) (PreH17 : (keep <= 4611686018427387904)) (PreH18 : ((0 : Int) <= cutFresh)) (PreH19 : (cutFresh <= 4611686018427387904)) (PreH20 : ((0 : Int) <= cutAfterKeep)) (PreH21 : (cutAfterKeep <= 4611686018427387904)) (PreH22 : ((0 : Int) <= after)) (PreH23 : (after <= 4611686018427387904)) (PreH24 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  TT && emp 
|--
  “ (b = (ElemCost (b) (p) ((Znth i values (0 : Int))))) ”
  &&  emp
)

noncomputable def cost_for_prime_entail_wit_2_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((Z.rem ((Znth i values (0 : Int)) + 1) p) = (0 : Int))) (PreH2 : ((Z.rem ((Znth i values (0 : Int)) - 1) p) ≠ (0 : Int))) (PreH3 : ((Z.rem (Znth i values (0 : Int)) p) ≠ (0 : Int))) (PreH4 : (i < n)) (PreH5 : ((0 : Int) <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= keep)) (PreH17 : (keep <= 4611686018427387904)) (PreH18 : ((0 : Int) <= cutFresh)) (PreH19 : (cutFresh <= 4611686018427387904)) (PreH20 : ((0 : Int) <= cutAfterKeep)) (PreH21 : (cutAfterKeep <= 4611686018427387904)) (PreH22 : ((0 : Int) <= after)) (PreH23 : (after <= 4611686018427387904)) (PreH24 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  (b = (ElemCost (b) (p) ((Znth i values (0 : Int)))))

noncomputable def cost_for_prime_entail_wit_2_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((Z.rem ((Znth i values (0 : Int)) + 1) p) ≠ (0 : Int))) (PreH2 : ((Z.rem ((Znth i values (0 : Int)) - 1) p) ≠ (0 : Int))) (PreH3 : ((Z.rem (Znth i values (0 : Int)) p) ≠ (0 : Int))) (PreH4 : (i < n)) (PreH5 : ((0 : Int) <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= keep)) (PreH17 : (keep <= 4611686018427387904)) (PreH18 : ((0 : Int) <= cutFresh)) (PreH19 : (cutFresh <= 4611686018427387904)) (PreH20 : ((0 : Int) <= cutAfterKeep)) (PreH21 : (cutAfterKeep <= 4611686018427387904)) (PreH22 : ((0 : Int) <= after)) (PreH23 : (after <= 4611686018427387904)) (PreH24 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  (intArray.full arr n values)
|--
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (2 <= p) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((Znth i values (0 : Int)) = (Znth i values (0 : Int))) ” &&
  “ (2 <= (Znth i values (0 : Int))) ” &&
  “ ((Znth i values (0 : Int)) <= 1000000000) ” &&
  “ ((Z.shiftl 1 62) = (ElemCost (b) (p) ((Znth i values (0 : Int))))) ” &&
  “ ((0 : Int) <= (Z.shiftl 1 62)) ” &&
  “ ((Z.shiftl 1 62) <= 4611686018427387904) ” &&
  “ ((0 : Int) <= keep) ” &&
  “ (keep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutFresh) ” &&
  “ (cutFresh <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutAfterKeep) ” &&
  “ (cutAfterKeep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= after) ” &&
  “ (after <= 4611686018427387904) ” &&
  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after) ”
  &&  (intArray.full arr n values)
) ∨
(
forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((Z.rem ((Znth i values (0 : Int)) + 1) p) ≠ (0 : Int))) (PreH2 : ((Z.rem ((Znth i values (0 : Int)) - 1) p) ≠ (0 : Int))) (PreH3 : ((Z.rem (Znth i values (0 : Int)) p) ≠ (0 : Int))) (PreH4 : (i < n)) (PreH5 : ((0 : Int) <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= keep)) (PreH17 : (keep <= 4611686018427387904)) (PreH18 : ((0 : Int) <= cutFresh)) (PreH19 : (cutFresh <= 4611686018427387904)) (PreH20 : ((0 : Int) <= cutAfterKeep)) (PreH21 : (cutAfterKeep <= 4611686018427387904)) (PreH22 : ((0 : Int) <= after)) (PreH23 : (after <= 4611686018427387904)) (PreH24 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  TT && emp 
|--
  “ ((Z.shiftl 1 62) = (ElemCost (b) (p) ((Znth i values (0 : Int))))) ”
  &&  emp
)

noncomputable def cost_for_prime_entail_wit_2_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((Z.rem ((Znth i values (0 : Int)) + 1) p) ≠ (0 : Int))) (PreH2 : ((Z.rem ((Znth i values (0 : Int)) - 1) p) ≠ (0 : Int))) (PreH3 : ((Z.rem (Znth i values (0 : Int)) p) ≠ (0 : Int))) (PreH4 : (i < n)) (PreH5 : ((0 : Int) <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= keep)) (PreH17 : (keep <= 4611686018427387904)) (PreH18 : ((0 : Int) <= cutFresh)) (PreH19 : (cutFresh <= 4611686018427387904)) (PreH20 : ((0 : Int) <= cutAfterKeep)) (PreH21 : (cutAfterKeep <= 4611686018427387904)) (PreH22 : ((0 : Int) <= after)) (PreH23 : (after <= 4611686018427387904)) (PreH24 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((Z.shiftl 1 62) = (ElemCost (b) (p) ((Znth i values (0 : Int)))))

noncomputable def cost_for_prime_entail_wit_3_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (keep = (Z.shiftl 1 62))) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : ((0 : Int) <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : ((0 : Int) <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : ((0 : Int) <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : ((0 : Int) <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "nkeep" ) )) # Int64 |-> ((Z.shiftl 1 62)))
  ** (intArray.full arr n values)
|--
  “ (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost))) = ((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (2 <= p) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (2 <= v) ” &&
  “ (v <= 1000000000) ” &&
  “ (cost = (ElemCost (b) (p) (v))) ” &&
  “ ((0 : Int) <= cost) ” &&
  “ (cost <= 4611686018427387904) ” &&
  “ ((0 : Int) <= keep) ” &&
  “ (keep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutFresh) ” &&
  “ (cutFresh <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutAfterKeep) ” &&
  “ (cutAfterKeep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= after) ” &&
  “ (after <= 4611686018427387904) ” &&
  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after) ”
  &&  ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** (intArray.full arr n values)
) ∨
(
forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (keep = (Z.shiftl 1 62))) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : ((0 : Int) <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : ((0 : Int) <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : ((0 : Int) <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : ((0 : Int) <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  TT && emp 
|--
  “ ((Z.shiftl 1 62) = ((min (α := Int)) ((Z.shiftl 1 62)) (((Z.shiftl 1 62) + cost)))) ”
  &&  emp
)

noncomputable def cost_for_prime_entail_wit_3_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (keep = (Z.shiftl 1 62))) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : ((0 : Int) <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : ((0 : Int) <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : ((0 : Int) <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : ((0 : Int) <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((Z.shiftl 1 62) = ((min (α := Int)) ((Z.shiftl 1 62)) (((Z.shiftl 1 62) + cost))))

noncomputable def cost_for_prime_entail_wit_3_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cost = (Z.shiftl 1 62))) (PreH2 : (keep ≠ (Z.shiftl 1 62))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values (0 : Int)))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : ((0 : Int) <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : ((0 : Int) <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : ((0 : Int) <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : ((0 : Int) <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "nkeep" ) )) # Int64 |-> ((Z.shiftl 1 62)))
  ** (intArray.full arr n values)
|--
  “ (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost))) = ((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (2 <= p) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (2 <= v) ” &&
  “ (v <= 1000000000) ” &&
  “ (cost = (ElemCost (b) (p) (v))) ” &&
  “ ((0 : Int) <= cost) ” &&
  “ (cost <= 4611686018427387904) ” &&
  “ ((0 : Int) <= keep) ” &&
  “ (keep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutFresh) ” &&
  “ (cutFresh <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutAfterKeep) ” &&
  “ (cutAfterKeep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= after) ” &&
  “ (after <= 4611686018427387904) ” &&
  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after) ”
  &&  ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** (intArray.full arr n values)
) ∨
(
forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cost = (Z.shiftl 1 62))) (PreH2 : (keep ≠ (Z.shiftl 1 62))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values (0 : Int)))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : ((0 : Int) <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : ((0 : Int) <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : ((0 : Int) <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : ((0 : Int) <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  TT && emp 
|--
  “ ((Z.shiftl 1 62) = ((min (α := Int)) ((Z.shiftl 1 62)) ((keep + (Z.shiftl 1 62))))) ”
  &&  emp
)

noncomputable def cost_for_prime_entail_wit_3_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cost = (Z.shiftl 1 62))) (PreH2 : (keep ≠ (Z.shiftl 1 62))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values (0 : Int)))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : ((0 : Int) <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : ((0 : Int) <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : ((0 : Int) <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : ((0 : Int) <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((Z.shiftl 1 62) = ((min (α := Int)) ((Z.shiftl 1 62)) ((keep + (Z.shiftl 1 62)))))

noncomputable def cost_for_prime_entail_wit_3_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cost ≠ (Z.shiftl 1 62))) (PreH2 : (keep ≠ (Z.shiftl 1 62))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values (0 : Int)))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : ((0 : Int) <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : ((0 : Int) <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : ((0 : Int) <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : ((0 : Int) <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "nkeep" ) )) # Int64 |-> ((keep + cost)))
  ** (intArray.full arr n values)
|--
  “ (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost))) = ((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (2 <= p) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (2 <= v) ” &&
  “ (v <= 1000000000) ” &&
  “ (cost = (ElemCost (b) (p) (v))) ” &&
  “ ((0 : Int) <= cost) ” &&
  “ (cost <= 4611686018427387904) ” &&
  “ ((0 : Int) <= keep) ” &&
  “ (keep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutFresh) ” &&
  “ (cutFresh <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutAfterKeep) ” &&
  “ (cutAfterKeep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= after) ” &&
  “ (after <= 4611686018427387904) ” &&
  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after) ”
  &&  ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** (intArray.full arr n values)
) ∨
(
forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cost ≠ (Z.shiftl 1 62))) (PreH2 : (keep ≠ (Z.shiftl 1 62))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values (0 : Int)))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : ((0 : Int) <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : ((0 : Int) <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : ((0 : Int) <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : ((0 : Int) <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  TT && emp 
|--
  “ ((keep + cost) = ((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))) ”
  &&  emp
)

noncomputable def cost_for_prime_entail_wit_3_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cost ≠ (Z.shiftl 1 62))) (PreH2 : (keep ≠ (Z.shiftl 1 62))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values (0 : Int)))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : ((0 : Int) <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : ((0 : Int) <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : ((0 : Int) <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : ((0 : Int) <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((keep + cost) = ((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost))))

noncomputable def cost_for_prime_entail_wit_4_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cutFresh = (Z.shiftl 1 62))) (PreH2 : (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost))) = ((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost))))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values (0 : Int)))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : ((0 : Int) <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : ((0 : Int) <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : ((0 : Int) <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : ((0 : Int) <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "ncutFresh" ) )) # Int64 |-> ((Z.shiftl 1 62)))
  ** (intArray.full arr n values)
|--
  “ (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))) = ((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (2 <= p) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (2 <= v) ” &&
  “ (v <= 1000000000) ” &&
  “ (cost = (ElemCost (b) (p) (v))) ” &&
  “ ((0 : Int) <= cost) ” &&
  “ (cost <= 4611686018427387904) ” &&
  “ ((0 : Int) <= keep) ” &&
  “ (keep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutFresh) ” &&
  “ (cutFresh <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutAfterKeep) ” &&
  “ (cutAfterKeep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= after) ” &&
  “ (after <= 4611686018427387904) ” &&
  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after) ”
  &&  ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** (intArray.full arr n values)
) ∨
(
forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cutFresh = (Z.shiftl 1 62))) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : ((0 : Int) <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : ((0 : Int) <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : ((0 : Int) <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : ((0 : Int) <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  TT && emp 
|--
  “ ((Z.shiftl 1 62) = ((min (α := Int)) ((Z.shiftl 1 62)) (((Z.shiftl 1 62) + a)))) ”
  &&  emp
)

noncomputable def cost_for_prime_entail_wit_4_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cutFresh = (Z.shiftl 1 62))) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : ((0 : Int) <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : ((0 : Int) <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : ((0 : Int) <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : ((0 : Int) <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((Z.shiftl 1 62) = ((min (α := Int)) ((Z.shiftl 1 62)) (((Z.shiftl 1 62) + a))))

noncomputable def cost_for_prime_entail_wit_4_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cutFresh ≠ (Z.shiftl 1 62))) (PreH2 : (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost))) = ((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost))))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values (0 : Int)))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : ((0 : Int) <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : ((0 : Int) <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : ((0 : Int) <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : ((0 : Int) <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "ncutFresh" ) )) # Int64 |-> ((cutFresh + a)))
  ** (intArray.full arr n values)
|--
  “ (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))) = ((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (2 <= p) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (2 <= v) ” &&
  “ (v <= 1000000000) ” &&
  “ (cost = (ElemCost (b) (p) (v))) ” &&
  “ ((0 : Int) <= cost) ” &&
  “ (cost <= 4611686018427387904) ” &&
  “ ((0 : Int) <= keep) ” &&
  “ (keep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutFresh) ” &&
  “ (cutFresh <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutAfterKeep) ” &&
  “ (cutAfterKeep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= after) ” &&
  “ (after <= 4611686018427387904) ” &&
  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after) ”
  &&  ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** (intArray.full arr n values)
) ∨
(
forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cutFresh ≠ (Z.shiftl 1 62))) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : ((0 : Int) <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : ((0 : Int) <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : ((0 : Int) <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : ((0 : Int) <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  TT && emp 
|--
  “ ((cutFresh + a) = ((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))) ”
  &&  emp
)

noncomputable def cost_for_prime_entail_wit_4_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cutFresh ≠ (Z.shiftl 1 62))) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : ((0 : Int) <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : ((0 : Int) <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : ((0 : Int) <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : ((0 : Int) <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((cutFresh + a) = ((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))))

noncomputable def cost_for_prime_entail_wit_5_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((cutAfterKeep + a) < (keep + a))) (PreH2 : (cutAfterKeep ≠ (Z.shiftl 1 62))) (PreH3 : (keep ≠ (Z.shiftl 1 62))) (PreH4 : (i > (0 : Int))) (PreH5 : (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))) = ((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))))) (PreH6 : ((0 : Int) <= a)) (PreH7 : (a <= 1000000000)) (PreH8 : ((0 : Int) <= b)) (PreH9 : (b <= 1000000000)) (PreH10 : (1 <= n)) (PreH11 : (n <= 1000000)) (PreH12 : (n = ((@Zlength Int) (values)))) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH14 : (2 <= p)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : (v = (Znth i values (0 : Int)))) (PreH18 : (2 <= v)) (PreH19 : (v <= 1000000000)) (PreH20 : (cost = (ElemCost (b) (p) (v)))) (PreH21 : ((0 : Int) <= cost)) (PreH22 : (cost <= 4611686018427387904)) (PreH23 : ((0 : Int) <= keep)) (PreH24 : (keep <= 4611686018427387904)) (PreH25 : ((0 : Int) <= cutFresh)) (PreH26 : (cutFresh <= 4611686018427387904)) (PreH27 : ((0 : Int) <= cutAfterKeep)) (PreH28 : (cutAfterKeep <= 4611686018427387904)) (PreH29 : ((0 : Int) <= after)) (PreH30 : (after <= 4611686018427387904)) (PreH31 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "ncutAfterKeep" ) )) # Int64 |-> ((cutAfterKeep + a)))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** (intArray.full arr n values)
|--
  “ (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62))))))))) = ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (2 <= p) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (2 <= v) ” &&
  “ (v <= 1000000000) ” &&
  “ (cost = (ElemCost (b) (p) (v))) ” &&
  “ ((0 : Int) <= cost) ” &&
  “ (cost <= 4611686018427387904) ” &&
  “ ((0 : Int) <= keep) ” &&
  “ (keep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutFresh) ” &&
  “ (cutFresh <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutAfterKeep) ” &&
  “ (cutAfterKeep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= after) ” &&
  “ (after <= 4611686018427387904) ” &&
  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after) ”
  &&  ((( &( "ncutAfterKeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** (intArray.full arr n values)
) ∨
(
forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((cutAfterKeep + a) < (keep + a))) (PreH2 : (cutAfterKeep ≠ (Z.shiftl 1 62))) (PreH3 : (keep ≠ (Z.shiftl 1 62))) (PreH4 : (i > (0 : Int))) (PreH5 : ((0 : Int) <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (v = (Znth i values (0 : Int)))) (PreH17 : (2 <= v)) (PreH18 : (v <= 1000000000)) (PreH19 : (cost = (ElemCost (b) (p) (v)))) (PreH20 : ((0 : Int) <= cost)) (PreH21 : (cost <= 4611686018427387904)) (PreH22 : ((0 : Int) <= keep)) (PreH23 : (keep <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutFresh)) (PreH25 : (cutFresh <= 4611686018427387904)) (PreH26 : ((0 : Int) <= cutAfterKeep)) (PreH27 : (cutAfterKeep <= 4611686018427387904)) (PreH28 : ((0 : Int) <= after)) (PreH29 : (after <= 4611686018427387904)) (PreH30 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  TT && emp 
|--
  “ ((cutAfterKeep + a) = ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))) ”
  &&  emp
)

noncomputable def cost_for_prime_entail_wit_5_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((cutAfterKeep + a) < (keep + a))) (PreH2 : (cutAfterKeep ≠ (Z.shiftl 1 62))) (PreH3 : (keep ≠ (Z.shiftl 1 62))) (PreH4 : (i > (0 : Int))) (PreH5 : ((0 : Int) <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (v = (Znth i values (0 : Int)))) (PreH17 : (2 <= v)) (PreH18 : (v <= 1000000000)) (PreH19 : (cost = (ElemCost (b) (p) (v)))) (PreH20 : ((0 : Int) <= cost)) (PreH21 : (cost <= 4611686018427387904)) (PreH22 : ((0 : Int) <= keep)) (PreH23 : (keep <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutFresh)) (PreH25 : (cutFresh <= 4611686018427387904)) (PreH26 : ((0 : Int) <= cutAfterKeep)) (PreH27 : (cutAfterKeep <= 4611686018427387904)) (PreH28 : ((0 : Int) <= after)) (PreH29 : (after <= 4611686018427387904)) (PreH30 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((cutAfterKeep + a) = ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62))))))))))

noncomputable def cost_for_prime_entail_wit_5_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((cutAfterKeep + a) < (Z.shiftl 1 62))) (PreH2 : (cutAfterKeep ≠ (Z.shiftl 1 62))) (PreH3 : (i <= (0 : Int))) (PreH4 : (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))) = ((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))))) (PreH5 : ((0 : Int) <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (v = (Znth i values (0 : Int)))) (PreH17 : (2 <= v)) (PreH18 : (v <= 1000000000)) (PreH19 : (cost = (ElemCost (b) (p) (v)))) (PreH20 : ((0 : Int) <= cost)) (PreH21 : (cost <= 4611686018427387904)) (PreH22 : ((0 : Int) <= keep)) (PreH23 : (keep <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutFresh)) (PreH25 : (cutFresh <= 4611686018427387904)) (PreH26 : ((0 : Int) <= cutAfterKeep)) (PreH27 : (cutAfterKeep <= 4611686018427387904)) (PreH28 : ((0 : Int) <= after)) (PreH29 : (after <= 4611686018427387904)) (PreH30 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "ncutAfterKeep" ) )) # Int64 |-> ((cutAfterKeep + a)))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** (intArray.full arr n values)
|--
  “ (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62))))))))) = ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (2 <= p) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (2 <= v) ” &&
  “ (v <= 1000000000) ” &&
  “ (cost = (ElemCost (b) (p) (v))) ” &&
  “ ((0 : Int) <= cost) ” &&
  “ (cost <= 4611686018427387904) ” &&
  “ ((0 : Int) <= keep) ” &&
  “ (keep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutFresh) ” &&
  “ (cutFresh <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutAfterKeep) ” &&
  “ (cutAfterKeep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= after) ” &&
  “ (after <= 4611686018427387904) ” &&
  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after) ”
  &&  ((( &( "ncutAfterKeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** (intArray.full arr n values)
) ∨
(
forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((cutAfterKeep + a) < (Z.shiftl 1 62))) (PreH2 : (cutAfterKeep ≠ (Z.shiftl 1 62))) (PreH3 : (i <= (0 : Int))) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values (0 : Int)))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : ((0 : Int) <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : ((0 : Int) <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : ((0 : Int) <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : ((0 : Int) <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  TT && emp 
|--
  “ ((cutAfterKeep + a) = ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))) ”
  &&  emp
)

noncomputable def cost_for_prime_entail_wit_5_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((cutAfterKeep + a) < (Z.shiftl 1 62))) (PreH2 : (cutAfterKeep ≠ (Z.shiftl 1 62))) (PreH3 : (i <= (0 : Int))) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values (0 : Int)))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : ((0 : Int) <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : ((0 : Int) <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : ((0 : Int) <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : ((0 : Int) <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((cutAfterKeep + a) = ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62))))))))))

noncomputable def cost_for_prime_entail_wit_5_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((cutAfterKeep + a) < (Z.shiftl 1 62))) (PreH2 : (cutAfterKeep ≠ (Z.shiftl 1 62))) (PreH3 : (keep = (Z.shiftl 1 62))) (PreH4 : (i > (0 : Int))) (PreH5 : (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))) = ((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))))) (PreH6 : ((0 : Int) <= a)) (PreH7 : (a <= 1000000000)) (PreH8 : ((0 : Int) <= b)) (PreH9 : (b <= 1000000000)) (PreH10 : (1 <= n)) (PreH11 : (n <= 1000000)) (PreH12 : (n = ((@Zlength Int) (values)))) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH14 : (2 <= p)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : (v = (Znth i values (0 : Int)))) (PreH18 : (2 <= v)) (PreH19 : (v <= 1000000000)) (PreH20 : (cost = (ElemCost (b) (p) (v)))) (PreH21 : ((0 : Int) <= cost)) (PreH22 : (cost <= 4611686018427387904)) (PreH23 : ((0 : Int) <= keep)) (PreH24 : (keep <= 4611686018427387904)) (PreH25 : ((0 : Int) <= cutFresh)) (PreH26 : (cutFresh <= 4611686018427387904)) (PreH27 : ((0 : Int) <= cutAfterKeep)) (PreH28 : (cutAfterKeep <= 4611686018427387904)) (PreH29 : ((0 : Int) <= after)) (PreH30 : (after <= 4611686018427387904)) (PreH31 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "ncutAfterKeep" ) )) # Int64 |-> ((cutAfterKeep + a)))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** (intArray.full arr n values)
|--
  “ (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62))))))))) = ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (2 <= p) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (2 <= v) ” &&
  “ (v <= 1000000000) ” &&
  “ (cost = (ElemCost (b) (p) (v))) ” &&
  “ ((0 : Int) <= cost) ” &&
  “ (cost <= 4611686018427387904) ” &&
  “ ((0 : Int) <= keep) ” &&
  “ (keep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutFresh) ” &&
  “ (cutFresh <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutAfterKeep) ” &&
  “ (cutAfterKeep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= after) ” &&
  “ (after <= 4611686018427387904) ” &&
  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after) ”
  &&  ((( &( "ncutAfterKeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** (intArray.full arr n values)
) ∨
(
forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((cutAfterKeep + a) < (Z.shiftl 1 62))) (PreH2 : (cutAfterKeep ≠ (Z.shiftl 1 62))) (PreH3 : (keep = (Z.shiftl 1 62))) (PreH4 : (i > (0 : Int))) (PreH5 : ((0 : Int) <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (v = (Znth i values (0 : Int)))) (PreH17 : (2 <= v)) (PreH18 : (v <= 1000000000)) (PreH19 : (cost = (ElemCost (b) (p) (v)))) (PreH20 : ((0 : Int) <= cost)) (PreH21 : (cost <= 4611686018427387904)) (PreH22 : ((0 : Int) <= keep)) (PreH23 : (keep <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutFresh)) (PreH25 : (cutFresh <= 4611686018427387904)) (PreH26 : ((0 : Int) <= cutAfterKeep)) (PreH27 : (cutAfterKeep <= 4611686018427387904)) (PreH28 : ((0 : Int) <= after)) (PreH29 : (after <= 4611686018427387904)) (PreH30 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  TT && emp 
|--
  “ ((cutAfterKeep + a) = ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) (((Z.shiftl 1 62) + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))) ”
  &&  emp
)

noncomputable def cost_for_prime_entail_wit_5_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((cutAfterKeep + a) < (Z.shiftl 1 62))) (PreH2 : (cutAfterKeep ≠ (Z.shiftl 1 62))) (PreH3 : (keep = (Z.shiftl 1 62))) (PreH4 : (i > (0 : Int))) (PreH5 : ((0 : Int) <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (v = (Znth i values (0 : Int)))) (PreH17 : (2 <= v)) (PreH18 : (v <= 1000000000)) (PreH19 : (cost = (ElemCost (b) (p) (v)))) (PreH20 : ((0 : Int) <= cost)) (PreH21 : (cost <= 4611686018427387904)) (PreH22 : ((0 : Int) <= keep)) (PreH23 : (keep <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutFresh)) (PreH25 : (cutFresh <= 4611686018427387904)) (PreH26 : ((0 : Int) <= cutAfterKeep)) (PreH27 : (cutAfterKeep <= 4611686018427387904)) (PreH28 : ((0 : Int) <= after)) (PreH29 : (after <= 4611686018427387904)) (PreH30 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((cutAfterKeep + a) = ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) (((Z.shiftl 1 62) + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62))))))))))

noncomputable def cost_for_prime_entail_wit_5_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cutAfterKeep = (Z.shiftl 1 62))) (PreH2 : (keep = (Z.shiftl 1 62))) (PreH3 : (i > (0 : Int))) (PreH4 : (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))) = ((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))))) (PreH5 : ((0 : Int) <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (v = (Znth i values (0 : Int)))) (PreH17 : (2 <= v)) (PreH18 : (v <= 1000000000)) (PreH19 : (cost = (ElemCost (b) (p) (v)))) (PreH20 : ((0 : Int) <= cost)) (PreH21 : (cost <= 4611686018427387904)) (PreH22 : ((0 : Int) <= keep)) (PreH23 : (keep <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutFresh)) (PreH25 : (cutFresh <= 4611686018427387904)) (PreH26 : ((0 : Int) <= cutAfterKeep)) (PreH27 : (cutAfterKeep <= 4611686018427387904)) (PreH28 : ((0 : Int) <= after)) (PreH29 : (after <= 4611686018427387904)) (PreH30 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "ncutAfterKeep" ) )) # Int64 |-> ((Z.shiftl 1 62)))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** (intArray.full arr n values)
|--
  “ (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62))))))))) = ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (2 <= p) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (2 <= v) ” &&
  “ (v <= 1000000000) ” &&
  “ (cost = (ElemCost (b) (p) (v))) ” &&
  “ ((0 : Int) <= cost) ” &&
  “ (cost <= 4611686018427387904) ” &&
  “ ((0 : Int) <= keep) ” &&
  “ (keep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutFresh) ” &&
  “ (cutFresh <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutAfterKeep) ” &&
  “ (cutAfterKeep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= after) ” &&
  “ (after <= 4611686018427387904) ” &&
  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after) ”
  &&  ((( &( "ncutAfterKeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** (intArray.full arr n values)
) ∨
(
forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cutAfterKeep = (Z.shiftl 1 62))) (PreH2 : (keep = (Z.shiftl 1 62))) (PreH3 : (i > (0 : Int))) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values (0 : Int)))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : ((0 : Int) <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : ((0 : Int) <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : ((0 : Int) <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : ((0 : Int) <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  TT && emp 
|--
  “ ((Z.shiftl 1 62) = ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) (((Z.shiftl 1 62) + a)) (((max (α := Int)) (((Z.shiftl 1 62) + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))) ”
  &&  emp
)

noncomputable def cost_for_prime_entail_wit_5_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cutAfterKeep = (Z.shiftl 1 62))) (PreH2 : (keep = (Z.shiftl 1 62))) (PreH3 : (i > (0 : Int))) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values (0 : Int)))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : ((0 : Int) <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : ((0 : Int) <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : ((0 : Int) <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : ((0 : Int) <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((Z.shiftl 1 62) = ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) (((Z.shiftl 1 62) + a)) (((max (α := Int)) (((Z.shiftl 1 62) + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62))))))))))

noncomputable def cost_for_prime_entail_wit_5_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cutAfterKeep = (Z.shiftl 1 62))) (PreH2 : (i <= (0 : Int))) (PreH3 : (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))) = ((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))))) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values (0 : Int)))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : ((0 : Int) <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : ((0 : Int) <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : ((0 : Int) <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : ((0 : Int) <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "ncutAfterKeep" ) )) # Int64 |-> ((Z.shiftl 1 62)))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** (intArray.full arr n values)
|--
  “ (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62))))))))) = ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (2 <= p) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (2 <= v) ” &&
  “ (v <= 1000000000) ” &&
  “ (cost = (ElemCost (b) (p) (v))) ” &&
  “ ((0 : Int) <= cost) ” &&
  “ (cost <= 4611686018427387904) ” &&
  “ ((0 : Int) <= keep) ” &&
  “ (keep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutFresh) ” &&
  “ (cutFresh <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutAfterKeep) ” &&
  “ (cutAfterKeep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= after) ” &&
  “ (after <= 4611686018427387904) ” &&
  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after) ”
  &&  ((( &( "ncutAfterKeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** (intArray.full arr n values)
) ∨
(
forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cutAfterKeep = (Z.shiftl 1 62))) (PreH2 : (i <= (0 : Int))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values (0 : Int)))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : ((0 : Int) <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : ((0 : Int) <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : ((0 : Int) <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : ((0 : Int) <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  TT && emp 
|--
  “ ((Z.shiftl 1 62) = ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) (((Z.shiftl 1 62) + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))) ”
  &&  emp
)

noncomputable def cost_for_prime_entail_wit_5_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cutAfterKeep = (Z.shiftl 1 62))) (PreH2 : (i <= (0 : Int))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values (0 : Int)))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : ((0 : Int) <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : ((0 : Int) <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : ((0 : Int) <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : ((0 : Int) <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((Z.shiftl 1 62) = ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) (((Z.shiftl 1 62) + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62))))))))))

noncomputable def cost_for_prime_entail_wit_5_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cutAfterKeep = (Z.shiftl 1 62))) (PreH2 : (keep ≠ (Z.shiftl 1 62))) (PreH3 : (i > (0 : Int))) (PreH4 : (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))) = ((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))))) (PreH5 : ((0 : Int) <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (v = (Znth i values (0 : Int)))) (PreH17 : (2 <= v)) (PreH18 : (v <= 1000000000)) (PreH19 : (cost = (ElemCost (b) (p) (v)))) (PreH20 : ((0 : Int) <= cost)) (PreH21 : (cost <= 4611686018427387904)) (PreH22 : ((0 : Int) <= keep)) (PreH23 : (keep <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutFresh)) (PreH25 : (cutFresh <= 4611686018427387904)) (PreH26 : ((0 : Int) <= cutAfterKeep)) (PreH27 : (cutAfterKeep <= 4611686018427387904)) (PreH28 : ((0 : Int) <= after)) (PreH29 : (after <= 4611686018427387904)) (PreH30 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "ncutAfterKeep" ) )) # Int64 |-> ((keep + a)))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** (intArray.full arr n values)
|--
  “ (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62))))))))) = ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (2 <= p) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (2 <= v) ” &&
  “ (v <= 1000000000) ” &&
  “ (cost = (ElemCost (b) (p) (v))) ” &&
  “ ((0 : Int) <= cost) ” &&
  “ (cost <= 4611686018427387904) ” &&
  “ ((0 : Int) <= keep) ” &&
  “ (keep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutFresh) ” &&
  “ (cutFresh <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutAfterKeep) ” &&
  “ (cutAfterKeep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= after) ” &&
  “ (after <= 4611686018427387904) ” &&
  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after) ”
  &&  ((( &( "ncutAfterKeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** (intArray.full arr n values)
) ∨
(
forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cutAfterKeep = (Z.shiftl 1 62))) (PreH2 : (keep ≠ (Z.shiftl 1 62))) (PreH3 : (i > (0 : Int))) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values (0 : Int)))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : ((0 : Int) <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : ((0 : Int) <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : ((0 : Int) <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : ((0 : Int) <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  TT && emp 
|--
  “ ((keep + a) = ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) (((Z.shiftl 1 62) + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))) ”
  &&  emp
)

noncomputable def cost_for_prime_entail_wit_5_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cutAfterKeep = (Z.shiftl 1 62))) (PreH2 : (keep ≠ (Z.shiftl 1 62))) (PreH3 : (i > (0 : Int))) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values (0 : Int)))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : ((0 : Int) <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : ((0 : Int) <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : ((0 : Int) <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : ((0 : Int) <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((keep + a) = ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) (((Z.shiftl 1 62) + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62))))))))))

noncomputable def cost_for_prime_entail_wit_5_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((cutAfterKeep + a) >= (keep + a))) (PreH2 : (cutAfterKeep ≠ (Z.shiftl 1 62))) (PreH3 : (keep ≠ (Z.shiftl 1 62))) (PreH4 : (i > (0 : Int))) (PreH5 : (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))) = ((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))))) (PreH6 : ((0 : Int) <= a)) (PreH7 : (a <= 1000000000)) (PreH8 : ((0 : Int) <= b)) (PreH9 : (b <= 1000000000)) (PreH10 : (1 <= n)) (PreH11 : (n <= 1000000)) (PreH12 : (n = ((@Zlength Int) (values)))) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH14 : (2 <= p)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : (v = (Znth i values (0 : Int)))) (PreH18 : (2 <= v)) (PreH19 : (v <= 1000000000)) (PreH20 : (cost = (ElemCost (b) (p) (v)))) (PreH21 : ((0 : Int) <= cost)) (PreH22 : (cost <= 4611686018427387904)) (PreH23 : ((0 : Int) <= keep)) (PreH24 : (keep <= 4611686018427387904)) (PreH25 : ((0 : Int) <= cutFresh)) (PreH26 : (cutFresh <= 4611686018427387904)) (PreH27 : ((0 : Int) <= cutAfterKeep)) (PreH28 : (cutAfterKeep <= 4611686018427387904)) (PreH29 : ((0 : Int) <= after)) (PreH30 : (after <= 4611686018427387904)) (PreH31 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "ncutAfterKeep" ) )) # Int64 |-> ((keep + a)))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** (intArray.full arr n values)
|--
  “ (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62))))))))) = ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (2 <= p) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (2 <= v) ” &&
  “ (v <= 1000000000) ” &&
  “ (cost = (ElemCost (b) (p) (v))) ” &&
  “ ((0 : Int) <= cost) ” &&
  “ (cost <= 4611686018427387904) ” &&
  “ ((0 : Int) <= keep) ” &&
  “ (keep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutFresh) ” &&
  “ (cutFresh <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutAfterKeep) ” &&
  “ (cutAfterKeep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= after) ” &&
  “ (after <= 4611686018427387904) ” &&
  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after) ”
  &&  ((( &( "ncutAfterKeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** (intArray.full arr n values)
) ∨
(
forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((cutAfterKeep + a) >= (keep + a))) (PreH2 : (cutAfterKeep ≠ (Z.shiftl 1 62))) (PreH3 : (keep ≠ (Z.shiftl 1 62))) (PreH4 : (i > (0 : Int))) (PreH5 : ((0 : Int) <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (v = (Znth i values (0 : Int)))) (PreH17 : (2 <= v)) (PreH18 : (v <= 1000000000)) (PreH19 : (cost = (ElemCost (b) (p) (v)))) (PreH20 : ((0 : Int) <= cost)) (PreH21 : (cost <= 4611686018427387904)) (PreH22 : ((0 : Int) <= keep)) (PreH23 : (keep <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutFresh)) (PreH25 : (cutFresh <= 4611686018427387904)) (PreH26 : ((0 : Int) <= cutAfterKeep)) (PreH27 : (cutAfterKeep <= 4611686018427387904)) (PreH28 : ((0 : Int) <= after)) (PreH29 : (after <= 4611686018427387904)) (PreH30 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  TT && emp 
|--
  “ ((keep + a) = ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))) ”
  &&  emp
)

noncomputable def cost_for_prime_entail_wit_5_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((cutAfterKeep + a) >= (keep + a))) (PreH2 : (cutAfterKeep ≠ (Z.shiftl 1 62))) (PreH3 : (keep ≠ (Z.shiftl 1 62))) (PreH4 : (i > (0 : Int))) (PreH5 : ((0 : Int) <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (v = (Znth i values (0 : Int)))) (PreH17 : (2 <= v)) (PreH18 : (v <= 1000000000)) (PreH19 : (cost = (ElemCost (b) (p) (v)))) (PreH20 : ((0 : Int) <= cost)) (PreH21 : (cost <= 4611686018427387904)) (PreH22 : ((0 : Int) <= keep)) (PreH23 : (keep <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutFresh)) (PreH25 : (cutFresh <= 4611686018427387904)) (PreH26 : ((0 : Int) <= cutAfterKeep)) (PreH27 : (cutAfterKeep <= 4611686018427387904)) (PreH28 : ((0 : Int) <= after)) (PreH29 : (after <= 4611686018427387904)) (PreH30 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((keep + a) = ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62))))))))))

noncomputable def cost_for_prime_entail_wit_5_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((cutAfterKeep + a) >= (Z.shiftl 1 62))) (PreH2 : (cutAfterKeep ≠ (Z.shiftl 1 62))) (PreH3 : (i <= (0 : Int))) (PreH4 : (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))) = ((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))))) (PreH5 : ((0 : Int) <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (v = (Znth i values (0 : Int)))) (PreH17 : (2 <= v)) (PreH18 : (v <= 1000000000)) (PreH19 : (cost = (ElemCost (b) (p) (v)))) (PreH20 : ((0 : Int) <= cost)) (PreH21 : (cost <= 4611686018427387904)) (PreH22 : ((0 : Int) <= keep)) (PreH23 : (keep <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutFresh)) (PreH25 : (cutFresh <= 4611686018427387904)) (PreH26 : ((0 : Int) <= cutAfterKeep)) (PreH27 : (cutAfterKeep <= 4611686018427387904)) (PreH28 : ((0 : Int) <= after)) (PreH29 : (after <= 4611686018427387904)) (PreH30 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "ncutAfterKeep" ) )) # Int64 |-> ((Z.shiftl 1 62)))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** (intArray.full arr n values)
|--
  “ (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62))))))))) = ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (2 <= p) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (2 <= v) ” &&
  “ (v <= 1000000000) ” &&
  “ (cost = (ElemCost (b) (p) (v))) ” &&
  “ ((0 : Int) <= cost) ” &&
  “ (cost <= 4611686018427387904) ” &&
  “ ((0 : Int) <= keep) ” &&
  “ (keep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutFresh) ” &&
  “ (cutFresh <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutAfterKeep) ” &&
  “ (cutAfterKeep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= after) ” &&
  “ (after <= 4611686018427387904) ” &&
  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after) ”
  &&  ((( &( "ncutAfterKeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** (intArray.full arr n values)
) ∨
(
forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((cutAfterKeep + a) >= (Z.shiftl 1 62))) (PreH2 : (cutAfterKeep ≠ (Z.shiftl 1 62))) (PreH3 : (i <= (0 : Int))) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values (0 : Int)))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : ((0 : Int) <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : ((0 : Int) <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : ((0 : Int) <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : ((0 : Int) <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  TT && emp 
|--
  “ ((Z.shiftl 1 62) = ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))) ”
  &&  emp
)

noncomputable def cost_for_prime_entail_wit_5_8_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((cutAfterKeep + a) >= (Z.shiftl 1 62))) (PreH2 : (cutAfterKeep ≠ (Z.shiftl 1 62))) (PreH3 : (i <= (0 : Int))) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values (0 : Int)))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : ((0 : Int) <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : ((0 : Int) <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : ((0 : Int) <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : ((0 : Int) <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((Z.shiftl 1 62) = ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62))))))))))

noncomputable def cost_for_prime_entail_wit_5_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((cutAfterKeep + a) >= (Z.shiftl 1 62))) (PreH2 : (cutAfterKeep ≠ (Z.shiftl 1 62))) (PreH3 : (keep = (Z.shiftl 1 62))) (PreH4 : (i > (0 : Int))) (PreH5 : (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))) = ((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))))) (PreH6 : ((0 : Int) <= a)) (PreH7 : (a <= 1000000000)) (PreH8 : ((0 : Int) <= b)) (PreH9 : (b <= 1000000000)) (PreH10 : (1 <= n)) (PreH11 : (n <= 1000000)) (PreH12 : (n = ((@Zlength Int) (values)))) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH14 : (2 <= p)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : (v = (Znth i values (0 : Int)))) (PreH18 : (2 <= v)) (PreH19 : (v <= 1000000000)) (PreH20 : (cost = (ElemCost (b) (p) (v)))) (PreH21 : ((0 : Int) <= cost)) (PreH22 : (cost <= 4611686018427387904)) (PreH23 : ((0 : Int) <= keep)) (PreH24 : (keep <= 4611686018427387904)) (PreH25 : ((0 : Int) <= cutFresh)) (PreH26 : (cutFresh <= 4611686018427387904)) (PreH27 : ((0 : Int) <= cutAfterKeep)) (PreH28 : (cutAfterKeep <= 4611686018427387904)) (PreH29 : ((0 : Int) <= after)) (PreH30 : (after <= 4611686018427387904)) (PreH31 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "ncutAfterKeep" ) )) # Int64 |-> ((Z.shiftl 1 62)))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** (intArray.full arr n values)
|--
  “ (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62))))))))) = ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (2 <= p) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (2 <= v) ” &&
  “ (v <= 1000000000) ” &&
  “ (cost = (ElemCost (b) (p) (v))) ” &&
  “ ((0 : Int) <= cost) ” &&
  “ (cost <= 4611686018427387904) ” &&
  “ ((0 : Int) <= keep) ” &&
  “ (keep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutFresh) ” &&
  “ (cutFresh <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutAfterKeep) ” &&
  “ (cutAfterKeep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= after) ” &&
  “ (after <= 4611686018427387904) ” &&
  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after) ”
  &&  ((( &( "ncutAfterKeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** (intArray.full arr n values)
) ∨
(
forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((cutAfterKeep + a) >= (Z.shiftl 1 62))) (PreH2 : (cutAfterKeep ≠ (Z.shiftl 1 62))) (PreH3 : (keep = (Z.shiftl 1 62))) (PreH4 : (i > (0 : Int))) (PreH5 : ((0 : Int) <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (v = (Znth i values (0 : Int)))) (PreH17 : (2 <= v)) (PreH18 : (v <= 1000000000)) (PreH19 : (cost = (ElemCost (b) (p) (v)))) (PreH20 : ((0 : Int) <= cost)) (PreH21 : (cost <= 4611686018427387904)) (PreH22 : ((0 : Int) <= keep)) (PreH23 : (keep <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutFresh)) (PreH25 : (cutFresh <= 4611686018427387904)) (PreH26 : ((0 : Int) <= cutAfterKeep)) (PreH27 : (cutAfterKeep <= 4611686018427387904)) (PreH28 : ((0 : Int) <= after)) (PreH29 : (after <= 4611686018427387904)) (PreH30 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  TT && emp 
|--
  “ ((Z.shiftl 1 62) = ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) (((Z.shiftl 1 62) + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))) ”
  &&  emp
)

noncomputable def cost_for_prime_entail_wit_5_9_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((cutAfterKeep + a) >= (Z.shiftl 1 62))) (PreH2 : (cutAfterKeep ≠ (Z.shiftl 1 62))) (PreH3 : (keep = (Z.shiftl 1 62))) (PreH4 : (i > (0 : Int))) (PreH5 : ((0 : Int) <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (v = (Znth i values (0 : Int)))) (PreH17 : (2 <= v)) (PreH18 : (v <= 1000000000)) (PreH19 : (cost = (ElemCost (b) (p) (v)))) (PreH20 : ((0 : Int) <= cost)) (PreH21 : (cost <= 4611686018427387904)) (PreH22 : ((0 : Int) <= keep)) (PreH23 : (keep <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutFresh)) (PreH25 : (cutFresh <= 4611686018427387904)) (PreH26 : ((0 : Int) <= cutAfterKeep)) (PreH27 : (cutAfterKeep <= 4611686018427387904)) (PreH28 : ((0 : Int) <= after)) (PreH29 : (after <= 4611686018427387904)) (PreH30 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((Z.shiftl 1 62) = ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) (((Z.shiftl 1 62) + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62))))))))))

noncomputable def cost_for_prime_entail_wit_6_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cutFresh < cutAfterKeep)) (PreH2 : (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62))))))))) = ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62))))))))))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values (0 : Int)))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : ((0 : Int) <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : ((0 : Int) <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : ((0 : Int) <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : ((0 : Int) <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "best_prev_cut" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** (intArray.full arr n values)
|--
  “ (((min (α := Int)) (cutFresh) (cutAfterKeep)) = ((min (α := Int)) (cutFresh) (cutAfterKeep))) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (2 <= p) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (2 <= v) ” &&
  “ (v <= 1000000000) ” &&
  “ (cost = (ElemCost (b) (p) (v))) ” &&
  “ ((0 : Int) <= cost) ” &&
  “ (cost <= 4611686018427387904) ” &&
  “ ((0 : Int) <= keep) ” &&
  “ (keep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutFresh) ” &&
  “ (cutFresh <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutAfterKeep) ” &&
  “ (cutAfterKeep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= after) ” &&
  “ (after <= 4611686018427387904) ” &&
  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after) ”
  &&  ((( &( "best_prev_cut" ) )) # Int64 |-> (((min (α := Int)) (cutFresh) (cutAfterKeep))))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** (intArray.full arr n values)
) ∨
(
forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cutFresh < cutAfterKeep)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : ((0 : Int) <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : ((0 : Int) <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : ((0 : Int) <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : ((0 : Int) <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  TT && emp 
|--
  “ (cutFresh = ((min (α := Int)) (cutFresh) (cutAfterKeep))) ”
  &&  emp
)

noncomputable def cost_for_prime_entail_wit_6_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cutFresh < cutAfterKeep)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : ((0 : Int) <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : ((0 : Int) <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : ((0 : Int) <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : ((0 : Int) <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  (cutFresh = ((min (α := Int)) (cutFresh) (cutAfterKeep)))

noncomputable def cost_for_prime_entail_wit_6_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cutFresh >= cutAfterKeep)) (PreH2 : (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62))))))))) = ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62))))))))))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values (0 : Int)))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : ((0 : Int) <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : ((0 : Int) <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : ((0 : Int) <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : ((0 : Int) <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "best_prev_cut" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** (intArray.full arr n values)
|--
  “ (((min (α := Int)) (cutFresh) (cutAfterKeep)) = ((min (α := Int)) (cutFresh) (cutAfterKeep))) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (2 <= p) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (2 <= v) ” &&
  “ (v <= 1000000000) ” &&
  “ (cost = (ElemCost (b) (p) (v))) ” &&
  “ ((0 : Int) <= cost) ” &&
  “ (cost <= 4611686018427387904) ” &&
  “ ((0 : Int) <= keep) ” &&
  “ (keep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutFresh) ” &&
  “ (cutFresh <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutAfterKeep) ” &&
  “ (cutAfterKeep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= after) ” &&
  “ (after <= 4611686018427387904) ” &&
  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after) ”
  &&  ((( &( "best_prev_cut" ) )) # Int64 |-> (((min (α := Int)) (cutFresh) (cutAfterKeep))))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** (intArray.full arr n values)
) ∨
(
forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cutFresh >= cutAfterKeep)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : ((0 : Int) <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : ((0 : Int) <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : ((0 : Int) <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : ((0 : Int) <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  TT && emp 
|--
  “ (cutAfterKeep = ((min (α := Int)) (cutFresh) (cutAfterKeep))) ”
  &&  emp
)

noncomputable def cost_for_prime_entail_wit_6_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cutFresh >= cutAfterKeep)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : ((0 : Int) <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : ((0 : Int) <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : ((0 : Int) <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : ((0 : Int) <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  (cutAfterKeep = ((min (α := Int)) (cutFresh) (cutAfterKeep)))

noncomputable def cost_for_prime_entail_wit_7_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((after + cost) < (((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost))) (PreH2 : (after ≠ (Z.shiftl 1 62))) (PreH3 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) ≠ (Z.shiftl 1 62))) (PreH4 : (cost ≠ (Z.shiftl 1 62))) (PreH5 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) = ((min (α := Int)) (cutFresh) (cutAfterKeep)))) (PreH6 : ((0 : Int) <= a)) (PreH7 : (a <= 1000000000)) (PreH8 : ((0 : Int) <= b)) (PreH9 : (b <= 1000000000)) (PreH10 : (1 <= n)) (PreH11 : (n <= 1000000)) (PreH12 : (n = ((@Zlength Int) (values)))) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH14 : (2 <= p)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : (v = (Znth i values (0 : Int)))) (PreH18 : (2 <= v)) (PreH19 : (v <= 1000000000)) (PreH20 : (cost = (ElemCost (b) (p) (v)))) (PreH21 : ((0 : Int) <= cost)) (PreH22 : (cost <= 4611686018427387904)) (PreH23 : ((0 : Int) <= keep)) (PreH24 : (keep <= 4611686018427387904)) (PreH25 : ((0 : Int) <= cutFresh)) (PreH26 : (cutFresh <= 4611686018427387904)) (PreH27 : ((0 : Int) <= cutAfterKeep)) (PreH28 : (cutAfterKeep <= 4611686018427387904)) (PreH29 : ((0 : Int) <= after)) (PreH30 : (after <= 4611686018427387904)) (PreH31 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "nafter" ) )) # Int64 |-> ((after + cost)))
  ** ((( &( "ncutAfterKeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** (intArray.full arr n values)
|--
  “ (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) ((after + cost))))) = ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) ((after + cost)))))) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (2 <= p) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (2 <= v) ” &&
  “ (v <= 1000000000) ” &&
  “ (cost = (ElemCost (b) (p) (v))) ” &&
  “ ((0 : Int) <= cost) ” &&
  “ (cost <= 4611686018427387904) ” &&
  “ ((0 : Int) <= keep) ” &&
  “ (keep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutFresh) ” &&
  “ (cutFresh <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutAfterKeep) ” &&
  “ (cutAfterKeep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= after) ” &&
  “ (after <= 4611686018427387904) ” &&
  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after) ”
  &&  ((( &( "nafter" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) ((after + cost)))))))
  ** ((( &( "ncutAfterKeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** (intArray.full arr n values)
) ∨
(
forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((after + cost) < (((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost))) (PreH2 : (after ≠ (Z.shiftl 1 62))) (PreH3 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) ≠ (Z.shiftl 1 62))) (PreH4 : (cost ≠ (Z.shiftl 1 62))) (PreH5 : ((0 : Int) <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (v = (Znth i values (0 : Int)))) (PreH17 : (2 <= v)) (PreH18 : (v <= 1000000000)) (PreH19 : (cost = (ElemCost (b) (p) (v)))) (PreH20 : ((0 : Int) <= cost)) (PreH21 : (cost <= 4611686018427387904)) (PreH22 : ((0 : Int) <= keep)) (PreH23 : (keep <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutFresh)) (PreH25 : (cutFresh <= 4611686018427387904)) (PreH26 : ((0 : Int) <= cutAfterKeep)) (PreH27 : (cutAfterKeep <= 4611686018427387904)) (PreH28 : ((0 : Int) <= after)) (PreH29 : (after <= 4611686018427387904)) (PreH30 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  TT && emp 
|--
  “ ((after + cost) = ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) ((after + cost)))))) ”
  &&  emp
)

noncomputable def cost_for_prime_entail_wit_7_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((after + cost) < (((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost))) (PreH2 : (after ≠ (Z.shiftl 1 62))) (PreH3 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) ≠ (Z.shiftl 1 62))) (PreH4 : (cost ≠ (Z.shiftl 1 62))) (PreH5 : ((0 : Int) <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (v = (Znth i values (0 : Int)))) (PreH17 : (2 <= v)) (PreH18 : (v <= 1000000000)) (PreH19 : (cost = (ElemCost (b) (p) (v)))) (PreH20 : ((0 : Int) <= cost)) (PreH21 : (cost <= 4611686018427387904)) (PreH22 : ((0 : Int) <= keep)) (PreH23 : (keep <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutFresh)) (PreH25 : (cutFresh <= 4611686018427387904)) (PreH26 : ((0 : Int) <= cutAfterKeep)) (PreH27 : (cutAfterKeep <= 4611686018427387904)) (PreH28 : ((0 : Int) <= after)) (PreH29 : (after <= 4611686018427387904)) (PreH30 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((after + cost) = ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) ((after + cost))))))

noncomputable def cost_for_prime_entail_wit_7_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((after + cost) < (Z.shiftl 1 62))) (PreH2 : (after ≠ (Z.shiftl 1 62))) (PreH3 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) = (Z.shiftl 1 62))) (PreH4 : (cost ≠ (Z.shiftl 1 62))) (PreH5 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) = ((min (α := Int)) (cutFresh) (cutAfterKeep)))) (PreH6 : ((0 : Int) <= a)) (PreH7 : (a <= 1000000000)) (PreH8 : ((0 : Int) <= b)) (PreH9 : (b <= 1000000000)) (PreH10 : (1 <= n)) (PreH11 : (n <= 1000000)) (PreH12 : (n = ((@Zlength Int) (values)))) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH14 : (2 <= p)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : (v = (Znth i values (0 : Int)))) (PreH18 : (2 <= v)) (PreH19 : (v <= 1000000000)) (PreH20 : (cost = (ElemCost (b) (p) (v)))) (PreH21 : ((0 : Int) <= cost)) (PreH22 : (cost <= 4611686018427387904)) (PreH23 : ((0 : Int) <= keep)) (PreH24 : (keep <= 4611686018427387904)) (PreH25 : ((0 : Int) <= cutFresh)) (PreH26 : (cutFresh <= 4611686018427387904)) (PreH27 : ((0 : Int) <= cutAfterKeep)) (PreH28 : (cutAfterKeep <= 4611686018427387904)) (PreH29 : ((0 : Int) <= after)) (PreH30 : (after <= 4611686018427387904)) (PreH31 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "nafter" ) )) # Int64 |-> ((after + cost)))
  ** ((( &( "ncutAfterKeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** (intArray.full arr n values)
|--
  “ (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) ((after + cost))))) = ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) ((after + cost)))))) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (2 <= p) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (2 <= v) ” &&
  “ (v <= 1000000000) ” &&
  “ (cost = (ElemCost (b) (p) (v))) ” &&
  “ ((0 : Int) <= cost) ” &&
  “ (cost <= 4611686018427387904) ” &&
  “ ((0 : Int) <= keep) ” &&
  “ (keep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutFresh) ” &&
  “ (cutFresh <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutAfterKeep) ” &&
  “ (cutAfterKeep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= after) ” &&
  “ (after <= 4611686018427387904) ” &&
  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after) ”
  &&  ((( &( "nafter" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) ((after + cost)))))))
  ** ((( &( "ncutAfterKeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** (intArray.full arr n values)
) ∨
(
forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((after + cost) < (Z.shiftl 1 62))) (PreH2 : (after ≠ (Z.shiftl 1 62))) (PreH3 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) = (Z.shiftl 1 62))) (PreH4 : (cost ≠ (Z.shiftl 1 62))) (PreH5 : ((0 : Int) <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (v = (Znth i values (0 : Int)))) (PreH17 : (2 <= v)) (PreH18 : (v <= 1000000000)) (PreH19 : (cost = (ElemCost (b) (p) (v)))) (PreH20 : ((0 : Int) <= cost)) (PreH21 : (cost <= 4611686018427387904)) (PreH22 : ((0 : Int) <= keep)) (PreH23 : (keep <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutFresh)) (PreH25 : (cutFresh <= 4611686018427387904)) (PreH26 : ((0 : Int) <= cutAfterKeep)) (PreH27 : (cutAfterKeep <= 4611686018427387904)) (PreH28 : ((0 : Int) <= after)) (PreH29 : (after <= 4611686018427387904)) (PreH30 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  TT && emp 
|--
  “ ((after + cost) = ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) (((Z.shiftl 1 62) + cost)) ((after + cost)))))) ”
  &&  emp
)

noncomputable def cost_for_prime_entail_wit_7_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((after + cost) < (Z.shiftl 1 62))) (PreH2 : (after ≠ (Z.shiftl 1 62))) (PreH3 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) = (Z.shiftl 1 62))) (PreH4 : (cost ≠ (Z.shiftl 1 62))) (PreH5 : ((0 : Int) <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (v = (Znth i values (0 : Int)))) (PreH17 : (2 <= v)) (PreH18 : (v <= 1000000000)) (PreH19 : (cost = (ElemCost (b) (p) (v)))) (PreH20 : ((0 : Int) <= cost)) (PreH21 : (cost <= 4611686018427387904)) (PreH22 : ((0 : Int) <= keep)) (PreH23 : (keep <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutFresh)) (PreH25 : (cutFresh <= 4611686018427387904)) (PreH26 : ((0 : Int) <= cutAfterKeep)) (PreH27 : (cutAfterKeep <= 4611686018427387904)) (PreH28 : ((0 : Int) <= after)) (PreH29 : (after <= 4611686018427387904)) (PreH30 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((after + cost) = ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) (((Z.shiftl 1 62) + cost)) ((after + cost))))))

noncomputable def cost_for_prime_entail_wit_7_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (after = (Z.shiftl 1 62))) (PreH2 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) = (Z.shiftl 1 62))) (PreH3 : (cost ≠ (Z.shiftl 1 62))) (PreH4 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) = ((min (α := Int)) (cutFresh) (cutAfterKeep)))) (PreH5 : ((0 : Int) <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (v = (Znth i values (0 : Int)))) (PreH17 : (2 <= v)) (PreH18 : (v <= 1000000000)) (PreH19 : (cost = (ElemCost (b) (p) (v)))) (PreH20 : ((0 : Int) <= cost)) (PreH21 : (cost <= 4611686018427387904)) (PreH22 : ((0 : Int) <= keep)) (PreH23 : (keep <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutFresh)) (PreH25 : (cutFresh <= 4611686018427387904)) (PreH26 : ((0 : Int) <= cutAfterKeep)) (PreH27 : (cutAfterKeep <= 4611686018427387904)) (PreH28 : ((0 : Int) <= after)) (PreH29 : (after <= 4611686018427387904)) (PreH30 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "nafter" ) )) # Int64 |-> ((Z.shiftl 1 62)))
  ** ((( &( "ncutAfterKeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** (intArray.full arr n values)
|--
  “ (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) ((after + cost))))) = ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) ((after + cost)))))) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (2 <= p) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (2 <= v) ” &&
  “ (v <= 1000000000) ” &&
  “ (cost = (ElemCost (b) (p) (v))) ” &&
  “ ((0 : Int) <= cost) ” &&
  “ (cost <= 4611686018427387904) ” &&
  “ ((0 : Int) <= keep) ” &&
  “ (keep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutFresh) ” &&
  “ (cutFresh <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutAfterKeep) ” &&
  “ (cutAfterKeep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= after) ” &&
  “ (after <= 4611686018427387904) ” &&
  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after) ”
  &&  ((( &( "nafter" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) ((after + cost)))))))
  ** ((( &( "ncutAfterKeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** (intArray.full arr n values)
) ∨
(
forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (after = (Z.shiftl 1 62))) (PreH2 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) = (Z.shiftl 1 62))) (PreH3 : (cost ≠ (Z.shiftl 1 62))) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values (0 : Int)))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : ((0 : Int) <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : ((0 : Int) <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : ((0 : Int) <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : ((0 : Int) <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  TT && emp 
|--
  “ ((Z.shiftl 1 62) = ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) (((Z.shiftl 1 62) + cost)) (((Z.shiftl 1 62) + cost)))))) ”
  &&  emp
)

noncomputable def cost_for_prime_entail_wit_7_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (after = (Z.shiftl 1 62))) (PreH2 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) = (Z.shiftl 1 62))) (PreH3 : (cost ≠ (Z.shiftl 1 62))) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values (0 : Int)))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : ((0 : Int) <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : ((0 : Int) <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : ((0 : Int) <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : ((0 : Int) <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((Z.shiftl 1 62) = ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) (((Z.shiftl 1 62) + cost)) (((Z.shiftl 1 62) + cost))))))

noncomputable def cost_for_prime_entail_wit_7_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (after = (Z.shiftl 1 62))) (PreH2 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) ≠ (Z.shiftl 1 62))) (PreH3 : (cost ≠ (Z.shiftl 1 62))) (PreH4 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) = ((min (α := Int)) (cutFresh) (cutAfterKeep)))) (PreH5 : ((0 : Int) <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (v = (Znth i values (0 : Int)))) (PreH17 : (2 <= v)) (PreH18 : (v <= 1000000000)) (PreH19 : (cost = (ElemCost (b) (p) (v)))) (PreH20 : ((0 : Int) <= cost)) (PreH21 : (cost <= 4611686018427387904)) (PreH22 : ((0 : Int) <= keep)) (PreH23 : (keep <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutFresh)) (PreH25 : (cutFresh <= 4611686018427387904)) (PreH26 : ((0 : Int) <= cutAfterKeep)) (PreH27 : (cutAfterKeep <= 4611686018427387904)) (PreH28 : ((0 : Int) <= after)) (PreH29 : (after <= 4611686018427387904)) (PreH30 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "nafter" ) )) # Int64 |-> ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)))
  ** ((( &( "ncutAfterKeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** (intArray.full arr n values)
|--
  “ (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) ((after + cost))))) = ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) ((after + cost)))))) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (2 <= p) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (2 <= v) ” &&
  “ (v <= 1000000000) ” &&
  “ (cost = (ElemCost (b) (p) (v))) ” &&
  “ ((0 : Int) <= cost) ” &&
  “ (cost <= 4611686018427387904) ” &&
  “ ((0 : Int) <= keep) ” &&
  “ (keep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutFresh) ” &&
  “ (cutFresh <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutAfterKeep) ” &&
  “ (cutAfterKeep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= after) ” &&
  “ (after <= 4611686018427387904) ” &&
  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after) ”
  &&  ((( &( "nafter" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) ((after + cost)))))))
  ** ((( &( "ncutAfterKeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** (intArray.full arr n values)
) ∨
(
forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (after = (Z.shiftl 1 62))) (PreH2 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) ≠ (Z.shiftl 1 62))) (PreH3 : (cost ≠ (Z.shiftl 1 62))) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values (0 : Int)))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : ((0 : Int) <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : ((0 : Int) <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : ((0 : Int) <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : ((0 : Int) <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  TT && emp 
|--
  “ ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost) = ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) (((Z.shiftl 1 62) + cost)))))) ”
  &&  emp
)

noncomputable def cost_for_prime_entail_wit_7_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (after = (Z.shiftl 1 62))) (PreH2 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) ≠ (Z.shiftl 1 62))) (PreH3 : (cost ≠ (Z.shiftl 1 62))) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values (0 : Int)))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : ((0 : Int) <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : ((0 : Int) <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : ((0 : Int) <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : ((0 : Int) <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost) = ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) (((Z.shiftl 1 62) + cost))))))

noncomputable def cost_for_prime_entail_wit_7_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((after + cost) >= (((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost))) (PreH2 : (after ≠ (Z.shiftl 1 62))) (PreH3 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) ≠ (Z.shiftl 1 62))) (PreH4 : (cost ≠ (Z.shiftl 1 62))) (PreH5 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) = ((min (α := Int)) (cutFresh) (cutAfterKeep)))) (PreH6 : ((0 : Int) <= a)) (PreH7 : (a <= 1000000000)) (PreH8 : ((0 : Int) <= b)) (PreH9 : (b <= 1000000000)) (PreH10 : (1 <= n)) (PreH11 : (n <= 1000000)) (PreH12 : (n = ((@Zlength Int) (values)))) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH14 : (2 <= p)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : (v = (Znth i values (0 : Int)))) (PreH18 : (2 <= v)) (PreH19 : (v <= 1000000000)) (PreH20 : (cost = (ElemCost (b) (p) (v)))) (PreH21 : ((0 : Int) <= cost)) (PreH22 : (cost <= 4611686018427387904)) (PreH23 : ((0 : Int) <= keep)) (PreH24 : (keep <= 4611686018427387904)) (PreH25 : ((0 : Int) <= cutFresh)) (PreH26 : (cutFresh <= 4611686018427387904)) (PreH27 : ((0 : Int) <= cutAfterKeep)) (PreH28 : (cutAfterKeep <= 4611686018427387904)) (PreH29 : ((0 : Int) <= after)) (PreH30 : (after <= 4611686018427387904)) (PreH31 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "nafter" ) )) # Int64 |-> ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)))
  ** ((( &( "ncutAfterKeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** (intArray.full arr n values)
|--
  “ (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) ((after + cost))))) = ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) ((after + cost)))))) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (2 <= p) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (2 <= v) ” &&
  “ (v <= 1000000000) ” &&
  “ (cost = (ElemCost (b) (p) (v))) ” &&
  “ ((0 : Int) <= cost) ” &&
  “ (cost <= 4611686018427387904) ” &&
  “ ((0 : Int) <= keep) ” &&
  “ (keep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutFresh) ” &&
  “ (cutFresh <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutAfterKeep) ” &&
  “ (cutAfterKeep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= after) ” &&
  “ (after <= 4611686018427387904) ” &&
  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after) ”
  &&  ((( &( "nafter" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) ((after + cost)))))))
  ** ((( &( "ncutAfterKeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** (intArray.full arr n values)
) ∨
(
forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((after + cost) >= (((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost))) (PreH2 : (after ≠ (Z.shiftl 1 62))) (PreH3 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) ≠ (Z.shiftl 1 62))) (PreH4 : (cost ≠ (Z.shiftl 1 62))) (PreH5 : ((0 : Int) <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (v = (Znth i values (0 : Int)))) (PreH17 : (2 <= v)) (PreH18 : (v <= 1000000000)) (PreH19 : (cost = (ElemCost (b) (p) (v)))) (PreH20 : ((0 : Int) <= cost)) (PreH21 : (cost <= 4611686018427387904)) (PreH22 : ((0 : Int) <= keep)) (PreH23 : (keep <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutFresh)) (PreH25 : (cutFresh <= 4611686018427387904)) (PreH26 : ((0 : Int) <= cutAfterKeep)) (PreH27 : (cutAfterKeep <= 4611686018427387904)) (PreH28 : ((0 : Int) <= after)) (PreH29 : (after <= 4611686018427387904)) (PreH30 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  TT && emp 
|--
  “ ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost) = ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) ((after + cost)))))) ”
  &&  emp
)

noncomputable def cost_for_prime_entail_wit_7_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((after + cost) >= (((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost))) (PreH2 : (after ≠ (Z.shiftl 1 62))) (PreH3 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) ≠ (Z.shiftl 1 62))) (PreH4 : (cost ≠ (Z.shiftl 1 62))) (PreH5 : ((0 : Int) <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (v = (Znth i values (0 : Int)))) (PreH17 : (2 <= v)) (PreH18 : (v <= 1000000000)) (PreH19 : (cost = (ElemCost (b) (p) (v)))) (PreH20 : ((0 : Int) <= cost)) (PreH21 : (cost <= 4611686018427387904)) (PreH22 : ((0 : Int) <= keep)) (PreH23 : (keep <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutFresh)) (PreH25 : (cutFresh <= 4611686018427387904)) (PreH26 : ((0 : Int) <= cutAfterKeep)) (PreH27 : (cutAfterKeep <= 4611686018427387904)) (PreH28 : ((0 : Int) <= after)) (PreH29 : (after <= 4611686018427387904)) (PreH30 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost) = ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) ((after + cost))))))

noncomputable def cost_for_prime_entail_wit_7_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((after + cost) >= (Z.shiftl 1 62))) (PreH2 : (after ≠ (Z.shiftl 1 62))) (PreH3 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) = (Z.shiftl 1 62))) (PreH4 : (cost ≠ (Z.shiftl 1 62))) (PreH5 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) = ((min (α := Int)) (cutFresh) (cutAfterKeep)))) (PreH6 : ((0 : Int) <= a)) (PreH7 : (a <= 1000000000)) (PreH8 : ((0 : Int) <= b)) (PreH9 : (b <= 1000000000)) (PreH10 : (1 <= n)) (PreH11 : (n <= 1000000)) (PreH12 : (n = ((@Zlength Int) (values)))) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH14 : (2 <= p)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : (v = (Znth i values (0 : Int)))) (PreH18 : (2 <= v)) (PreH19 : (v <= 1000000000)) (PreH20 : (cost = (ElemCost (b) (p) (v)))) (PreH21 : ((0 : Int) <= cost)) (PreH22 : (cost <= 4611686018427387904)) (PreH23 : ((0 : Int) <= keep)) (PreH24 : (keep <= 4611686018427387904)) (PreH25 : ((0 : Int) <= cutFresh)) (PreH26 : (cutFresh <= 4611686018427387904)) (PreH27 : ((0 : Int) <= cutAfterKeep)) (PreH28 : (cutAfterKeep <= 4611686018427387904)) (PreH29 : ((0 : Int) <= after)) (PreH30 : (after <= 4611686018427387904)) (PreH31 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "nafter" ) )) # Int64 |-> ((Z.shiftl 1 62)))
  ** ((( &( "ncutAfterKeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** (intArray.full arr n values)
|--
  “ (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) ((after + cost))))) = ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) ((after + cost)))))) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (2 <= p) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (2 <= v) ” &&
  “ (v <= 1000000000) ” &&
  “ (cost = (ElemCost (b) (p) (v))) ” &&
  “ ((0 : Int) <= cost) ” &&
  “ (cost <= 4611686018427387904) ” &&
  “ ((0 : Int) <= keep) ” &&
  “ (keep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutFresh) ” &&
  “ (cutFresh <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutAfterKeep) ” &&
  “ (cutAfterKeep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= after) ” &&
  “ (after <= 4611686018427387904) ” &&
  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after) ”
  &&  ((( &( "nafter" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) ((after + cost)))))))
  ** ((( &( "ncutAfterKeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** (intArray.full arr n values)
) ∨
(
forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((after + cost) >= (Z.shiftl 1 62))) (PreH2 : (after ≠ (Z.shiftl 1 62))) (PreH3 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) = (Z.shiftl 1 62))) (PreH4 : (cost ≠ (Z.shiftl 1 62))) (PreH5 : ((0 : Int) <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (v = (Znth i values (0 : Int)))) (PreH17 : (2 <= v)) (PreH18 : (v <= 1000000000)) (PreH19 : (cost = (ElemCost (b) (p) (v)))) (PreH20 : ((0 : Int) <= cost)) (PreH21 : (cost <= 4611686018427387904)) (PreH22 : ((0 : Int) <= keep)) (PreH23 : (keep <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutFresh)) (PreH25 : (cutFresh <= 4611686018427387904)) (PreH26 : ((0 : Int) <= cutAfterKeep)) (PreH27 : (cutAfterKeep <= 4611686018427387904)) (PreH28 : ((0 : Int) <= after)) (PreH29 : (after <= 4611686018427387904)) (PreH30 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  TT && emp 
|--
  “ ((Z.shiftl 1 62) = ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) (((Z.shiftl 1 62) + cost)) ((after + cost)))))) ”
  &&  emp
)

noncomputable def cost_for_prime_entail_wit_7_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((after + cost) >= (Z.shiftl 1 62))) (PreH2 : (after ≠ (Z.shiftl 1 62))) (PreH3 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) = (Z.shiftl 1 62))) (PreH4 : (cost ≠ (Z.shiftl 1 62))) (PreH5 : ((0 : Int) <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (v = (Znth i values (0 : Int)))) (PreH17 : (2 <= v)) (PreH18 : (v <= 1000000000)) (PreH19 : (cost = (ElemCost (b) (p) (v)))) (PreH20 : ((0 : Int) <= cost)) (PreH21 : (cost <= 4611686018427387904)) (PreH22 : ((0 : Int) <= keep)) (PreH23 : (keep <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutFresh)) (PreH25 : (cutFresh <= 4611686018427387904)) (PreH26 : ((0 : Int) <= cutAfterKeep)) (PreH27 : (cutAfterKeep <= 4611686018427387904)) (PreH28 : ((0 : Int) <= after)) (PreH29 : (after <= 4611686018427387904)) (PreH30 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((Z.shiftl 1 62) = ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) (((Z.shiftl 1 62) + cost)) ((after + cost))))))

noncomputable def cost_for_prime_entail_wit_7_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cost = (Z.shiftl 1 62))) (PreH2 : (((min (α := Int)) (cutFresh) (cutAfterKeep)) = ((min (α := Int)) (cutFresh) (cutAfterKeep)))) (PreH3 : ((0 : Int) <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values (0 : Int)))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : ((0 : Int) <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : ((0 : Int) <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : ((0 : Int) <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : ((0 : Int) <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : ((0 : Int) <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((( &( "nafter" ) )) # Int64 |-> ((Z.shiftl 1 62)))
  ** ((( &( "ncutAfterKeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** (intArray.full arr n values)
|--
  “ (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) ((after + cost))))) = ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) ((after + cost)))))) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (2 <= p) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (2 <= v) ” &&
  “ (v <= 1000000000) ” &&
  “ (cost = (ElemCost (b) (p) (v))) ” &&
  “ ((0 : Int) <= cost) ” &&
  “ (cost <= 4611686018427387904) ” &&
  “ ((0 : Int) <= keep) ” &&
  “ (keep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutFresh) ” &&
  “ (cutFresh <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutAfterKeep) ” &&
  “ (cutAfterKeep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= after) ” &&
  “ (after <= 4611686018427387904) ” &&
  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after) ”
  &&  ((( &( "nafter" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) ((after + cost)))))))
  ** ((( &( "ncutAfterKeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** (intArray.full arr n values)
) ∨
(
forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cost = (Z.shiftl 1 62))) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : ((0 : Int) <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : ((0 : Int) <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : ((0 : Int) <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : ((0 : Int) <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  TT && emp 
|--
  “ ((Z.shiftl 1 62) = ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + (Z.shiftl 1 62))) ((after + (Z.shiftl 1 62))))))) ”
  &&  emp
)

noncomputable def cost_for_prime_entail_wit_7_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cost = (Z.shiftl 1 62))) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : ((0 : Int) <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : ((0 : Int) <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : ((0 : Int) <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : ((0 : Int) <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((Z.shiftl 1 62) = ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + (Z.shiftl 1 62))) ((after + (Z.shiftl 1 62)))))))

noncomputable def cost_for_prime_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) ((after + cost))))) = ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) ((after + cost))))))) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : ((0 : Int) <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : ((0 : Int) <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : ((0 : Int) <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : ((0 : Int) <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : ((0 : Int) <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  (intArray.full arr n values)
|--
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (2 <= p) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= ((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))) ” &&
  “ (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost))) <= 4611686018427387904) ” &&
  “ ((0 : Int) <= ((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))) ” &&
  “ (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))) <= 4611686018427387904) ” &&
  “ ((0 : Int) <= ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))) ” &&
  “ (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62))))))))) <= 4611686018427387904) ” &&
  “ ((0 : Int) <= ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) ((after + cost)))))) ” &&
  “ (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) ((after + cost))))) <= 4611686018427387904) ” &&
  “ (CostForPrimeState values a b p (i + 1) ((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost))) ((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))) ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62))))))))) ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) ((after + cost)))))) ”
  &&  (intArray.full arr n values)
) ∨
(
forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : ((0 : Int) <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH9 : (2 <= p)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (v = (Znth i values (0 : Int)))) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (cost = (ElemCost (b) (p) (v)))) (PreH16 : ((0 : Int) <= cost)) (PreH17 : (cost <= 4611686018427387904)) (PreH18 : ((0 : Int) <= keep)) (PreH19 : (keep <= 4611686018427387904)) (PreH20 : ((0 : Int) <= cutFresh)) (PreH21 : (cutFresh <= 4611686018427387904)) (PreH22 : ((0 : Int) <= cutAfterKeep)) (PreH23 : (cutAfterKeep <= 4611686018427387904)) (PreH24 : ((0 : Int) <= after)) (PreH25 : (after <= 4611686018427387904)) (PreH26 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  TT && emp 
|--
  “ (CostForPrimeState values a b p (i + 1) ((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost))) ((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))) ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62))))))))) ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) ((after + cost)))))) ” &&
  “ (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) ((after + cost))))) <= 4611686018427387904) ” &&
  “ ((0 : Int) <= ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) ((after + cost)))))) ” &&
  “ (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62))))))))) <= 4611686018427387904) ” &&
  “ ((0 : Int) <= ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))) ” &&
  “ (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))) <= 4611686018427387904) ” &&
  “ ((0 : Int) <= ((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))) ” &&
  “ (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost))) <= 4611686018427387904) ” &&
  “ ((0 : Int) <= ((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))) ”
  &&  emp
)

noncomputable def cost_for_prime_entail_wit_8_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : ((0 : Int) <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH9 : (2 <= p)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (v = (Znth i values (0 : Int)))) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (cost = (ElemCost (b) (p) (v)))) (PreH16 : ((0 : Int) <= cost)) (PreH17 : (cost <= 4611686018427387904)) (PreH18 : ((0 : Int) <= keep)) (PreH19 : (keep <= 4611686018427387904)) (PreH20 : ((0 : Int) <= cutFresh)) (PreH21 : (cutFresh <= 4611686018427387904)) (PreH22 : ((0 : Int) <= cutAfterKeep)) (PreH23 : (cutAfterKeep <= 4611686018427387904)) (PreH24 : ((0 : Int) <= after)) (PreH25 : (after <= 4611686018427387904)) (PreH26 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  (CostForPrimeState values a b p (i + 1) ((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost))) ((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))) ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62))))))))) ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) ((after + cost))))))

noncomputable def cost_for_prime_entail_wit_8_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : ((0 : Int) <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH9 : (2 <= p)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (v = (Znth i values (0 : Int)))) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (cost = (ElemCost (b) (p) (v)))) (PreH16 : ((0 : Int) <= cost)) (PreH17 : (cost <= 4611686018427387904)) (PreH18 : ((0 : Int) <= keep)) (PreH19 : (keep <= 4611686018427387904)) (PreH20 : ((0 : Int) <= cutFresh)) (PreH21 : (cutFresh <= 4611686018427387904)) (PreH22 : ((0 : Int) <= cutAfterKeep)) (PreH23 : (cutAfterKeep <= 4611686018427387904)) (PreH24 : ((0 : Int) <= after)) (PreH25 : (after <= 4611686018427387904)) (PreH26 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) ((after + cost))))) <= 4611686018427387904)

noncomputable def cost_for_prime_entail_wit_8_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : ((0 : Int) <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH9 : (2 <= p)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (v = (Znth i values (0 : Int)))) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (cost = (ElemCost (b) (p) (v)))) (PreH16 : ((0 : Int) <= cost)) (PreH17 : (cost <= 4611686018427387904)) (PreH18 : ((0 : Int) <= keep)) (PreH19 : (keep <= 4611686018427387904)) (PreH20 : ((0 : Int) <= cutFresh)) (PreH21 : (cutFresh <= 4611686018427387904)) (PreH22 : ((0 : Int) <= cutAfterKeep)) (PreH23 : (cutAfterKeep <= 4611686018427387904)) (PreH24 : ((0 : Int) <= after)) (PreH25 : (after <= 4611686018427387904)) (PreH26 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((0 : Int) <= ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) ((after + cost))))))

noncomputable def cost_for_prime_entail_wit_8_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : ((0 : Int) <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH9 : (2 <= p)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (v = (Znth i values (0 : Int)))) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (cost = (ElemCost (b) (p) (v)))) (PreH16 : ((0 : Int) <= cost)) (PreH17 : (cost <= 4611686018427387904)) (PreH18 : ((0 : Int) <= keep)) (PreH19 : (keep <= 4611686018427387904)) (PreH20 : ((0 : Int) <= cutFresh)) (PreH21 : (cutFresh <= 4611686018427387904)) (PreH22 : ((0 : Int) <= cutAfterKeep)) (PreH23 : (cutAfterKeep <= 4611686018427387904)) (PreH24 : ((0 : Int) <= after)) (PreH25 : (after <= 4611686018427387904)) (PreH26 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62))))))))) <= 4611686018427387904)

noncomputable def cost_for_prime_entail_wit_8_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : ((0 : Int) <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH9 : (2 <= p)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (v = (Znth i values (0 : Int)))) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (cost = (ElemCost (b) (p) (v)))) (PreH16 : ((0 : Int) <= cost)) (PreH17 : (cost <= 4611686018427387904)) (PreH18 : ((0 : Int) <= keep)) (PreH19 : (keep <= 4611686018427387904)) (PreH20 : ((0 : Int) <= cutFresh)) (PreH21 : (cutFresh <= 4611686018427387904)) (PreH22 : ((0 : Int) <= cutAfterKeep)) (PreH23 : (cutAfterKeep <= 4611686018427387904)) (PreH24 : ((0 : Int) <= after)) (PreH25 : (after <= 4611686018427387904)) (PreH26 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((0 : Int) <= ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62))))))))))

noncomputable def cost_for_prime_entail_wit_8_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : ((0 : Int) <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH9 : (2 <= p)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (v = (Znth i values (0 : Int)))) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (cost = (ElemCost (b) (p) (v)))) (PreH16 : ((0 : Int) <= cost)) (PreH17 : (cost <= 4611686018427387904)) (PreH18 : ((0 : Int) <= keep)) (PreH19 : (keep <= 4611686018427387904)) (PreH20 : ((0 : Int) <= cutFresh)) (PreH21 : (cutFresh <= 4611686018427387904)) (PreH22 : ((0 : Int) <= cutAfterKeep)) (PreH23 : (cutAfterKeep <= 4611686018427387904)) (PreH24 : ((0 : Int) <= after)) (PreH25 : (after <= 4611686018427387904)) (PreH26 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))) <= 4611686018427387904)

noncomputable def cost_for_prime_entail_wit_8_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : ((0 : Int) <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH9 : (2 <= p)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (v = (Znth i values (0 : Int)))) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (cost = (ElemCost (b) (p) (v)))) (PreH16 : ((0 : Int) <= cost)) (PreH17 : (cost <= 4611686018427387904)) (PreH18 : ((0 : Int) <= keep)) (PreH19 : (keep <= 4611686018427387904)) (PreH20 : ((0 : Int) <= cutFresh)) (PreH21 : (cutFresh <= 4611686018427387904)) (PreH22 : ((0 : Int) <= cutAfterKeep)) (PreH23 : (cutAfterKeep <= 4611686018427387904)) (PreH24 : ((0 : Int) <= after)) (PreH25 : (after <= 4611686018427387904)) (PreH26 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((0 : Int) <= ((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))))

noncomputable def cost_for_prime_entail_wit_8_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : ((0 : Int) <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH9 : (2 <= p)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (v = (Znth i values (0 : Int)))) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (cost = (ElemCost (b) (p) (v)))) (PreH16 : ((0 : Int) <= cost)) (PreH17 : (cost <= 4611686018427387904)) (PreH18 : ((0 : Int) <= keep)) (PreH19 : (keep <= 4611686018427387904)) (PreH20 : ((0 : Int) <= cutFresh)) (PreH21 : (cutFresh <= 4611686018427387904)) (PreH22 : ((0 : Int) <= cutAfterKeep)) (PreH23 : (cutAfterKeep <= 4611686018427387904)) (PreH24 : ((0 : Int) <= after)) (PreH25 : (after <= 4611686018427387904)) (PreH26 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost))) <= 4611686018427387904)

noncomputable def cost_for_prime_entail_wit_8_split_goal_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (v : Int) (cost : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : ((0 : Int) <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH9 : (2 <= p)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (v = (Znth i values (0 : Int)))) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (cost = (ElemCost (b) (p) (v)))) (PreH16 : ((0 : Int) <= cost)) (PreH17 : (cost <= 4611686018427387904)) (PreH18 : ((0 : Int) <= keep)) (PreH19 : (keep <= 4611686018427387904)) (PreH20 : ((0 : Int) <= cutFresh)) (PreH21 : (cutFresh <= 4611686018427387904)) (PreH22 : ((0 : Int) <= cutAfterKeep)) (PreH23 : (cutAfterKeep <= 4611686018427387904)) (PreH24 : ((0 : Int) <= after)) (PreH25 : (after <= 4611686018427387904)) (PreH26 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  ((0 : Int) <= ((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost))))

noncomputable def cost_for_prime_entail_wit_9_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cutAfterKeep < after)) (PreH2 : (after < keep)) (PreH3 : (i >= n)) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= keep)) (PreH16 : (keep <= 4611686018427387904)) (PreH17 : ((0 : Int) <= cutFresh)) (PreH18 : (cutFresh <= 4611686018427387904)) (PreH19 : ((0 : Int) <= cutAfterKeep)) (PreH20 : (cutAfterKeep <= 4611686018427387904)) (PreH21 : ((0 : Int) <= after)) (PreH22 : (after <= 4611686018427387904)) (PreH23 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  (intArray.full arr n values)
|--
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ ((0 : Int) <= keep) ” &&
  “ (keep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutFresh) ” &&
  “ (cutFresh <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutAfterKeep) ” &&
  “ (cutAfterKeep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= after) ” &&
  “ (after <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutAfterKeep) ” &&
  “ (cutAfterKeep <= 2000000000000000) ” &&
  “ (CostForPrime values a b p cutAfterKeep) ”
  &&  (intArray.full arr n values)
) ∨
(
forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cutAfterKeep < after)) (PreH2 : (after < keep)) (PreH3 : (i >= n)) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= keep)) (PreH16 : (keep <= 4611686018427387904)) (PreH17 : ((0 : Int) <= cutFresh)) (PreH18 : (cutFresh <= 4611686018427387904)) (PreH19 : ((0 : Int) <= cutAfterKeep)) (PreH20 : (cutAfterKeep <= 4611686018427387904)) (PreH21 : ((0 : Int) <= after)) (PreH22 : (after <= 4611686018427387904)) (PreH23 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  TT && emp 
|--
  “ (CostForPrime values a b p cutAfterKeep) ” &&
  “ (cutAfterKeep <= 2000000000000000) ”
  &&  emp
)

noncomputable def cost_for_prime_entail_wit_9_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cutAfterKeep < after)) (PreH2 : (after < keep)) (PreH3 : (i >= n)) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= keep)) (PreH16 : (keep <= 4611686018427387904)) (PreH17 : ((0 : Int) <= cutFresh)) (PreH18 : (cutFresh <= 4611686018427387904)) (PreH19 : ((0 : Int) <= cutAfterKeep)) (PreH20 : (cutAfterKeep <= 4611686018427387904)) (PreH21 : ((0 : Int) <= after)) (PreH22 : (after <= 4611686018427387904)) (PreH23 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  (CostForPrime values a b p cutAfterKeep)

noncomputable def cost_for_prime_entail_wit_9_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cutAfterKeep < after)) (PreH2 : (after < keep)) (PreH3 : (i >= n)) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= keep)) (PreH16 : (keep <= 4611686018427387904)) (PreH17 : ((0 : Int) <= cutFresh)) (PreH18 : (cutFresh <= 4611686018427387904)) (PreH19 : ((0 : Int) <= cutAfterKeep)) (PreH20 : (cutAfterKeep <= 4611686018427387904)) (PreH21 : ((0 : Int) <= after)) (PreH22 : (after <= 4611686018427387904)) (PreH23 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  (cutAfterKeep <= 2000000000000000)

noncomputable def cost_for_prime_entail_wit_9_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cutAfterKeep < keep)) (PreH2 : (after >= keep)) (PreH3 : (i >= n)) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= keep)) (PreH16 : (keep <= 4611686018427387904)) (PreH17 : ((0 : Int) <= cutFresh)) (PreH18 : (cutFresh <= 4611686018427387904)) (PreH19 : ((0 : Int) <= cutAfterKeep)) (PreH20 : (cutAfterKeep <= 4611686018427387904)) (PreH21 : ((0 : Int) <= after)) (PreH22 : (after <= 4611686018427387904)) (PreH23 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  (intArray.full arr n values)
|--
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ ((0 : Int) <= keep) ” &&
  “ (keep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutFresh) ” &&
  “ (cutFresh <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutAfterKeep) ” &&
  “ (cutAfterKeep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= after) ” &&
  “ (after <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutAfterKeep) ” &&
  “ (cutAfterKeep <= 2000000000000000) ” &&
  “ (CostForPrime values a b p cutAfterKeep) ”
  &&  (intArray.full arr n values)
) ∨
(
forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cutAfterKeep < keep)) (PreH2 : (after >= keep)) (PreH3 : (i >= n)) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= keep)) (PreH16 : (keep <= 4611686018427387904)) (PreH17 : ((0 : Int) <= cutFresh)) (PreH18 : (cutFresh <= 4611686018427387904)) (PreH19 : ((0 : Int) <= cutAfterKeep)) (PreH20 : (cutAfterKeep <= 4611686018427387904)) (PreH21 : ((0 : Int) <= after)) (PreH22 : (after <= 4611686018427387904)) (PreH23 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  TT && emp 
|--
  “ (CostForPrime values a b p cutAfterKeep) ” &&
  “ (cutAfterKeep <= 2000000000000000) ”
  &&  emp
)

noncomputable def cost_for_prime_entail_wit_9_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cutAfterKeep < keep)) (PreH2 : (after >= keep)) (PreH3 : (i >= n)) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= keep)) (PreH16 : (keep <= 4611686018427387904)) (PreH17 : ((0 : Int) <= cutFresh)) (PreH18 : (cutFresh <= 4611686018427387904)) (PreH19 : ((0 : Int) <= cutAfterKeep)) (PreH20 : (cutAfterKeep <= 4611686018427387904)) (PreH21 : ((0 : Int) <= after)) (PreH22 : (after <= 4611686018427387904)) (PreH23 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  (CostForPrime values a b p cutAfterKeep)

noncomputable def cost_for_prime_entail_wit_9_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cutAfterKeep < keep)) (PreH2 : (after >= keep)) (PreH3 : (i >= n)) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= keep)) (PreH16 : (keep <= 4611686018427387904)) (PreH17 : ((0 : Int) <= cutFresh)) (PreH18 : (cutFresh <= 4611686018427387904)) (PreH19 : ((0 : Int) <= cutAfterKeep)) (PreH20 : (cutAfterKeep <= 4611686018427387904)) (PreH21 : ((0 : Int) <= after)) (PreH22 : (after <= 4611686018427387904)) (PreH23 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  (cutAfterKeep <= 2000000000000000)

noncomputable def cost_for_prime_entail_wit_9_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cutAfterKeep >= after)) (PreH2 : (after < keep)) (PreH3 : (i >= n)) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= keep)) (PreH16 : (keep <= 4611686018427387904)) (PreH17 : ((0 : Int) <= cutFresh)) (PreH18 : (cutFresh <= 4611686018427387904)) (PreH19 : ((0 : Int) <= cutAfterKeep)) (PreH20 : (cutAfterKeep <= 4611686018427387904)) (PreH21 : ((0 : Int) <= after)) (PreH22 : (after <= 4611686018427387904)) (PreH23 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  (intArray.full arr n values)
|--
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ ((0 : Int) <= keep) ” &&
  “ (keep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutFresh) ” &&
  “ (cutFresh <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutAfterKeep) ” &&
  “ (cutAfterKeep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= after) ” &&
  “ (after <= 4611686018427387904) ” &&
  “ ((0 : Int) <= after) ” &&
  “ (after <= 2000000000000000) ” &&
  “ (CostForPrime values a b p after) ”
  &&  (intArray.full arr n values)
) ∨
(
forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cutAfterKeep >= after)) (PreH2 : (after < keep)) (PreH3 : (i >= n)) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= keep)) (PreH16 : (keep <= 4611686018427387904)) (PreH17 : ((0 : Int) <= cutFresh)) (PreH18 : (cutFresh <= 4611686018427387904)) (PreH19 : ((0 : Int) <= cutAfterKeep)) (PreH20 : (cutAfterKeep <= 4611686018427387904)) (PreH21 : ((0 : Int) <= after)) (PreH22 : (after <= 4611686018427387904)) (PreH23 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  TT && emp 
|--
  “ (CostForPrime values a b p after) ” &&
  “ (after <= 2000000000000000) ”
  &&  emp
)

noncomputable def cost_for_prime_entail_wit_9_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cutAfterKeep >= after)) (PreH2 : (after < keep)) (PreH3 : (i >= n)) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= keep)) (PreH16 : (keep <= 4611686018427387904)) (PreH17 : ((0 : Int) <= cutFresh)) (PreH18 : (cutFresh <= 4611686018427387904)) (PreH19 : ((0 : Int) <= cutAfterKeep)) (PreH20 : (cutAfterKeep <= 4611686018427387904)) (PreH21 : ((0 : Int) <= after)) (PreH22 : (after <= 4611686018427387904)) (PreH23 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  (CostForPrime values a b p after)

noncomputable def cost_for_prime_entail_wit_9_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cutAfterKeep >= after)) (PreH2 : (after < keep)) (PreH3 : (i >= n)) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= keep)) (PreH16 : (keep <= 4611686018427387904)) (PreH17 : ((0 : Int) <= cutFresh)) (PreH18 : (cutFresh <= 4611686018427387904)) (PreH19 : ((0 : Int) <= cutAfterKeep)) (PreH20 : (cutAfterKeep <= 4611686018427387904)) (PreH21 : ((0 : Int) <= after)) (PreH22 : (after <= 4611686018427387904)) (PreH23 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  (after <= 2000000000000000)

noncomputable def cost_for_prime_entail_wit_9_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (cutAfterKeep >= keep)) (PreH2 : (after >= keep)) (PreH3 : (i >= n)) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= keep)) (PreH16 : (keep <= 4611686018427387904)) (PreH17 : ((0 : Int) <= cutFresh)) (PreH18 : (cutFresh <= 4611686018427387904)) (PreH19 : ((0 : Int) <= cutAfterKeep)) (PreH20 : (cutAfterKeep <= 4611686018427387904)) (PreH21 : ((0 : Int) <= after)) (PreH22 : (after <= 4611686018427387904)) (PreH23 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  (intArray.full arr n values)
|--
  (“ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ ((0 : Int) <= keep) ” &&
  “ (keep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutFresh) ” &&
  “ (cutFresh <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutAfterKeep) ” &&
  “ (cutAfterKeep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= after) ” &&
  “ (after <= 4611686018427387904) ” &&
  “ (keep = 4611686018427387904) ” &&
  “ (CostForPrime values a b p keep) ”
  &&  (intArray.full arr n values))
  ||
  (“ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ ((0 : Int) <= keep) ” &&
  “ (keep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutFresh) ” &&
  “ (cutFresh <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutAfterKeep) ” &&
  “ (cutAfterKeep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= after) ” &&
  “ (after <= 4611686018427387904) ” &&
  “ ((0 : Int) <= keep) ” &&
  “ (keep <= 2000000000000000) ” &&
  “ (CostForPrime values a b p keep) ”
  &&  (intArray.full arr n values))

noncomputable def cost_for_prime_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) (best : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : ((0 : Int) <= keep)) (PreH5 : (keep <= 4611686018427387904)) (PreH6 : ((0 : Int) <= cutFresh)) (PreH7 : (cutFresh <= 4611686018427387904)) (PreH8 : ((0 : Int) <= cutAfterKeep)) (PreH9 : (cutAfterKeep <= 4611686018427387904)) (PreH10 : ((0 : Int) <= after)) (PreH11 : (after <= 4611686018427387904)) (PreH12 : (best = 4611686018427387904)) (PreH13 : (CostForPrime values a b p best)) ,
  (intArray.full arr n values)
|--
  “ (CostForPrime values a b p best) ” &&
  “ (best = 4611686018427387904) ”
  &&  (intArray.full arr n values)

noncomputable def cost_for_prime_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) (best : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : ((0 : Int) <= keep)) (PreH5 : (keep <= 4611686018427387904)) (PreH6 : ((0 : Int) <= cutFresh)) (PreH7 : (cutFresh <= 4611686018427387904)) (PreH8 : ((0 : Int) <= cutAfterKeep)) (PreH9 : (cutAfterKeep <= 4611686018427387904)) (PreH10 : ((0 : Int) <= after)) (PreH11 : (after <= 4611686018427387904)) (PreH12 : ((0 : Int) <= best)) (PreH13 : (best <= 2000000000000000)) (PreH14 : (CostForPrime values a b p best)) ,
  (intArray.full arr n values)
|--
  “ (CostForPrime values a b p best) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 2000000000000000) ”
  &&  (intArray.full arr n values)

noncomputable def cost_for_prime_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (p : Int) (i : Int) (keep : Int) (cutFresh : Int) (cutAfterKeep : Int) (after : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= keep)) (PreH14 : (keep <= 4611686018427387904)) (PreH15 : ((0 : Int) <= cutFresh)) (PreH16 : (cutFresh <= 4611686018427387904)) (PreH17 : ((0 : Int) <= cutAfterKeep)) (PreH18 : (cutAfterKeep <= 4611686018427387904)) (PreH19 : ((0 : Int) <= after)) (PreH20 : (after <= 4611686018427387904)) (PreH21 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after)) ,
  (intArray.full arr n values)
|--
  “ (i < n) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (2 <= p) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= keep) ” &&
  “ (keep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutFresh) ” &&
  “ (cutFresh <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutAfterKeep) ” &&
  “ (cutAfterKeep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= after) ” &&
  “ (after <= 4611686018427387904) ” &&
  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after) ”
  &&  (((arr + (i * sizeof(INT)))) # Int |-> ((Znth i values (0 : Int))))
  ** (intArray.missing_i arr i (0 : Int) n values)

noncomputable def solver_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (primes : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : ((0 : Int) <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((2 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) ,
  ((( &( "nprime" ) )) # Int |->_)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "primes" ) )) # Ptr |-> (primes))
  ** (intArray.full arr n values)
  ** (int64Array.full_shape primes 256)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (primes : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : ((0 : Int) <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((2 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) ,
  ((( &( "d" ) )) # Int |->_)
  ** ((( &( "nprime" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "primes" ) )) # Ptr |-> (primes))
  ** (intArray.full arr n values)
  ** (int64Array.full_shape primes 256)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (primes : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : ((0 : Int) <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((2 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) ,
  ((( &( "d" ) )) # Int |->_)
  ** ((( &( "nprime" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "primes" ) )) # Ptr |-> (primes))
  ** (intArray.full arr n values)
  ** (int64Array.full_shape primes 256)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (primes : Int) (ps : (List Int)) (d : Int) (nprime : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : ((0 : Int) <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH9 : ((-1) <= d)) (PreH10 : (d <= 2)) (PreH11 : ((0 : Int) <= nprime)) (PreH12 : (nprime <= (60 * (d + 1)))) (PreH13 : (((@Zlength Int) (ps)) = nprime)) (PreH14 : (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) d ps)) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "primes" ) )) # Ptr |-> (primes))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "nprime" ) )) # Int |-> (nprime))
  ** (intArray.full arr n values)
  ** (int64Array.seg primes (0 : Int) nprime ps)
  ** (int64Array.seg_shape primes nprime 256)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (primes : Int) (ps : (List Int)) (d : Int) (nprime : Int) ,
forall (PreH1 : (d <= 1)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : ((-1) <= d)) (PreH11 : (d <= 2)) (PreH12 : ((0 : Int) <= nprime)) (PreH13 : (nprime <= (60 * (d + 1)))) (PreH14 : (((@Zlength Int) (ps)) = nprime)) (PreH15 : (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) d ps)) ,
  (intArray.full arr n values)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "primes" ) )) # Ptr |-> (primes))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "nprime" ) )) # Int |-> (nprime))
  ** (int64Array.seg primes (0 : Int) nprime ps)
  ** (int64Array.seg_shape primes nprime 256)
|--
  “ (((Znth (0 : Int) values (0 : Int)) + d) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (0 : Int) values (0 : Int)) + d)) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (primes : Int) (ps : (List Int)) (d : Int) (nprime : Int) ,
forall (PreH1 : (d <= 1)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : ((-1) <= d)) (PreH11 : (d <= 2)) (PreH12 : ((0 : Int) <= nprime)) (PreH13 : (nprime <= (60 * (d + 1)))) (PreH14 : (((@Zlength Int) (ps)) = nprime)) (PreH15 : (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) d ps)) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "primes" ) )) # Ptr |-> (primes))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "nprime" ) )) # Int |-> (nprime))
  ** (intArray.full arr n values)
  ** (int64Array.seg primes (0 : Int) nprime ps)
  ** (int64Array.seg_shape primes nprime 256)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (primes : Int) (ps : (List Int)) (d : Int) (nprime : Int) (fs : (List Int)) ,
forall (PreH1 : (AddFactorsResult ((Znth (0 : Int) values (0 : Int)) + d) fs)) (PreH2 : ((0 : Int) <= ((@Zlength Int) (fs)))) (PreH3 : (((@Zlength Int) (fs)) <= 30)) (PreH4 : (d <= 1)) (PreH5 : ((0 : Int) <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH13 : ((-1) <= d)) (PreH14 : (d <= 2)) (PreH15 : ((0 : Int) <= nprime)) (PreH16 : (nprime <= (60 * (d + 1)))) (PreH17 : (((@Zlength Int) (ps)) = nprime)) (PreH18 : (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) d ps)) ,
  (intArray.full arr n values)
  ** ((( &( "nprime" ) )) # Int |-> ((nprime + ((@Zlength Int) (fs)))))
  ** (int64Array.seg primes (0 : Int) (nprime + ((@Zlength Int) (fs))) (ps ++ fs))
  ** (int64Array.seg_shape primes (nprime + ((@Zlength Int) (fs))) 256)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "primes" ) )) # Ptr |-> (primes))
  ** ((( &( "d" ) )) # Int |-> (d))
|--
  “ (((Znth (n - 1) values (0 : Int)) + d) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (n - 1) values (0 : Int)) + d)) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (primes : Int) (ps : (List Int)) (d : Int) (nprime : Int) (fs : (List Int)) ,
forall (PreH1 : (AddFactorsResult ((Znth (0 : Int) values (0 : Int)) + d) fs)) (PreH2 : ((0 : Int) <= ((@Zlength Int) (fs)))) (PreH3 : (((@Zlength Int) (fs)) <= 30)) (PreH4 : (d <= 1)) (PreH5 : ((0 : Int) <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH13 : ((-1) <= d)) (PreH14 : (d <= 2)) (PreH15 : ((0 : Int) <= nprime)) (PreH16 : (nprime <= (60 * (d + 1)))) (PreH17 : (((@Zlength Int) (ps)) = nprime)) (PreH18 : (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) d ps)) ,
  ((( &( "nprime" ) )) # Int |-> ((nprime + ((@Zlength Int) (fs)))))
  ** (int64Array.seg primes (0 : Int) (nprime + ((@Zlength Int) (fs))) (ps ++ fs))
  ** (int64Array.seg_shape primes (nprime + ((@Zlength Int) (fs))) 256)
  ** (intArray.full arr n values)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "primes" ) )) # Ptr |-> (primes))
  ** ((( &( "d" ) )) # Int |-> (d))
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (primes : Int) (ps : (List Int)) (d : Int) (nprime : Int) (fs : (List Int)) ,
forall (PreH1 : (AddFactorsResult ((Znth (0 : Int) values (0 : Int)) + d) fs)) (PreH2 : ((0 : Int) <= ((@Zlength Int) (fs)))) (PreH3 : (((@Zlength Int) (fs)) <= 30)) (PreH4 : (d <= 1)) (PreH5 : ((0 : Int) <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH13 : ((-1) <= d)) (PreH14 : (d <= 2)) (PreH15 : ((0 : Int) <= nprime)) (PreH16 : (nprime <= (60 * (d + 1)))) (PreH17 : (((@Zlength Int) (ps)) = nprime)) (PreH18 : (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) d ps)) ,
  ((( &( "nprime" ) )) # Int |-> ((nprime + ((@Zlength Int) (fs)))))
  ** (int64Array.seg primes (0 : Int) (nprime + ((@Zlength Int) (fs))) (ps ++ fs))
  ** (int64Array.seg_shape primes (nprime + ((@Zlength Int) (fs))) 256)
  ** (intArray.full arr n values)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "primes" ) )) # Ptr |-> (primes))
  ** ((( &( "d" ) )) # Int |-> (d))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (primes : Int) (ps : (List Int)) (d : Int) (nprime : Int) (fs : (List Int)) (fs_2 : (List Int)) ,
forall (PreH1 : (AddFactorsResult ((Znth (n - 1) values (0 : Int)) + d) fs_2)) (PreH2 : ((0 : Int) <= ((@Zlength Int) (fs_2)))) (PreH3 : (((@Zlength Int) (fs_2)) <= 30)) (PreH4 : (AddFactorsResult ((Znth (0 : Int) values (0 : Int)) + d) fs)) (PreH5 : ((0 : Int) <= ((@Zlength Int) (fs)))) (PreH6 : (((@Zlength Int) (fs)) <= 30)) (PreH7 : (d <= 1)) (PreH8 : ((0 : Int) <= a)) (PreH9 : (a <= 1000000000)) (PreH10 : ((0 : Int) <= b)) (PreH11 : (b <= 1000000000)) (PreH12 : (1 <= n)) (PreH13 : (n <= 1000000)) (PreH14 : (n = ((@Zlength Int) (values)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH16 : ((-1) <= d)) (PreH17 : (d <= 2)) (PreH18 : ((0 : Int) <= nprime)) (PreH19 : (nprime <= (60 * (d + 1)))) (PreH20 : (((@Zlength Int) (ps)) = nprime)) (PreH21 : (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) d ps)) ,
  ((( &( "nprime" ) )) # Int |-> (((nprime + ((@Zlength Int) (fs))) + ((@Zlength Int) (fs_2)))))
  ** (int64Array.seg primes (0 : Int) ((nprime + ((@Zlength Int) (fs))) + ((@Zlength Int) (fs_2))) ((ps ++ fs) ++ fs_2))
  ** (int64Array.seg_shape primes ((nprime + ((@Zlength Int) (fs))) + ((@Zlength Int) (fs_2))) 256)
  ** (intArray.full arr n values)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "primes" ) )) # Ptr |-> (primes))
  ** ((( &( "d" ) )) # Int |-> (d))
|--
  “ ((d + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (d + 1)) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (primes : Int) (ps : (List Int)) (d : Int) (nprime : Int) (fs : (List Int)) (fs_2 : (List Int)) ,
forall (PreH1 : (AddFactorsResult ((Znth (n - 1) values (0 : Int)) + d) fs_2)) (PreH2 : ((0 : Int) <= ((@Zlength Int) (fs_2)))) (PreH3 : (((@Zlength Int) (fs_2)) <= 30)) (PreH4 : (AddFactorsResult ((Znth (0 : Int) values (0 : Int)) + d) fs)) (PreH5 : ((0 : Int) <= ((@Zlength Int) (fs)))) (PreH6 : (((@Zlength Int) (fs)) <= 30)) (PreH7 : (d <= 1)) (PreH8 : ((0 : Int) <= a)) (PreH9 : (a <= 1000000000)) (PreH10 : ((0 : Int) <= b)) (PreH11 : (b <= 1000000000)) (PreH12 : (1 <= n)) (PreH13 : (n <= 1000000)) (PreH14 : (n = ((@Zlength Int) (values)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH16 : ((-1) <= d)) (PreH17 : (d <= 2)) (PreH18 : ((0 : Int) <= nprime)) (PreH19 : (nprime <= (60 * (d + 1)))) (PreH20 : (((@Zlength Int) (ps)) = nprime)) (PreH21 : (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) d ps)) ,
  ((( &( "nprime" ) )) # Int |-> (((nprime + ((@Zlength Int) (fs))) + ((@Zlength Int) (fs_2)))))
  ** (int64Array.seg primes (0 : Int) ((nprime + ((@Zlength Int) (fs))) + ((@Zlength Int) (fs_2))) ((ps ++ fs) ++ fs_2))
  ** (int64Array.seg_shape primes ((nprime + ((@Zlength Int) (fs))) + ((@Zlength Int) (fs_2))) 256)
  ** (intArray.full arr n values)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "primes" ) )) # Ptr |-> (primes))
  ** ((( &( "d" ) )) # Int |-> (d))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (primes : Int) (ps : (List Int)) (d : Int) (nprime : Int) ,
forall (PreH1 : (d > 1)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : ((-1) <= d)) (PreH11 : (d <= 2)) (PreH12 : ((0 : Int) <= nprime)) (PreH13 : (nprime <= (60 * (d + 1)))) (PreH14 : (((@Zlength Int) (ps)) = nprime)) (PreH15 : (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) d ps)) ,
  ((( &( "best" ) )) # Int64 |->_)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "primes" ) )) # Ptr |-> (primes))
  ** ((( &( "nprime" ) )) # Int |-> (nprime))
  ** (intArray.full arr n values)
  ** (int64Array.seg primes (0 : Int) nprime ps)
  ** (int64Array.seg_shape primes nprime 256)
|--
  “ ((Z.shiftl 1 62) <= ((Z.pow (2) (63)) - 1)) ” &&
  “ ((-(Z.pow (2) (63))) <= (Z.shiftl 1 62)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (62 <= 63) ” &&
  “ ((0 : Int) <= 62) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (primes : Int) (ps : (List Int)) (d : Int) (nprime : Int) ,
forall (PreH1 : (d > 1)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : ((-1) <= d)) (PreH11 : (d <= 2)) (PreH12 : ((0 : Int) <= nprime)) (PreH13 : (nprime <= (60 * (d + 1)))) (PreH14 : (((@Zlength Int) (ps)) = nprime)) (PreH15 : (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) d ps)) ,
  ((( &( "best" ) )) # Int64 |->_)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "primes" ) )) # Ptr |-> (primes))
  ** ((( &( "nprime" ) )) # Int |-> (nprime))
  ** (intArray.full arr n values)
  ** (int64Array.seg primes (0 : Int) nprime ps)
  ** (int64Array.seg_shape primes nprime 256)
|--
  “ (1 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 1) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (primes : Int) (ps : (List Int)) (d : Int) (nprime : Int) ,
forall (PreH1 : (d > 1)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : ((-1) <= d)) (PreH11 : (d <= 2)) (PreH12 : ((0 : Int) <= nprime)) (PreH13 : (nprime <= (60 * (d + 1)))) (PreH14 : (((@Zlength Int) (ps)) = nprime)) (PreH15 : (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) d ps)) ,
  ((( &( "best" ) )) # Int64 |->_)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "primes" ) )) # Ptr |-> (primes))
  ** ((( &( "nprime" ) )) # Int |-> (nprime))
  ** (intArray.full arr n values)
  ** (int64Array.seg primes (0 : Int) nprime ps)
  ** (int64Array.seg_shape primes nprime 256)
|--
  “ (62 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 62) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (primes : Int) (ps : (List Int)) (d : Int) (nprime : Int) ,
forall (PreH1 : (d > 1)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : ((-1) <= d)) (PreH11 : (d <= 2)) (PreH12 : ((0 : Int) <= nprime)) (PreH13 : (nprime <= (60 * (d + 1)))) (PreH14 : (((@Zlength Int) (ps)) = nprime)) (PreH15 : (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) d ps)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int64 |-> ((Z.shiftl 1 62)))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "primes" ) )) # Ptr |-> (primes))
  ** ((( &( "nprime" ) )) # Int |-> (nprime))
  ** (intArray.full arr n values)
  ** (int64Array.seg primes (0 : Int) nprime ps)
  ** (int64Array.seg_shape primes nprime 256)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (primes : Int) (ps : (List Int)) (i : Int) (nprime : Int) (best : Int) (retval : Int) ,
forall (PreH1 : (retval < best)) (PreH2 : (CostForPrime values a b (Znth (i - (0 : Int)) ps (0 : Int)) retval)) (PreH3 : (retval = 4611686018427387904)) (PreH4 : (i < nprime)) (PreH5 : ((0 : Int) <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= nprime)) (PreH15 : ((0 : Int) <= nprime)) (PreH16 : (nprime <= 180)) (PreH17 : (((@Zlength Int) (ps)) = nprime)) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nprime)) -> (2 <= (Znth j ps (0 : Int))))) (PreH19 : (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) 2 ps)) (PreH20 : ((0 : Int) <= best)) (PreH21 : (best <= 4611686018427387904)) (PreH22 : (BestPrefixCost values a b ps i best)) ,
  (intArray.full arr n values)
  ** (int64Array.seg primes (0 : Int) nprime ps)
  ** ((( &( "r" ) )) # Int64 |-> (retval))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "primes" ) )) # Ptr |-> (primes))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "nprime" ) )) # Int |-> (nprime))
  ** ((( &( "best" ) )) # Int64 |-> (best))
  ** (int64Array.seg_shape primes nprime 256)
|--
  “ False ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (primes : Int) (ps : (List Int)) (i : Int) (nprime : Int) (best : Int) (retval : Int) ,
forall (PreH1 : (retval < best)) (PreH2 : (CostForPrime values a b (Znth (i - (0 : Int)) ps (0 : Int)) retval)) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval <= 2000000000000000)) (PreH5 : (i < nprime)) (PreH6 : ((0 : Int) <= a)) (PreH7 : (a <= 1000000000)) (PreH8 : ((0 : Int) <= b)) (PreH9 : (b <= 1000000000)) (PreH10 : (1 <= n)) (PreH11 : (n <= 1000000)) (PreH12 : (n = ((@Zlength Int) (values)))) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= nprime)) (PreH16 : ((0 : Int) <= nprime)) (PreH17 : (nprime <= 180)) (PreH18 : (((@Zlength Int) (ps)) = nprime)) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nprime)) -> (2 <= (Znth j ps (0 : Int))))) (PreH20 : (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) 2 ps)) (PreH21 : ((0 : Int) <= best)) (PreH22 : (best <= 4611686018427387904)) (PreH23 : (BestPrefixCost values a b ps i best)) ,
  (intArray.full arr n values)
  ** (int64Array.seg primes (0 : Int) nprime ps)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "primes" ) )) # Ptr |-> (primes))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "nprime" ) )) # Int |-> (nprime))
  ** ((( &( "best" ) )) # Int64 |-> (retval))
  ** (int64Array.seg_shape primes nprime 256)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (primes : Int) (ps : (List Int)) (i : Int) (nprime : Int) (best : Int) (retval : Int) ,
forall (PreH1 : (retval < best)) (PreH2 : (CostForPrime values a b (Znth (i - (0 : Int)) ps (0 : Int)) retval)) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval <= 2000000000000000)) (PreH5 : (i < nprime)) (PreH6 : ((0 : Int) <= a)) (PreH7 : (a <= 1000000000)) (PreH8 : ((0 : Int) <= b)) (PreH9 : (b <= 1000000000)) (PreH10 : (1 <= n)) (PreH11 : (n <= 1000000)) (PreH12 : (n = ((@Zlength Int) (values)))) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= nprime)) (PreH16 : ((0 : Int) <= nprime)) (PreH17 : (nprime <= 180)) (PreH18 : (((@Zlength Int) (ps)) = nprime)) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nprime)) -> (2 <= (Znth j ps (0 : Int))))) (PreH20 : (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) 2 ps)) (PreH21 : ((0 : Int) <= best)) (PreH22 : (best <= 4611686018427387904)) (PreH23 : (BestPrefixCost values a b ps i best)) ,
  (intArray.full arr n values)
  ** (int64Array.seg primes (0 : Int) nprime ps)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "primes" ) )) # Ptr |-> (primes))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "nprime" ) )) # Int |-> (nprime))
  ** ((( &( "best" ) )) # Int64 |-> (retval))
  ** (int64Array.seg_shape primes nprime 256)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (primes : Int) (ps : (List Int)) (i : Int) (nprime : Int) (best : Int) (retval : Int) ,
forall (PreH1 : (retval >= best)) (PreH2 : (CostForPrime values a b (Znth (i - (0 : Int)) ps (0 : Int)) retval)) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval <= 2000000000000000)) (PreH5 : (i < nprime)) (PreH6 : ((0 : Int) <= a)) (PreH7 : (a <= 1000000000)) (PreH8 : ((0 : Int) <= b)) (PreH9 : (b <= 1000000000)) (PreH10 : (1 <= n)) (PreH11 : (n <= 1000000)) (PreH12 : (n = ((@Zlength Int) (values)))) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= nprime)) (PreH16 : ((0 : Int) <= nprime)) (PreH17 : (nprime <= 180)) (PreH18 : (((@Zlength Int) (ps)) = nprime)) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nprime)) -> (2 <= (Znth j ps (0 : Int))))) (PreH20 : (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) 2 ps)) (PreH21 : ((0 : Int) <= best)) (PreH22 : (best <= 4611686018427387904)) (PreH23 : (BestPrefixCost values a b ps i best)) ,
  (intArray.full arr n values)
  ** (int64Array.seg primes (0 : Int) nprime ps)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "primes" ) )) # Ptr |-> (primes))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "nprime" ) )) # Int |-> (nprime))
  ** ((( &( "best" ) )) # Int64 |-> (best))
  ** (int64Array.seg_shape primes nprime 256)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (primes : Int) (ps : (List Int)) (i : Int) (nprime : Int) (best : Int) (retval : Int) ,
forall (PreH1 : (retval >= best)) (PreH2 : (CostForPrime values a b (Znth (i - (0 : Int)) ps (0 : Int)) retval)) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval <= 2000000000000000)) (PreH5 : (i < nprime)) (PreH6 : ((0 : Int) <= a)) (PreH7 : (a <= 1000000000)) (PreH8 : ((0 : Int) <= b)) (PreH9 : (b <= 1000000000)) (PreH10 : (1 <= n)) (PreH11 : (n <= 1000000)) (PreH12 : (n = ((@Zlength Int) (values)))) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= nprime)) (PreH16 : ((0 : Int) <= nprime)) (PreH17 : (nprime <= 180)) (PreH18 : (((@Zlength Int) (ps)) = nprime)) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nprime)) -> (2 <= (Znth j ps (0 : Int))))) (PreH20 : (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) 2 ps)) (PreH21 : ((0 : Int) <= best)) (PreH22 : (best <= 4611686018427387904)) (PreH23 : (BestPrefixCost values a b ps i best)) ,
  (intArray.full arr n values)
  ** (int64Array.seg primes (0 : Int) nprime ps)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "primes" ) )) # Ptr |-> (primes))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "nprime" ) )) # Int |-> (nprime))
  ** ((( &( "best" ) )) # Int64 |-> (best))
  ** (int64Array.seg_shape primes nprime 256)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (primes : Int) (ps : (List Int)) (i : Int) (nprime : Int) (best : Int) (retval : Int) ,
forall (PreH1 : (retval >= best)) (PreH2 : (CostForPrime values a b (Znth (i - (0 : Int)) ps (0 : Int)) retval)) (PreH3 : (retval = 4611686018427387904)) (PreH4 : (i < nprime)) (PreH5 : ((0 : Int) <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= nprime)) (PreH15 : ((0 : Int) <= nprime)) (PreH16 : (nprime <= 180)) (PreH17 : (((@Zlength Int) (ps)) = nprime)) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nprime)) -> (2 <= (Znth j ps (0 : Int))))) (PreH19 : (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) 2 ps)) (PreH20 : ((0 : Int) <= best)) (PreH21 : (best <= 4611686018427387904)) (PreH22 : (BestPrefixCost values a b ps i best)) ,
  (intArray.full arr n values)
  ** (int64Array.seg primes (0 : Int) nprime ps)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "primes" ) )) # Ptr |-> (primes))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "nprime" ) )) # Int |-> (nprime))
  ** ((( &( "best" ) )) # Int64 |-> (best))
  ** (int64Array.seg_shape primes nprime 256)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (primes : Int) (ps : (List Int)) (i : Int) (nprime : Int) (best : Int) (retval : Int) ,
forall (PreH1 : (retval >= best)) (PreH2 : (CostForPrime values a b (Znth (i - (0 : Int)) ps (0 : Int)) retval)) (PreH3 : (retval = 4611686018427387904)) (PreH4 : (i < nprime)) (PreH5 : ((0 : Int) <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= nprime)) (PreH15 : ((0 : Int) <= nprime)) (PreH16 : (nprime <= 180)) (PreH17 : (((@Zlength Int) (ps)) = nprime)) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nprime)) -> (2 <= (Znth j ps (0 : Int))))) (PreH19 : (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) 2 ps)) (PreH20 : ((0 : Int) <= best)) (PreH21 : (best <= 4611686018427387904)) (PreH22 : (BestPrefixCost values a b ps i best)) ,
  (intArray.full arr n values)
  ** (int64Array.seg primes (0 : Int) nprime ps)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "primes" ) )) # Ptr |-> (primes))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "nprime" ) )) # Int |-> (nprime))
  ** ((( &( "best" ) )) # Int64 |-> (best))
  ** (int64Array.seg_shape primes nprime 256)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (primes : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : ((0 : Int) <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((2 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) ,
  (intArray.full arr n values)
  ** (int64Array.full_shape primes 256)
|--
  EX ps : (List Int),
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ ((-1) <= (-1)) ” &&
  “ ((-1) <= 2) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (60 * ((-1) + 1))) ” &&
  “ (((@Zlength Int) (ps)) = (0 : Int)) ” &&
  “ (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) (-1) ps) ”
  &&  (intArray.full arr n values)
  ** (int64Array.seg primes (0 : Int) (0 : Int) ps)
  ** (int64Array.seg_shape primes (0 : Int) 256)
) ∨
(
forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (primes : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : ((0 : Int) <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((2 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) ,
  (int64Array.full_shape primes 256)
|--
  “ (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) (-1) (@List.nil Int)) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ”
  &&  (int64Array.seg_shape primes (0 : Int) 256)
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (primes : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : ((0 : Int) <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((2 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) ,
  (int64Array.full_shape primes 256)
|--
  “ (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) (-1) (@List.nil Int)) ”

noncomputable def solver_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (primes : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : ((0 : Int) <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((2 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) ,
  (int64Array.full_shape primes 256)
|--
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ”

noncomputable def solver_entail_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (primes : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : ((0 : Int) <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((2 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) ,
  (int64Array.full_shape primes 256)
|--
  (int64Array.seg_shape primes (0 : Int) 256)

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (primes : Int) (ps : (List Int)) (d : Int) (nprime : Int) (fs : (List Int)) (fs_2 : (List Int)) ,
forall (PreH1 : (AddFactorsResult ((Znth (n - 1) values (0 : Int)) + d) fs_2)) (PreH2 : ((0 : Int) <= ((@Zlength Int) (fs_2)))) (PreH3 : (((@Zlength Int) (fs_2)) <= 30)) (PreH4 : (AddFactorsResult ((Znth (0 : Int) values (0 : Int)) + d) fs)) (PreH5 : ((0 : Int) <= ((@Zlength Int) (fs)))) (PreH6 : (((@Zlength Int) (fs)) <= 30)) (PreH7 : (d <= 1)) (PreH8 : ((0 : Int) <= a)) (PreH9 : (a <= 1000000000)) (PreH10 : ((0 : Int) <= b)) (PreH11 : (b <= 1000000000)) (PreH12 : (1 <= n)) (PreH13 : (n <= 1000000)) (PreH14 : (n = ((@Zlength Int) (values)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH16 : ((-1) <= d)) (PreH17 : (d <= 2)) (PreH18 : ((0 : Int) <= nprime)) (PreH19 : (nprime <= (60 * (d + 1)))) (PreH20 : (((@Zlength Int) (ps)) = nprime)) (PreH21 : (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) d ps)) ,
  (int64Array.seg primes (0 : Int) ((nprime + ((@Zlength Int) (fs))) + ((@Zlength Int) (fs_2))) ((ps ++ fs) ++ fs_2))
  ** (int64Array.seg_shape primes ((nprime + ((@Zlength Int) (fs))) + ((@Zlength Int) (fs_2))) 256)
  ** (intArray.full arr n values)
|--
  EX ps_2 : (List Int),
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ ((-1) <= (d + 1)) ” &&
  “ ((d + 1) <= 2) ” &&
  “ ((0 : Int) <= ((nprime + ((@Zlength Int) (fs))) + ((@Zlength Int) (fs_2)))) ” &&
  “ (((nprime + ((@Zlength Int) (fs))) + ((@Zlength Int) (fs_2))) <= (60 * ((d + 1) + 1))) ” &&
  “ (((@Zlength Int) (ps_2)) = ((nprime + ((@Zlength Int) (fs))) + ((@Zlength Int) (fs_2)))) ” &&
  “ (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) (d + 1) ps_2) ”
  &&  (intArray.full arr n values)
  ** (int64Array.seg primes (0 : Int) ((nprime + ((@Zlength Int) (fs))) + ((@Zlength Int) (fs_2))) ps_2)
  ** (int64Array.seg_shape primes ((nprime + ((@Zlength Int) (fs))) + ((@Zlength Int) (fs_2))) 256)
) ∨
(
forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (ps : (List Int)) (d : Int) (nprime : Int) (fs : (List Int)) (fs_2 : (List Int)) ,
forall (PreH1 : (AddFactorsResult ((Znth (n - 1) values (0 : Int)) + d) fs_2)) (PreH2 : ((0 : Int) <= ((@Zlength Int) (fs_2)))) (PreH3 : (((@Zlength Int) (fs_2)) <= 30)) (PreH4 : (AddFactorsResult ((Znth (0 : Int) values (0 : Int)) + d) fs)) (PreH5 : ((0 : Int) <= ((@Zlength Int) (fs)))) (PreH6 : (((@Zlength Int) (fs)) <= 30)) (PreH7 : (d <= 1)) (PreH8 : ((0 : Int) <= a)) (PreH9 : (a <= 1000000000)) (PreH10 : ((0 : Int) <= b)) (PreH11 : (b <= 1000000000)) (PreH12 : (1 <= n)) (PreH13 : (n <= 1000000)) (PreH14 : (n = ((@Zlength Int) (values)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH16 : ((-1) <= d)) (PreH17 : (d <= 2)) (PreH18 : ((0 : Int) <= nprime)) (PreH19 : (nprime <= (60 * (d + 1)))) (PreH20 : (((@Zlength Int) (ps)) = nprime)) (PreH21 : (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) d ps)) ,
  TT && emp 
|--
  “ (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) (d + 1) ((ps ++ fs) ++ fs_2)) ” &&
  “ (((@Zlength Int) (((ps ++ fs) ++ fs_2))) = ((nprime + ((@Zlength Int) (fs))) + ((@Zlength Int) (fs_2)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (ps : (List Int)) (d : Int) (nprime : Int) (fs : (List Int)) (fs_2 : (List Int)) ,
forall (PreH1 : (AddFactorsResult ((Znth (n - 1) values (0 : Int)) + d) fs_2)) (PreH2 : ((0 : Int) <= ((@Zlength Int) (fs_2)))) (PreH3 : (((@Zlength Int) (fs_2)) <= 30)) (PreH4 : (AddFactorsResult ((Znth (0 : Int) values (0 : Int)) + d) fs)) (PreH5 : ((0 : Int) <= ((@Zlength Int) (fs)))) (PreH6 : (((@Zlength Int) (fs)) <= 30)) (PreH7 : (d <= 1)) (PreH8 : ((0 : Int) <= a)) (PreH9 : (a <= 1000000000)) (PreH10 : ((0 : Int) <= b)) (PreH11 : (b <= 1000000000)) (PreH12 : (1 <= n)) (PreH13 : (n <= 1000000)) (PreH14 : (n = ((@Zlength Int) (values)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH16 : ((-1) <= d)) (PreH17 : (d <= 2)) (PreH18 : ((0 : Int) <= nprime)) (PreH19 : (nprime <= (60 * (d + 1)))) (PreH20 : (((@Zlength Int) (ps)) = nprime)) (PreH21 : (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) d ps)) ,
  (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) (d + 1) ((ps ++ fs) ++ fs_2))

noncomputable def solver_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (ps : (List Int)) (d : Int) (nprime : Int) (fs : (List Int)) (fs_2 : (List Int)) ,
forall (PreH1 : (AddFactorsResult ((Znth (n - 1) values (0 : Int)) + d) fs_2)) (PreH2 : ((0 : Int) <= ((@Zlength Int) (fs_2)))) (PreH3 : (((@Zlength Int) (fs_2)) <= 30)) (PreH4 : (AddFactorsResult ((Znth (0 : Int) values (0 : Int)) + d) fs)) (PreH5 : ((0 : Int) <= ((@Zlength Int) (fs)))) (PreH6 : (((@Zlength Int) (fs)) <= 30)) (PreH7 : (d <= 1)) (PreH8 : ((0 : Int) <= a)) (PreH9 : (a <= 1000000000)) (PreH10 : ((0 : Int) <= b)) (PreH11 : (b <= 1000000000)) (PreH12 : (1 <= n)) (PreH13 : (n <= 1000000)) (PreH14 : (n = ((@Zlength Int) (values)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH16 : ((-1) <= d)) (PreH17 : (d <= 2)) (PreH18 : ((0 : Int) <= nprime)) (PreH19 : (nprime <= (60 * (d + 1)))) (PreH20 : (((@Zlength Int) (ps)) = nprime)) (PreH21 : (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) d ps)) ,
  (((@Zlength Int) (((ps ++ fs) ++ fs_2))) = ((nprime + ((@Zlength Int) (fs))) + ((@Zlength Int) (fs_2))))

noncomputable def solver_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (primes : Int) (ps : (List Int)) (d : Int) (nprime : Int) ,
forall (PreH1 : (d > 1)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : ((-1) <= d)) (PreH11 : (d <= 2)) (PreH12 : ((0 : Int) <= nprime)) (PreH13 : (nprime <= (60 * (d + 1)))) (PreH14 : (((@Zlength Int) (ps)) = nprime)) (PreH15 : (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) d ps)) ,
  (intArray.full arr n values)
  ** (int64Array.seg primes (0 : Int) nprime ps)
  ** (int64Array.seg_shape primes nprime 256)
|--
  EX ps_2 : (List Int),
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= nprime) ” &&
  “ ((0 : Int) <= nprime) ” &&
  “ (nprime <= 180) ” &&
  “ (((@Zlength Int) (ps_2)) = nprime) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nprime)) -> (2 <= (Znth j ps_2 (0 : Int)))) ” &&
  “ (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) 2 ps_2) ” &&
  “ ((0 : Int) <= (Z.shiftl 1 62)) ” &&
  “ ((Z.shiftl 1 62) <= 4611686018427387904) ” &&
  “ (BestPrefixCost values a b ps_2 (0 : Int) (Z.shiftl 1 62)) ”
  &&  (intArray.full arr n values)
  ** (int64Array.seg primes (0 : Int) nprime ps_2)
  ** (int64Array.seg_shape primes nprime 256)
) ∨
(
forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (ps : (List Int)) (d : Int) (nprime : Int) ,
forall (PreH1 : (d > 1)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : ((-1) <= d)) (PreH11 : (d <= 2)) (PreH12 : ((0 : Int) <= nprime)) (PreH13 : (nprime <= (60 * (d + 1)))) (PreH14 : (((@Zlength Int) (ps)) = nprime)) (PreH15 : (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) d ps)) ,
  TT && emp 
|--
  “ (BestPrefixCost values a b ps (0 : Int) (Z.shiftl 1 62)) ” &&
  “ (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) 2 ps) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nprime)) -> (2 <= (Znth j ps (0 : Int)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (ps : (List Int)) (d : Int) (nprime : Int) ,
forall (PreH1 : (d > 1)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : ((-1) <= d)) (PreH11 : (d <= 2)) (PreH12 : ((0 : Int) <= nprime)) (PreH13 : (nprime <= (60 * (d + 1)))) (PreH14 : (((@Zlength Int) (ps)) = nprime)) (PreH15 : (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) d ps)) ,
  (BestPrefixCost values a b ps (0 : Int) (Z.shiftl 1 62))

noncomputable def solver_entail_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (ps : (List Int)) (d : Int) (nprime : Int) ,
forall (PreH1 : (d > 1)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : ((-1) <= d)) (PreH11 : (d <= 2)) (PreH12 : ((0 : Int) <= nprime)) (PreH13 : (nprime <= (60 * (d + 1)))) (PreH14 : (((@Zlength Int) (ps)) = nprime)) (PreH15 : (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) d ps)) ,
  (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) 2 ps)

noncomputable def solver_entail_wit_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (ps : (List Int)) (d : Int) (nprime : Int) ,
forall (PreH1 : (d > 1)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : ((-1) <= d)) (PreH11 : (d <= 2)) (PreH12 : ((0 : Int) <= nprime)) (PreH13 : (nprime <= (60 * (d + 1)))) (PreH14 : (((@Zlength Int) (ps)) = nprime)) (PreH15 : (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) d ps)) ,
  forall (j : Int), ((((0 : Int) <= j) ∧ (j < nprime)) -> (2 <= (Znth j ps (0 : Int))))

noncomputable def solver_entail_wit_4_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (primes : Int) (ps : (List Int)) (i : Int) (nprime : Int) (best : Int) (retval : Int) ,
forall (PreH1 : (retval < best)) (PreH2 : (CostForPrime values a b (Znth (i - (0 : Int)) ps (0 : Int)) retval)) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval <= 2000000000000000)) (PreH5 : (i < nprime)) (PreH6 : ((0 : Int) <= a)) (PreH7 : (a <= 1000000000)) (PreH8 : ((0 : Int) <= b)) (PreH9 : (b <= 1000000000)) (PreH10 : (1 <= n)) (PreH11 : (n <= 1000000)) (PreH12 : (n = ((@Zlength Int) (values)))) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= nprime)) (PreH16 : ((0 : Int) <= nprime)) (PreH17 : (nprime <= 180)) (PreH18 : (((@Zlength Int) (ps)) = nprime)) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nprime)) -> (2 <= (Znth j ps (0 : Int))))) (PreH20 : (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) 2 ps)) (PreH21 : ((0 : Int) <= best)) (PreH22 : (best <= 4611686018427387904)) (PreH23 : (BestPrefixCost values a b ps i best)) ,
  (intArray.full arr n values)
  ** (int64Array.seg primes (0 : Int) nprime ps)
  ** (int64Array.seg_shape primes nprime 256)
|--
  EX ps_2 : (List Int),
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= nprime) ” &&
  “ ((0 : Int) <= nprime) ” &&
  “ (nprime <= 180) ” &&
  “ (((@Zlength Int) (ps_2)) = nprime) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nprime)) -> (2 <= (Znth j ps_2 (0 : Int)))) ” &&
  “ (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) 2 ps_2) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval <= 4611686018427387904) ” &&
  “ (BestPrefixCost values a b ps_2 (i + 1) retval) ”
  &&  (intArray.full arr n values)
  ** (int64Array.seg primes (0 : Int) nprime ps_2)
  ** (int64Array.seg_shape primes nprime 256)
) ∨
(
forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (ps : (List Int)) (i : Int) (nprime : Int) (best : Int) (retval : Int) ,
forall (PreH1 : (retval < best)) (PreH2 : (CostForPrime values a b (Znth (i - (0 : Int)) ps (0 : Int)) retval)) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval <= 2000000000000000)) (PreH5 : (i < nprime)) (PreH6 : ((0 : Int) <= a)) (PreH7 : (a <= 1000000000)) (PreH8 : ((0 : Int) <= b)) (PreH9 : (b <= 1000000000)) (PreH10 : (1 <= n)) (PreH11 : (n <= 1000000)) (PreH12 : (n = ((@Zlength Int) (values)))) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= nprime)) (PreH16 : ((0 : Int) <= nprime)) (PreH17 : (nprime <= 180)) (PreH18 : (((@Zlength Int) (ps)) = nprime)) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nprime)) -> (2 <= (Znth j ps (0 : Int))))) (PreH20 : (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) 2 ps)) (PreH21 : ((0 : Int) <= best)) (PreH22 : (best <= 4611686018427387904)) (PreH23 : (BestPrefixCost values a b ps i best)) ,
  TT && emp 
|--
  “ (BestPrefixCost values a b ps (i + 1) retval) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (ps : (List Int)) (i : Int) (nprime : Int) (best : Int) (retval : Int) ,
forall (PreH1 : (retval < best)) (PreH2 : (CostForPrime values a b (Znth (i - (0 : Int)) ps (0 : Int)) retval)) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval <= 2000000000000000)) (PreH5 : (i < nprime)) (PreH6 : ((0 : Int) <= a)) (PreH7 : (a <= 1000000000)) (PreH8 : ((0 : Int) <= b)) (PreH9 : (b <= 1000000000)) (PreH10 : (1 <= n)) (PreH11 : (n <= 1000000)) (PreH12 : (n = ((@Zlength Int) (values)))) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= nprime)) (PreH16 : ((0 : Int) <= nprime)) (PreH17 : (nprime <= 180)) (PreH18 : (((@Zlength Int) (ps)) = nprime)) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nprime)) -> (2 <= (Znth j ps (0 : Int))))) (PreH20 : (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) 2 ps)) (PreH21 : ((0 : Int) <= best)) (PreH22 : (best <= 4611686018427387904)) (PreH23 : (BestPrefixCost values a b ps i best)) ,
  (BestPrefixCost values a b ps (i + 1) retval)

noncomputable def solver_entail_wit_4_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (primes : Int) (ps : (List Int)) (i : Int) (nprime : Int) (best : Int) (retval : Int) ,
forall (PreH1 : (retval >= best)) (PreH2 : (CostForPrime values a b (Znth (i - (0 : Int)) ps (0 : Int)) retval)) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval <= 2000000000000000)) (PreH5 : (i < nprime)) (PreH6 : ((0 : Int) <= a)) (PreH7 : (a <= 1000000000)) (PreH8 : ((0 : Int) <= b)) (PreH9 : (b <= 1000000000)) (PreH10 : (1 <= n)) (PreH11 : (n <= 1000000)) (PreH12 : (n = ((@Zlength Int) (values)))) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= nprime)) (PreH16 : ((0 : Int) <= nprime)) (PreH17 : (nprime <= 180)) (PreH18 : (((@Zlength Int) (ps)) = nprime)) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nprime)) -> (2 <= (Znth j ps (0 : Int))))) (PreH20 : (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) 2 ps)) (PreH21 : ((0 : Int) <= best)) (PreH22 : (best <= 4611686018427387904)) (PreH23 : (BestPrefixCost values a b ps i best)) ,
  (intArray.full arr n values)
  ** (int64Array.seg primes (0 : Int) nprime ps)
  ** (int64Array.seg_shape primes nprime 256)
|--
  EX ps_2 : (List Int),
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= nprime) ” &&
  “ ((0 : Int) <= nprime) ” &&
  “ (nprime <= 180) ” &&
  “ (((@Zlength Int) (ps_2)) = nprime) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nprime)) -> (2 <= (Znth j ps_2 (0 : Int)))) ” &&
  “ (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) 2 ps_2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 4611686018427387904) ” &&
  “ (BestPrefixCost values a b ps_2 (i + 1) best) ”
  &&  (intArray.full arr n values)
  ** (int64Array.seg primes (0 : Int) nprime ps_2)
  ** (int64Array.seg_shape primes nprime 256)
) ∨
(
forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (ps : (List Int)) (i : Int) (nprime : Int) (best : Int) (retval : Int) ,
forall (PreH1 : (retval >= best)) (PreH2 : (CostForPrime values a b (Znth (i - (0 : Int)) ps (0 : Int)) retval)) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval <= 2000000000000000)) (PreH5 : (i < nprime)) (PreH6 : ((0 : Int) <= a)) (PreH7 : (a <= 1000000000)) (PreH8 : ((0 : Int) <= b)) (PreH9 : (b <= 1000000000)) (PreH10 : (1 <= n)) (PreH11 : (n <= 1000000)) (PreH12 : (n = ((@Zlength Int) (values)))) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= nprime)) (PreH16 : ((0 : Int) <= nprime)) (PreH17 : (nprime <= 180)) (PreH18 : (((@Zlength Int) (ps)) = nprime)) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nprime)) -> (2 <= (Znth j ps (0 : Int))))) (PreH20 : (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) 2 ps)) (PreH21 : ((0 : Int) <= best)) (PreH22 : (best <= 4611686018427387904)) (PreH23 : (BestPrefixCost values a b ps i best)) ,
  TT && emp 
|--
  “ (BestPrefixCost values a b ps (i + 1) best) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (ps : (List Int)) (i : Int) (nprime : Int) (best : Int) (retval : Int) ,
forall (PreH1 : (retval >= best)) (PreH2 : (CostForPrime values a b (Znth (i - (0 : Int)) ps (0 : Int)) retval)) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval <= 2000000000000000)) (PreH5 : (i < nprime)) (PreH6 : ((0 : Int) <= a)) (PreH7 : (a <= 1000000000)) (PreH8 : ((0 : Int) <= b)) (PreH9 : (b <= 1000000000)) (PreH10 : (1 <= n)) (PreH11 : (n <= 1000000)) (PreH12 : (n = ((@Zlength Int) (values)))) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= nprime)) (PreH16 : ((0 : Int) <= nprime)) (PreH17 : (nprime <= 180)) (PreH18 : (((@Zlength Int) (ps)) = nprime)) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nprime)) -> (2 <= (Znth j ps (0 : Int))))) (PreH20 : (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) 2 ps)) (PreH21 : ((0 : Int) <= best)) (PreH22 : (best <= 4611686018427387904)) (PreH23 : (BestPrefixCost values a b ps i best)) ,
  (BestPrefixCost values a b ps (i + 1) best)

noncomputable def solver_entail_wit_4_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (primes : Int) (ps : (List Int)) (i : Int) (nprime : Int) (best : Int) (retval : Int) ,
forall (PreH1 : (retval >= best)) (PreH2 : (CostForPrime values a b (Znth (i - (0 : Int)) ps (0 : Int)) retval)) (PreH3 : (retval = 4611686018427387904)) (PreH4 : (i < nprime)) (PreH5 : ((0 : Int) <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= nprime)) (PreH15 : ((0 : Int) <= nprime)) (PreH16 : (nprime <= 180)) (PreH17 : (((@Zlength Int) (ps)) = nprime)) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nprime)) -> (2 <= (Znth j ps (0 : Int))))) (PreH19 : (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) 2 ps)) (PreH20 : ((0 : Int) <= best)) (PreH21 : (best <= 4611686018427387904)) (PreH22 : (BestPrefixCost values a b ps i best)) ,
  (intArray.full arr n values)
  ** (int64Array.seg primes (0 : Int) nprime ps)
  ** (int64Array.seg_shape primes nprime 256)
|--
  EX ps_2 : (List Int),
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= nprime) ” &&
  “ ((0 : Int) <= nprime) ” &&
  “ (nprime <= 180) ” &&
  “ (((@Zlength Int) (ps_2)) = nprime) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nprime)) -> (2 <= (Znth j ps_2 (0 : Int)))) ” &&
  “ (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) 2 ps_2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 4611686018427387904) ” &&
  “ (BestPrefixCost values a b ps_2 (i + 1) best) ”
  &&  (intArray.full arr n values)
  ** (int64Array.seg primes (0 : Int) nprime ps_2)
  ** (int64Array.seg_shape primes nprime 256)
) ∨
(
forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (ps : (List Int)) (i : Int) (nprime : Int) (best : Int) (retval : Int) ,
forall (PreH1 : (retval >= best)) (PreH2 : (CostForPrime values a b (Znth (i - (0 : Int)) ps (0 : Int)) retval)) (PreH3 : (retval = 4611686018427387904)) (PreH4 : (i < nprime)) (PreH5 : ((0 : Int) <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= nprime)) (PreH15 : ((0 : Int) <= nprime)) (PreH16 : (nprime <= 180)) (PreH17 : (((@Zlength Int) (ps)) = nprime)) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nprime)) -> (2 <= (Znth j ps (0 : Int))))) (PreH19 : (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) 2 ps)) (PreH20 : ((0 : Int) <= best)) (PreH21 : (best <= 4611686018427387904)) (PreH22 : (BestPrefixCost values a b ps i best)) ,
  TT && emp 
|--
  “ (BestPrefixCost values a b ps (i + 1) best) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (ps : (List Int)) (i : Int) (nprime : Int) (best : Int) (retval : Int) ,
forall (PreH1 : (retval >= best)) (PreH2 : (CostForPrime values a b (Znth (i - (0 : Int)) ps (0 : Int)) retval)) (PreH3 : (retval = 4611686018427387904)) (PreH4 : (i < nprime)) (PreH5 : ((0 : Int) <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= nprime)) (PreH15 : ((0 : Int) <= nprime)) (PreH16 : (nprime <= 180)) (PreH17 : (((@Zlength Int) (ps)) = nprime)) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nprime)) -> (2 <= (Znth j ps (0 : Int))))) (PreH19 : (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) 2 ps)) (PreH20 : ((0 : Int) <= best)) (PreH21 : (best <= 4611686018427387904)) (PreH22 : (BestPrefixCost values a b ps i best)) ,
  (BestPrefixCost values a b ps (i + 1) best)

noncomputable def solver_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (primes : Int) (ps : (List Int)) (i : Int) (nprime : Int) (best : Int) ,
forall (PreH1 : ((0 : Int) <= nprime)) (PreH2 : (nprime <= 256)) (PreH3 : (i >= nprime)) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= nprime)) (PreH14 : ((0 : Int) <= nprime)) (PreH15 : (nprime <= 180)) (PreH16 : (((@Zlength Int) (ps)) = nprime)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nprime)) -> (2 <= (Znth j ps (0 : Int))))) (PreH18 : (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) 2 ps)) (PreH19 : ((0 : Int) <= best)) (PreH20 : (best <= 4611686018427387904)) (PreH21 : (BestPrefixCost values a b ps i best)) ,
  (int64Array.full_shape primes 256)
  ** (intArray.full arr n values)
|--
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ ((0 : Int) <= nprime) ” &&
  “ (nprime <= 180) ” &&
  “ (Spec a b values best) ”
  &&  (intArray.full arr n values)
  ** (int64Array.full_shape primes 256)
) ∨
(
forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (ps : (List Int)) (i : Int) (nprime : Int) (best : Int) ,
forall (PreH1 : ((0 : Int) <= nprime)) (PreH2 : (nprime <= 256)) (PreH3 : (i >= nprime)) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= nprime)) (PreH14 : ((0 : Int) <= nprime)) (PreH15 : (nprime <= 180)) (PreH16 : (((@Zlength Int) (ps)) = nprime)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nprime)) -> (2 <= (Znth j ps (0 : Int))))) (PreH18 : (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) 2 ps)) (PreH19 : ((0 : Int) <= best)) (PreH20 : (best <= 4611686018427387904)) (PreH21 : (BestPrefixCost values a b ps i best)) ,
  TT && emp 
|--
  “ (Spec a b values best) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (a : Int) (b : Int) (ps : (List Int)) (i : Int) (nprime : Int) (best : Int) ,
forall (PreH1 : ((0 : Int) <= nprime)) (PreH2 : (nprime <= 256)) (PreH3 : (i >= nprime)) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Int) (values)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= nprime)) (PreH14 : ((0 : Int) <= nprime)) (PreH15 : (nprime <= 180)) (PreH16 : (((@Zlength Int) (ps)) = nprime)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nprime)) -> (2 <= (Znth j ps (0 : Int))))) (PreH18 : (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) 2 ps)) (PreH19 : ((0 : Int) <= best)) (PreH20 : (best <= 4611686018427387904)) (PreH21 : (BestPrefixCost values a b ps i best)) ,
  (Spec a b values best)

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (primes : Int) (nprime : Int) (best : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : ((0 : Int) <= nprime)) (PreH5 : (nprime <= 180)) (PreH6 : (Spec a b values best)) ,
  (intArray.full arr n values)
  ** (int64Array.full_shape primes 256)
|--
  “ (Spec a b values best) ”
  &&  (intArray.full arr n values)
  ** (int64Array.full_shape primes 256)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (primes : Int) (ps : (List Int)) (d : Int) (nprime : Int) ,
forall (PreH1 : (d <= 1)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : ((-1) <= d)) (PreH11 : (d <= 2)) (PreH12 : ((0 : Int) <= nprime)) (PreH13 : (nprime <= (60 * (d + 1)))) (PreH14 : (((@Zlength Int) (ps)) = nprime)) (PreH15 : (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) d ps)) ,
  (intArray.full arr n values)
  ** (int64Array.seg primes (0 : Int) nprime ps)
  ** (int64Array.seg_shape primes nprime 256)
|--
  “ (d <= 1) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ ((-1) <= d) ” &&
  “ (d <= 2) ” &&
  “ ((0 : Int) <= nprime) ” &&
  “ (nprime <= (60 * (d + 1))) ” &&
  “ (((@Zlength Int) (ps)) = nprime) ” &&
  “ (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) d ps) ”
  &&  (((arr + ((0 : Int) * sizeof(INT)))) # Int |-> ((Znth (0 : Int) values (0 : Int))))
  ** (intArray.missing_i arr (0 : Int) (0 : Int) n values)
  ** (int64Array.seg primes (0 : Int) nprime ps)
  ** (int64Array.seg_shape primes nprime 256)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (primes : Int) (ps : (List Int)) (d : Int) (nprime : Int) ,
forall (PreH1 : (d <= 1)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : ((-1) <= d)) (PreH11 : (d <= 2)) (PreH12 : ((0 : Int) <= nprime)) (PreH13 : (nprime <= (60 * (d + 1)))) (PreH14 : (((@Zlength Int) (ps)) = nprime)) (PreH15 : (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) d ps)) ,
  (intArray.full arr n values)
  ** (int64Array.seg primes (0 : Int) nprime ps)
  ** (int64Array.seg_shape primes nprime 256)
|--
  “ (((Znth (0 : Int) values (0 : Int)) + d) = ((Znth (0 : Int) values (0 : Int)) + d)) ” &&
  “ (1 <= ((Znth (0 : Int) values (0 : Int)) + d)) ” &&
  “ (((Znth (0 : Int) values (0 : Int)) + d) <= 1000000001) ” &&
  “ ((0 : Int) <= nprime) ” &&
  “ (nprime <= 200) ” &&
  “ (((@Zlength Int) (ps)) = nprime) ” &&
  “ (d <= 1) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ ((-1) <= d) ” &&
  “ (d <= 2) ” &&
  “ ((0 : Int) <= nprime) ” &&
  “ (nprime <= (60 * (d + 1))) ” &&
  “ (((@Zlength Int) (ps)) = nprime) ” &&
  “ (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) d ps) ”
  &&  (int64Array.seg primes (0 : Int) nprime ps)
  ** (int64Array.seg_shape primes nprime 256)
  ** (intArray.full arr n values)

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (primes : Int) (ps : (List Int)) (d : Int) (nprime : Int) (fs : (List Int)) ,
forall (PreH1 : (AddFactorsResult ((Znth (0 : Int) values (0 : Int)) + d) fs)) (PreH2 : ((0 : Int) <= ((@Zlength Int) (fs)))) (PreH3 : (((@Zlength Int) (fs)) <= 30)) (PreH4 : (d <= 1)) (PreH5 : ((0 : Int) <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH13 : ((-1) <= d)) (PreH14 : (d <= 2)) (PreH15 : ((0 : Int) <= nprime)) (PreH16 : (nprime <= (60 * (d + 1)))) (PreH17 : (((@Zlength Int) (ps)) = nprime)) (PreH18 : (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) d ps)) ,
  (int64Array.seg primes (0 : Int) (nprime + ((@Zlength Int) (fs))) (ps ++ fs))
  ** (int64Array.seg_shape primes (nprime + ((@Zlength Int) (fs))) 256)
  ** (intArray.full arr n values)
|--
  “ (AddFactorsResult ((Znth (0 : Int) values (0 : Int)) + d) fs) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (fs))) ” &&
  “ (((@Zlength Int) (fs)) <= 30) ” &&
  “ (d <= 1) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ ((-1) <= d) ” &&
  “ (d <= 2) ” &&
  “ ((0 : Int) <= nprime) ” &&
  “ (nprime <= (60 * (d + 1))) ” &&
  “ (((@Zlength Int) (ps)) = nprime) ” &&
  “ (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) d ps) ”
  &&  (((arr + ((n - 1) * sizeof(INT)))) # Int |-> ((Znth (n - 1) values (0 : Int))))
  ** (intArray.missing_i arr (n - 1) (0 : Int) n values)
  ** (int64Array.seg primes (0 : Int) (nprime + ((@Zlength Int) (fs))) (ps ++ fs))
  ** (int64Array.seg_shape primes (nprime + ((@Zlength Int) (fs))) 256)

noncomputable def solver_partial_solve_wit_4_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (primes : Int) (ps : (List Int)) (d : Int) (nprime : Int) (fs : (List Int)) ,
forall (PreH1 : (AddFactorsResult ((Znth (0 : Int) values (0 : Int)) + d) fs)) (PreH2 : ((0 : Int) <= ((@Zlength Int) (fs)))) (PreH3 : (((@Zlength Int) (fs)) <= 30)) (PreH4 : (d <= 1)) (PreH5 : ((0 : Int) <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH13 : ((-1) <= d)) (PreH14 : (d <= 2)) (PreH15 : ((0 : Int) <= nprime)) (PreH16 : (nprime <= (60 * (d + 1)))) (PreH17 : (((@Zlength Int) (ps)) = nprime)) (PreH18 : (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) d ps)) ,
  (intArray.full arr n values)
  ** ((( &( "nprime" ) )) # Int |-> ((nprime + ((@Zlength Int) (fs)))))
  ** (int64Array.seg primes (0 : Int) (nprime + ((@Zlength Int) (fs))) (ps ++ fs))
  ** (int64Array.seg_shape primes (nprime + ((@Zlength Int) (fs))) 256)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "primes" ) )) # Ptr |-> (primes))
  ** ((( &( "d" ) )) # Int |-> (d))
|--
  “ (((@Zlength Int) ((ps ++ fs))) = (nprime + ((@Zlength Int) (fs)))) ”
) ∨
(
forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (primes : Int) (ps : (List Int)) (d : Int) (nprime : Int) (fs : (List Int)) ,
forall (PreH1 : (b <= 9223372036854775807)) (PreH2 : (a <= 9223372036854775807)) (PreH3 : (b >= (-9223372036854775808))) (PreH4 : (a >= (-9223372036854775808))) (PreH5 : (d <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : ((nprime + ((@Zlength Int) (fs))) <= INT_MAX)) (PreH8 : (d >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : ((nprime + ((@Zlength Int) (fs))) >= INT_MIN)) (PreH11 : (AddFactorsResult ((Znth (0 : Int) values (0 : Int)) + d) fs)) (PreH12 : ((0 : Int) <= ((@Zlength Int) (fs)))) (PreH13 : (((@Zlength Int) (fs)) <= 30)) (PreH14 : (d <= 1)) (PreH15 : ((0 : Int) <= a)) (PreH16 : (a <= 1000000000)) (PreH17 : ((0 : Int) <= b)) (PreH18 : (b <= 1000000000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 1000000)) (PreH21 : (n = ((@Zlength Int) (values)))) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH23 : ((-1) <= d)) (PreH24 : (d <= 2)) (PreH25 : ((0 : Int) <= nprime)) (PreH26 : (nprime <= (60 * (d + 1)))) (PreH27 : (((@Zlength Int) (ps)) = nprime)) (PreH28 : (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) d ps)) ,
  (intArray.full arr n values)
  ** ((( &( "nprime" ) )) # Int |-> ((nprime + ((@Zlength Int) (fs)))))
  ** (int64Array.seg primes (0 : Int) (nprime + ((@Zlength Int) (fs))) (ps ++ fs))
  ** (int64Array.seg_shape primes (nprime + ((@Zlength Int) (fs))) 256)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "primes" ) )) # Ptr |-> (primes))
  ** ((( &( "d" ) )) # Int |-> (d))
|--
  “ (((@Zlength Int) ((ps ++ fs))) = (nprime + ((@Zlength Int) (fs)))) ”
)

noncomputable def solver_partial_solve_wit_4_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (primes : Int) (ps : (List Int)) (d : Int) (nprime : Int) (fs : (List Int)) ,
forall (PreH1 : (b <= 9223372036854775807)) (PreH2 : (a <= 9223372036854775807)) (PreH3 : (b >= (-9223372036854775808))) (PreH4 : (a >= (-9223372036854775808))) (PreH5 : (d <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : ((nprime + ((@Zlength Int) (fs))) <= INT_MAX)) (PreH8 : (d >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : ((nprime + ((@Zlength Int) (fs))) >= INT_MIN)) (PreH11 : (AddFactorsResult ((Znth (0 : Int) values (0 : Int)) + d) fs)) (PreH12 : ((0 : Int) <= ((@Zlength Int) (fs)))) (PreH13 : (((@Zlength Int) (fs)) <= 30)) (PreH14 : (d <= 1)) (PreH15 : ((0 : Int) <= a)) (PreH16 : (a <= 1000000000)) (PreH17 : ((0 : Int) <= b)) (PreH18 : (b <= 1000000000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 1000000)) (PreH21 : (n = ((@Zlength Int) (values)))) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH23 : ((-1) <= d)) (PreH24 : (d <= 2)) (PreH25 : ((0 : Int) <= nprime)) (PreH26 : (nprime <= (60 * (d + 1)))) (PreH27 : (((@Zlength Int) (ps)) = nprime)) (PreH28 : (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) d ps)) ,
  (intArray.full arr n values)
  ** ((( &( "nprime" ) )) # Int |-> ((nprime + ((@Zlength Int) (fs)))))
  ** (int64Array.seg primes (0 : Int) (nprime + ((@Zlength Int) (fs))) (ps ++ fs))
  ** (int64Array.seg_shape primes (nprime + ((@Zlength Int) (fs))) 256)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "primes" ) )) # Ptr |-> (primes))
  ** ((( &( "d" ) )) # Int |-> (d))
|--
  “ (((@Zlength Int) ((ps ++ fs))) = (nprime + ((@Zlength Int) (fs)))) ”

noncomputable def solver_partial_solve_wit_4_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (primes : Int) (ps : (List Int)) (d : Int) (nprime : Int) (fs : (List Int)) ,
forall (PreH1 : (AddFactorsResult ((Znth (0 : Int) values (0 : Int)) + d) fs)) (PreH2 : ((0 : Int) <= ((@Zlength Int) (fs)))) (PreH3 : (((@Zlength Int) (fs)) <= 30)) (PreH4 : (d <= 1)) (PreH5 : ((0 : Int) <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH13 : ((-1) <= d)) (PreH14 : (d <= 2)) (PreH15 : ((0 : Int) <= nprime)) (PreH16 : (nprime <= (60 * (d + 1)))) (PreH17 : (((@Zlength Int) (ps)) = nprime)) (PreH18 : (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) d ps)) ,
  (intArray.full arr n values)
  ** (int64Array.seg primes (0 : Int) (nprime + ((@Zlength Int) (fs))) (ps ++ fs))
  ** (int64Array.seg_shape primes (nprime + ((@Zlength Int) (fs))) 256)
|--
  “ (((Znth (n - 1) values (0 : Int)) + d) = ((Znth (n - 1) values (0 : Int)) + d)) ” &&
  “ (1 <= ((Znth (n - 1) values (0 : Int)) + d)) ” &&
  “ (((Znth (n - 1) values (0 : Int)) + d) <= 1000000001) ” &&
  “ ((0 : Int) <= (nprime + ((@Zlength Int) (fs)))) ” &&
  “ ((nprime + ((@Zlength Int) (fs))) <= 200) ” &&
  “ (((@Zlength Int) ((ps ++ fs))) = (nprime + ((@Zlength Int) (fs)))) ” &&
  “ (AddFactorsResult ((Znth (0 : Int) values (0 : Int)) + d) fs) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (fs))) ” &&
  “ (((@Zlength Int) (fs)) <= 30) ” &&
  “ (d <= 1) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ ((-1) <= d) ” &&
  “ (d <= 2) ” &&
  “ ((0 : Int) <= nprime) ” &&
  “ (nprime <= (60 * (d + 1))) ” &&
  “ (((@Zlength Int) (ps)) = nprime) ” &&
  “ (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) d ps) ”
  &&  (int64Array.seg primes (0 : Int) (nprime + ((@Zlength Int) (fs))) (ps ++ fs))
  ** (int64Array.seg_shape primes (nprime + ((@Zlength Int) (fs))) 256)
  ** (intArray.full arr n values)

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  solver_partial_solve_wit_4_pure (programVariables := programVariables) -> solver_partial_solve_wit_4_aux (programVariables := programVariables)

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (primes : Int) (ps : (List Int)) (i : Int) (nprime : Int) (best : Int) ,
forall (PreH1 : (i < nprime)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= nprime)) (PreH12 : ((0 : Int) <= nprime)) (PreH13 : (nprime <= 180)) (PreH14 : (((@Zlength Int) (ps)) = nprime)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nprime)) -> (2 <= (Znth j ps (0 : Int))))) (PreH16 : (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) 2 ps)) (PreH17 : ((0 : Int) <= best)) (PreH18 : (best <= 4611686018427387904)) (PreH19 : (BestPrefixCost values a b ps i best)) ,
  (intArray.full arr n values)
  ** (int64Array.seg primes (0 : Int) nprime ps)
  ** (int64Array.seg_shape primes nprime 256)
|--
  “ (i < nprime) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= nprime) ” &&
  “ ((0 : Int) <= nprime) ” &&
  “ (nprime <= 180) ” &&
  “ (((@Zlength Int) (ps)) = nprime) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nprime)) -> (2 <= (Znth j ps (0 : Int)))) ” &&
  “ (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) 2 ps) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 4611686018427387904) ” &&
  “ (BestPrefixCost values a b ps i best) ”
  &&  (((primes + (i * sizeof(INT64)))) # Int64 |-> ((Znth (i - (0 : Int)) ps (0 : Int))))
  ** (int64Array.missing_i primes i (0 : Int) nprime ps)
  ** (intArray.full arr n values)
  ** (int64Array.seg_shape primes nprime 256)

noncomputable def solver_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (primes : Int) (ps : (List Int)) (i : Int) (nprime : Int) (best : Int) ,
forall (PreH1 : (i < nprime)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= nprime)) (PreH12 : ((0 : Int) <= nprime)) (PreH13 : (nprime <= 180)) (PreH14 : (((@Zlength Int) (ps)) = nprime)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nprime)) -> (2 <= (Znth j ps (0 : Int))))) (PreH16 : (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) 2 ps)) (PreH17 : ((0 : Int) <= best)) (PreH18 : (best <= 4611686018427387904)) (PreH19 : (BestPrefixCost values a b ps i best)) ,
  (int64Array.seg primes (0 : Int) nprime ps)
  ** (intArray.full arr n values)
  ** (int64Array.seg_shape primes nprime 256)
|--
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((2 <= (Znth i_2 values (0 : Int))) ∧ ((Znth i_2 values (0 : Int)) <= 1000000000))) ” &&
  “ (2 <= (Znth (i - (0 : Int)) ps (0 : Int))) ” &&
  “ (i < nprime) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= nprime) ” &&
  “ ((0 : Int) <= nprime) ” &&
  “ (nprime <= 180) ” &&
  “ (((@Zlength Int) (ps)) = nprime) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nprime)) -> (2 <= (Znth j ps (0 : Int)))) ” &&
  “ (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) 2 ps) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 4611686018427387904) ” &&
  “ (BestPrefixCost values a b ps i best) ”
  &&  (intArray.full arr n values)
  ** (int64Array.seg primes (0 : Int) nprime ps)
  ** (int64Array.seg_shape primes nprime 256)

noncomputable def solver_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (arr : Int) (n : Int) (a : Int) (b : Int) (primes : Int) (ps : (List Int)) (i : Int) (nprime : Int) (best : Int) ,
forall (PreH1 : (i >= nprime)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= nprime)) (PreH12 : ((0 : Int) <= nprime)) (PreH13 : (nprime <= 180)) (PreH14 : (((@Zlength Int) (ps)) = nprime)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nprime)) -> (2 <= (Znth j ps (0 : Int))))) (PreH16 : (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) 2 ps)) (PreH17 : ((0 : Int) <= best)) (PreH18 : (best <= 4611686018427387904)) (PreH19 : (BestPrefixCost values a b ps i best)) ,
  (intArray.full arr n values)
  ** (int64Array.seg primes (0 : Int) nprime ps)
  ** (int64Array.seg_shape primes nprime 256)
|--
  “ ((0 : Int) <= nprime) ” &&
  “ (nprime <= 256) ” &&
  “ (i >= nprime) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= nprime) ” &&
  “ ((0 : Int) <= nprime) ” &&
  “ (nprime <= 180) ” &&
  “ (((@Zlength Int) (ps)) = nprime) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nprime)) -> (2 <= (Znth j ps (0 : Int)))) ” &&
  “ (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) 2 ps) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 4611686018427387904) ” &&
  “ (BestPrefixCost values a b ps i best) ”
  &&  (int64Array.seg primes (0 : Int) nprime ps)
  ** (int64Array.seg_shape primes nprime 256)
  ** (intArray.full arr n values)

noncomputable def solver_which_implies_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (ps : (List Int)) (nprime : Int) (primes : Int) ,
forall (PreH1 : ((0 : Int) <= nprime)) (PreH2 : (nprime <= 256)) ,
  (int64Array.seg primes (0 : Int) nprime ps)
  ** (int64Array.seg_shape primes nprime 256)
|--
  “ ((0 : Int) <= nprime) ” &&
  “ (nprime <= 256) ”
  &&  (int64Array.full_shape primes 256)
) ∨
(
forall (ps : (List Int)) (nprime : Int) (primes : Int) ,
forall (PreH1 : ((0 : Int) <= nprime)) (PreH2 : (nprime <= 256)) ,
  (int64Array.seg primes (0 : Int) nprime ps)
  ** (int64Array.seg_shape primes nprime 256)
|--
  (int64Array.full_shape primes 256)
)

noncomputable def solver_which_implies_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ps : (List Int)) (nprime : Int) (primes : Int) ,
forall (PreH1 : ((0 : Int) <= nprime)) (PreH2 : (nprime <= 256)) ,
  (int64Array.seg primes (0 : Int) nprime ps)
  ** (int64Array.seg_shape primes nprime 256)
|--
  (int64Array.full_shape primes 256)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_add_factors_safety_wit_1 : add_factors_safety_wit_1 (programVariables := programVariables)
  proof_of_add_factors_safety_wit_2 : add_factors_safety_wit_2 (programVariables := programVariables)
  proof_of_add_factors_safety_wit_3 : add_factors_safety_wit_3 (programVariables := programVariables)
  proof_of_add_factors_safety_wit_4 : add_factors_safety_wit_4 (programVariables := programVariables)
  proof_of_add_factors_safety_wit_5 : add_factors_safety_wit_5 (programVariables := programVariables)
  proof_of_add_factors_safety_wit_6 : add_factors_safety_wit_6 (programVariables := programVariables)
  proof_of_add_factors_safety_wit_7 : add_factors_safety_wit_7 (programVariables := programVariables)
  proof_of_add_factors_safety_wit_8 : add_factors_safety_wit_8 (programVariables := programVariables)
  proof_of_add_factors_safety_wit_9 : add_factors_safety_wit_9 (programVariables := programVariables)
  proof_of_add_factors_safety_wit_10 : add_factors_safety_wit_10 (programVariables := programVariables)
  proof_of_add_factors_safety_wit_11 : add_factors_safety_wit_11 (programVariables := programVariables)
  proof_of_add_factors_safety_wit_12 : add_factors_safety_wit_12 (programVariables := programVariables)
  proof_of_add_factors_safety_wit_13 : add_factors_safety_wit_13 (programVariables := programVariables)
  proof_of_add_factors_safety_wit_14 : add_factors_safety_wit_14 (programVariables := programVariables)
  proof_of_add_factors_safety_wit_15 : add_factors_safety_wit_15 (programVariables := programVariables)
  proof_of_add_factors_safety_wit_16 : add_factors_safety_wit_16 (programVariables := programVariables)
  proof_of_add_factors_safety_wit_17 : add_factors_safety_wit_17 (programVariables := programVariables)
  proof_of_add_factors_safety_wit_18 : add_factors_safety_wit_18 (programVariables := programVariables)
  proof_of_add_factors_safety_wit_19 : add_factors_safety_wit_19 (programVariables := programVariables)
  proof_of_add_factors_safety_wit_20 : add_factors_safety_wit_20 (programVariables := programVariables)
  proof_of_add_factors_partial_solve_wit_1 : add_factors_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_add_factors_partial_solve_wit_2 : add_factors_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_add_factors_partial_solve_wit_3 : add_factors_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_add_factors_partial_solve_wit_4 : add_factors_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_add_factors_partial_solve_wit_5 : add_factors_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_1 : cost_for_prime_safety_wit_1 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_2 : cost_for_prime_safety_wit_2 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_3 : cost_for_prime_safety_wit_3 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_4 : cost_for_prime_safety_wit_4 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_5 : cost_for_prime_safety_wit_5 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_6 : cost_for_prime_safety_wit_6 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_7 : cost_for_prime_safety_wit_7 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_8 : cost_for_prime_safety_wit_8 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_9 : cost_for_prime_safety_wit_9 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_10 : cost_for_prime_safety_wit_10 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_11 : cost_for_prime_safety_wit_11 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_12 : cost_for_prime_safety_wit_12 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_13 : cost_for_prime_safety_wit_13 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_14 : cost_for_prime_safety_wit_14 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_15 : cost_for_prime_safety_wit_15 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_16 : cost_for_prime_safety_wit_16 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_17 : cost_for_prime_safety_wit_17 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_18 : cost_for_prime_safety_wit_18 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_19 : cost_for_prime_safety_wit_19 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_20 : cost_for_prime_safety_wit_20 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_21 : cost_for_prime_safety_wit_21 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_22 : cost_for_prime_safety_wit_22 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_23 : cost_for_prime_safety_wit_23 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_24 : cost_for_prime_safety_wit_24 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_25 : cost_for_prime_safety_wit_25 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_26 : cost_for_prime_safety_wit_26 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_27 : cost_for_prime_safety_wit_27 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_28 : cost_for_prime_safety_wit_28 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_29 : cost_for_prime_safety_wit_29 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_30 : cost_for_prime_safety_wit_30 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_31 : cost_for_prime_safety_wit_31 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_32 : cost_for_prime_safety_wit_32 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_33 : cost_for_prime_safety_wit_33 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_34 : cost_for_prime_safety_wit_34 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_35 : cost_for_prime_safety_wit_35 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_36 : cost_for_prime_safety_wit_36 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_37 : cost_for_prime_safety_wit_37 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_38 : cost_for_prime_safety_wit_38 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_39 : cost_for_prime_safety_wit_39 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_40 : cost_for_prime_safety_wit_40 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_41 : cost_for_prime_safety_wit_41 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_42 : cost_for_prime_safety_wit_42 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_43 : cost_for_prime_safety_wit_43 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_44 : cost_for_prime_safety_wit_44 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_45 : cost_for_prime_safety_wit_45 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_46 : cost_for_prime_safety_wit_46 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_47 : cost_for_prime_safety_wit_47 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_48 : cost_for_prime_safety_wit_48 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_49 : cost_for_prime_safety_wit_49 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_50 : cost_for_prime_safety_wit_50 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_51 : cost_for_prime_safety_wit_51 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_52 : cost_for_prime_safety_wit_52 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_53 : cost_for_prime_safety_wit_53 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_54 : cost_for_prime_safety_wit_54 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_55 : cost_for_prime_safety_wit_55 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_56 : cost_for_prime_safety_wit_56 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_57 : cost_for_prime_safety_wit_57 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_58 : cost_for_prime_safety_wit_58 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_59 : cost_for_prime_safety_wit_59 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_60 : cost_for_prime_safety_wit_60 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_61 : cost_for_prime_safety_wit_61 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_62 : cost_for_prime_safety_wit_62 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_63 : cost_for_prime_safety_wit_63 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_64 : cost_for_prime_safety_wit_64 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_65 : cost_for_prime_safety_wit_65 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_66 : cost_for_prime_safety_wit_66 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_67 : cost_for_prime_safety_wit_67 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_68 : cost_for_prime_safety_wit_68 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_69 : cost_for_prime_safety_wit_69 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_70 : cost_for_prime_safety_wit_70 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_71 : cost_for_prime_safety_wit_71 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_72 : cost_for_prime_safety_wit_72 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_73 : cost_for_prime_safety_wit_73 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_74 : cost_for_prime_safety_wit_74 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_75 : cost_for_prime_safety_wit_75 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_77 : cost_for_prime_safety_wit_77 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_78 : cost_for_prime_safety_wit_78 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_79 : cost_for_prime_safety_wit_79 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_80 : cost_for_prime_safety_wit_80 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_81 : cost_for_prime_safety_wit_81 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_82 : cost_for_prime_safety_wit_82 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_83 : cost_for_prime_safety_wit_83 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_84 : cost_for_prime_safety_wit_84 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_85 : cost_for_prime_safety_wit_85 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_86 : cost_for_prime_safety_wit_86 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_87 : cost_for_prime_safety_wit_87 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_88 : cost_for_prime_safety_wit_88 (programVariables := programVariables)
  proof_of_cost_for_prime_return_wit_1 : cost_for_prime_return_wit_1 (programVariables := programVariables)
  proof_of_cost_for_prime_return_wit_2 : cost_for_prime_return_wit_2 (programVariables := programVariables)
  proof_of_cost_for_prime_partial_solve_wit_1 : cost_for_prime_partial_solve_wit_1 (programVariables := programVariables)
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
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_add_factors_entail_wit_1 : add_factors_entail_wit_1 (programVariables := programVariables)
  proof_of_add_factors_entail_wit_2 : add_factors_entail_wit_2 (programVariables := programVariables)
  proof_of_add_factors_entail_wit_3_1 : add_factors_entail_wit_3_1 (programVariables := programVariables)
  proof_of_add_factors_entail_wit_3_2 : add_factors_entail_wit_3_2 (programVariables := programVariables)
  proof_of_add_factors_entail_wit_4 : add_factors_entail_wit_4 (programVariables := programVariables)
  proof_of_add_factors_entail_wit_5_1 : add_factors_entail_wit_5_1 (programVariables := programVariables)
  proof_of_add_factors_entail_wit_5_2 : add_factors_entail_wit_5_2 (programVariables := programVariables)
  proof_of_add_factors_return_wit_1 : add_factors_return_wit_1 (programVariables := programVariables)
  proof_of_add_factors_return_wit_2 : add_factors_return_wit_2 (programVariables := programVariables)
  proof_of_add_factors_partial_solve_wit_5_pure : add_factors_partial_solve_wit_5_pure (programVariables := programVariables)
  proof_of_add_factors_which_implies_wit_1 : add_factors_which_implies_wit_1 (programVariables := programVariables)
  proof_of_add_factors_which_implies_wit_2 : add_factors_which_implies_wit_2 (programVariables := programVariables)
  proof_of_cost_for_prime_safety_wit_76 : cost_for_prime_safety_wit_76 (programVariables := programVariables)
  proof_of_cost_for_prime_entail_wit_1 : cost_for_prime_entail_wit_1 (programVariables := programVariables)
  proof_of_cost_for_prime_entail_wit_2_1 : cost_for_prime_entail_wit_2_1 (programVariables := programVariables)
  proof_of_cost_for_prime_entail_wit_2_2 : cost_for_prime_entail_wit_2_2 (programVariables := programVariables)
  proof_of_cost_for_prime_entail_wit_2_3 : cost_for_prime_entail_wit_2_3 (programVariables := programVariables)
  proof_of_cost_for_prime_entail_wit_2_4 : cost_for_prime_entail_wit_2_4 (programVariables := programVariables)
  proof_of_cost_for_prime_entail_wit_3_1 : cost_for_prime_entail_wit_3_1 (programVariables := programVariables)
  proof_of_cost_for_prime_entail_wit_3_2 : cost_for_prime_entail_wit_3_2 (programVariables := programVariables)
  proof_of_cost_for_prime_entail_wit_3_3 : cost_for_prime_entail_wit_3_3 (programVariables := programVariables)
  proof_of_cost_for_prime_entail_wit_4_1 : cost_for_prime_entail_wit_4_1 (programVariables := programVariables)
  proof_of_cost_for_prime_entail_wit_4_2 : cost_for_prime_entail_wit_4_2 (programVariables := programVariables)
  proof_of_cost_for_prime_entail_wit_5_1 : cost_for_prime_entail_wit_5_1 (programVariables := programVariables)
  proof_of_cost_for_prime_entail_wit_5_2 : cost_for_prime_entail_wit_5_2 (programVariables := programVariables)
  proof_of_cost_for_prime_entail_wit_5_3 : cost_for_prime_entail_wit_5_3 (programVariables := programVariables)
  proof_of_cost_for_prime_entail_wit_5_4 : cost_for_prime_entail_wit_5_4 (programVariables := programVariables)
  proof_of_cost_for_prime_entail_wit_5_5 : cost_for_prime_entail_wit_5_5 (programVariables := programVariables)
  proof_of_cost_for_prime_entail_wit_5_6 : cost_for_prime_entail_wit_5_6 (programVariables := programVariables)
  proof_of_cost_for_prime_entail_wit_5_7 : cost_for_prime_entail_wit_5_7 (programVariables := programVariables)
  proof_of_cost_for_prime_entail_wit_5_8 : cost_for_prime_entail_wit_5_8 (programVariables := programVariables)
  proof_of_cost_for_prime_entail_wit_5_9 : cost_for_prime_entail_wit_5_9 (programVariables := programVariables)
  proof_of_cost_for_prime_entail_wit_6_1 : cost_for_prime_entail_wit_6_1 (programVariables := programVariables)
  proof_of_cost_for_prime_entail_wit_6_2 : cost_for_prime_entail_wit_6_2 (programVariables := programVariables)
  proof_of_cost_for_prime_entail_wit_7_1 : cost_for_prime_entail_wit_7_1 (programVariables := programVariables)
  proof_of_cost_for_prime_entail_wit_7_2 : cost_for_prime_entail_wit_7_2 (programVariables := programVariables)
  proof_of_cost_for_prime_entail_wit_7_3 : cost_for_prime_entail_wit_7_3 (programVariables := programVariables)
  proof_of_cost_for_prime_entail_wit_7_4 : cost_for_prime_entail_wit_7_4 (programVariables := programVariables)
  proof_of_cost_for_prime_entail_wit_7_5 : cost_for_prime_entail_wit_7_5 (programVariables := programVariables)
  proof_of_cost_for_prime_entail_wit_7_6 : cost_for_prime_entail_wit_7_6 (programVariables := programVariables)
  proof_of_cost_for_prime_entail_wit_7_7 : cost_for_prime_entail_wit_7_7 (programVariables := programVariables)
  proof_of_cost_for_prime_entail_wit_8 : cost_for_prime_entail_wit_8 (programVariables := programVariables)
  proof_of_cost_for_prime_entail_wit_9_1 : cost_for_prime_entail_wit_9_1 (programVariables := programVariables)
  proof_of_cost_for_prime_entail_wit_9_2 : cost_for_prime_entail_wit_9_2 (programVariables := programVariables)
  proof_of_cost_for_prime_entail_wit_9_3 : cost_for_prime_entail_wit_9_3 (programVariables := programVariables)
  proof_of_cost_for_prime_entail_wit_9_4 : cost_for_prime_entail_wit_9_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3 : solver_entail_wit_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_1 : solver_entail_wit_4_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_2 : solver_entail_wit_4_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_3 : solver_entail_wit_4_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_5 : solver_entail_wit_5 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_4_pure : solver_partial_solve_wit_4_pure (programVariables := programVariables)
  proof_of_solver_which_implies_wit_1 : solver_which_implies_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal
