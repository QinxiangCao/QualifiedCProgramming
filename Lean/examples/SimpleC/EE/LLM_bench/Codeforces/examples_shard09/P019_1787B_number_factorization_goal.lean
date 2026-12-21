import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P019_1787B_number_factorization_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 1000000000)) ,
  ((( &( "m" ) )) # Int |->_)
  ** (int64Array.undef_full ( &( "ex" ) ) 40)
  ** (int64Array.undef_full ( &( "pr" ) ) 40)
  ** ((( &( "n" ) )) # Int64 |-> (n))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 1000000000)) ,
  ((( &( "d" ) )) # Int64 |->_)
  ** ((( &( "m" ) )) # Int |-> ((0 : Int)))
  ** (int64Array.undef_full ( &( "ex" ) ) 40)
  ** (int64Array.undef_full ( &( "pr" ) ) 40)
  ** ((( &( "n" ) )) # Int64 |-> (n))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= n_2)) (PreH4 : (n_2 <= n)) (PreH5 : (2 <= d)) (PreH6 : (d <= n)) (PreH7 : ((d * d) <= 1000000000000000000)) (PreH8 : ((0 : Int) <= m)) (PreH9 : (m <= 29)) (PreH10 : (((@Zlength Int) (ps)) = m)) (PreH11 : (((@Zlength Int) (es)) = m)) (PreH12 : (FactorScan n n_2 d ps es)) ,
  ((( &( "n" ) )) # Int64 |-> (n_2))
  ** ((( &( "d" ) )) # Int64 |-> (d))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  “ ((d * d) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (d * d)) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : ((d * d) <= n_2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (2 <= d)) (PreH7 : (d <= n)) (PreH8 : ((d * d) <= 1000000000000000000)) (PreH9 : ((0 : Int) <= m)) (PreH10 : (m <= 29)) (PreH11 : (((@Zlength Int) (ps)) = m)) (PreH12 : (((@Zlength Int) (es)) = m)) (PreH13 : (FactorScan n n_2 d ps es)) ,
  ((( &( "n" ) )) # Int64 |-> (n_2))
  ** ((( &( "d" ) )) # Int64 |-> (d))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  “ ((n_2 ≠ (-9223372036854775808)) ∨ (d ≠ (-1))) ” &&
  “ (d ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : ((d * d) <= n_2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (2 <= d)) (PreH7 : (d <= n)) (PreH8 : ((d * d) <= 1000000000000000000)) (PreH9 : ((0 : Int) <= m)) (PreH10 : (m <= 29)) (PreH11 : (((@Zlength Int) (ps)) = m)) (PreH12 : (((@Zlength Int) (es)) = m)) (PreH13 : (FactorScan n n_2 d ps es)) ,
  ((( &( "n" ) )) # Int64 |-> (n_2))
  ** ((( &( "d" ) )) # Int64 |-> (d))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : ((Z.rem n_2 d) = (0 : Int))) (PreH2 : ((d * d) <= n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d) <= 1000000000000000000)) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Int) (ps)) = m)) (PreH13 : (((@Zlength Int) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es)) ,
  (int64Array.seg ( &( "pr" ) ) (0 : Int) (m + 1) (ps ++ (d :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "pr" ) ) (m + 1) 40)
  ** ((( &( "n" ) )) # Int64 |-> (n_2))
  ** ((( &( "d" ) )) # Int64 |-> (d))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (e : Int) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= n_2)) (PreH4 : (n_2 <= n)) (PreH5 : (2 <= d)) (PreH6 : (d <= n)) (PreH7 : ((0 : Int) <= m)) (PreH8 : (m <= 29)) (PreH9 : (((@Zlength Int) (ps)) = m)) (PreH10 : (((@Zlength Int) (es)) = m)) (PreH11 : (ExtractionScale n_2 d e)) (PreH12 : (FactorExtract n n_2 d ps es e)) ,
  ((( &( "n" ) )) # Int64 |-> (n_2))
  ** ((( &( "d" ) )) # Int64 |-> (d))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (int64Array.seg ( &( "pr" ) ) (0 : Int) (m + 1) (ps ++ (d :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "pr" ) ) (m + 1) 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) (m + 1) (es ++ (e :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "ex" ) ) (m + 1) 40)
|--
  “ ((n_2 ≠ (-9223372036854775808)) ∨ (d ≠ (-1))) ” &&
  “ (d ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (e : Int) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= n_2)) (PreH4 : (n_2 <= n)) (PreH5 : (2 <= d)) (PreH6 : (d <= n)) (PreH7 : ((0 : Int) <= m)) (PreH8 : (m <= 29)) (PreH9 : (((@Zlength Int) (ps)) = m)) (PreH10 : (((@Zlength Int) (es)) = m)) (PreH11 : (ExtractionScale n_2 d e)) (PreH12 : (FactorExtract n n_2 d ps es e)) ,
  ((( &( "n" ) )) # Int64 |-> (n_2))
  ** ((( &( "d" ) )) # Int64 |-> (d))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (int64Array.seg ( &( "pr" ) ) (0 : Int) (m + 1) (ps ++ (d :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "pr" ) ) (m + 1) 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) (m + 1) (es ++ (e :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "ex" ) ) (m + 1) 40)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (e : Int) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : ((Z.rem n_2 d) = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (2 <= d)) (PreH7 : (d <= n)) (PreH8 : ((0 : Int) <= m)) (PreH9 : (m <= 29)) (PreH10 : (((@Zlength Int) (ps)) = m)) (PreH11 : (((@Zlength Int) (es)) = m)) (PreH12 : (ExtractionScale n_2 d e)) (PreH13 : (FactorExtract n n_2 d ps es e)) ,
  ((( &( "n" ) )) # Int64 |-> (n_2))
  ** ((( &( "d" ) )) # Int64 |-> (d))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (int64Array.seg ( &( "pr" ) ) (0 : Int) (m + 1) (ps ++ (d :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "pr" ) ) (m + 1) 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) (m + 1) (es ++ (e :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "ex" ) ) (m + 1) 40)
|--
  “ ((n_2 ≠ (-9223372036854775808)) ∨ (d ≠ (-1))) ” &&
  “ (d ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (ps : (List Int)) (es : (List Int)) (e : Int) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : ((Z.rem n_2 d) = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (2 <= d)) (PreH7 : (d <= n)) (PreH8 : ((0 : Int) <= m)) (PreH9 : (m <= 29)) (PreH10 : (((@Zlength Int) (ps)) = m)) (PreH11 : (((@Zlength Int) (es)) = m)) (PreH12 : (ExtractionScale n_2 d e)) (PreH13 : (FactorExtract n n_2 d ps es e)) ,
  (int64Array.seg ( &( "ex" ) ) (0 : Int) (m + 1) (es ++ (e :: (@List.nil Int))))
  ** ((( &( "n" ) )) # Int64 |-> ((Z.quot n_2 d)))
  ** ((( &( "d" ) )) # Int64 |-> (d))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (int64Array.seg ( &( "pr" ) ) (0 : Int) (m + 1) (ps ++ (d :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "pr" ) ) (m + 1) 40)
  ** (int64Array.undef_seg ( &( "ex" ) ) (m + 1) 40)
|--
  “ (((Znth (m - (0 : Int)) (es ++ (e :: (@List.nil Int))) (0 : Int)) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (m - (0 : Int)) (es ++ (e :: (@List.nil Int))) (0 : Int)) + 1)) ”
) ∨
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (e : Int) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : ((Z.rem n_2 d) = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (2 <= d)) (PreH7 : (d <= n)) (PreH8 : ((0 : Int) <= m)) (PreH9 : (m <= 29)) (PreH10 : (((@Zlength Int) (ps)) = m)) (PreH11 : (((@Zlength Int) (es)) = m)) (PreH12 : (ExtractionScale n_2 d e)) (PreH13 : (FactorExtract n n_2 d ps es e)) ,
  (int64Array.seg ( &( "ex" ) ) (0 : Int) (m + 1) (es ++ (e :: (@List.nil Int))))
  ** ((( &( "n" ) )) # Int64 |-> ((Z.quot n_2 d)))
  ** ((( &( "d" ) )) # Int64 |-> (d))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (int64Array.seg ( &( "pr" ) ) (0 : Int) (m + 1) (ps ++ (d :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "pr" ) ) (m + 1) 40)
  ** (int64Array.undef_seg ( &( "ex" ) ) (m + 1) 40)
|--
  “ (((Znth (m - (0 : Int)) (es ++ (e :: (@List.nil Int))) (0 : Int)) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (m - (0 : Int)) (es ++ (e :: (@List.nil Int))) (0 : Int)) + 1)) ”
)

noncomputable def solver_safety_wit_10_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (e : Int) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : ((Z.rem n_2 d) = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (2 <= d)) (PreH7 : (d <= n)) (PreH8 : ((0 : Int) <= m)) (PreH9 : (m <= 29)) (PreH10 : (((@Zlength Int) (ps)) = m)) (PreH11 : (((@Zlength Int) (es)) = m)) (PreH12 : (ExtractionScale n_2 d e)) (PreH13 : (FactorExtract n n_2 d ps es e)) ,
  (int64Array.seg ( &( "ex" ) ) (0 : Int) (m + 1) (es ++ (e :: (@List.nil Int))))
  ** ((( &( "n" ) )) # Int64 |-> ((Z.quot n_2 d)))
  ** ((( &( "d" ) )) # Int64 |-> (d))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (int64Array.seg ( &( "pr" ) ) (0 : Int) (m + 1) (ps ++ (d :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "pr" ) ) (m + 1) 40)
  ** (int64Array.undef_seg ( &( "ex" ) ) (m + 1) 40)
|--
  “ (((Znth (m - (0 : Int)) (es ++ (e :: (@List.nil Int))) (0 : Int)) + 1) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_10_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (e : Int) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : ((Z.rem n_2 d) = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (2 <= d)) (PreH7 : (d <= n)) (PreH8 : ((0 : Int) <= m)) (PreH9 : (m <= 29)) (PreH10 : (((@Zlength Int) (ps)) = m)) (PreH11 : (((@Zlength Int) (es)) = m)) (PreH12 : (ExtractionScale n_2 d e)) (PreH13 : (FactorExtract n n_2 d ps es e)) ,
  (int64Array.seg ( &( "ex" ) ) (0 : Int) (m + 1) (es ++ (e :: (@List.nil Int))))
  ** ((( &( "n" ) )) # Int64 |-> ((Z.quot n_2 d)))
  ** ((( &( "d" ) )) # Int64 |-> (d))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (int64Array.seg ( &( "pr" ) ) (0 : Int) (m + 1) (ps ++ (d :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "pr" ) ) (m + 1) 40)
  ** (int64Array.undef_seg ( &( "ex" ) ) (m + 1) 40)
|--
  “ ((-9223372036854775808) <= ((Znth (m - (0 : Int)) (es ++ (e :: (@List.nil Int))) (0 : Int)) + 1)) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (e : Int) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : ((Z.rem n_2 d) = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (2 <= d)) (PreH7 : (d <= n)) (PreH8 : ((0 : Int) <= m)) (PreH9 : (m <= 29)) (PreH10 : (((@Zlength Int) (ps)) = m)) (PreH11 : (((@Zlength Int) (es)) = m)) (PreH12 : (ExtractionScale n_2 d e)) (PreH13 : (FactorExtract n n_2 d ps es e)) ,
  (int64Array.seg ( &( "ex" ) ) (0 : Int) (m + 1) (es ++ (e :: (@List.nil Int))))
  ** ((( &( "n" ) )) # Int64 |-> ((Z.quot n_2 d)))
  ** ((( &( "d" ) )) # Int64 |-> (d))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (int64Array.seg ( &( "pr" ) ) (0 : Int) (m + 1) (ps ++ (d :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "pr" ) ) (m + 1) 40)
  ** (int64Array.undef_seg ( &( "ex" ) ) (m + 1) 40)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (e : Int) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : ((Z.rem n_2 d) ≠ (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (2 <= d)) (PreH7 : (d <= n)) (PreH8 : ((0 : Int) <= m)) (PreH9 : (m <= 29)) (PreH10 : (((@Zlength Int) (ps)) = m)) (PreH11 : (((@Zlength Int) (es)) = m)) (PreH12 : (ExtractionScale n_2 d e)) (PreH13 : (FactorExtract n n_2 d ps es e)) ,
  ((( &( "n" ) )) # Int64 |-> (n_2))
  ** ((( &( "d" ) )) # Int64 |-> (d))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (int64Array.seg ( &( "pr" ) ) (0 : Int) (m + 1) (ps ++ (d :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "pr" ) ) (m + 1) 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) (m + 1) (es ++ (e :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "ex" ) ) (m + 1) 40)
|--
  “ ((m + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (m + 1)) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (e : Int) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : ((Z.rem n_2 d) ≠ (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (2 <= d)) (PreH7 : (d <= n)) (PreH8 : ((0 : Int) <= m)) (PreH9 : (m <= 29)) (PreH10 : (((@Zlength Int) (ps)) = m)) (PreH11 : (((@Zlength Int) (es)) = m)) (PreH12 : (ExtractionScale n_2 d e)) (PreH13 : (FactorExtract n n_2 d ps es e)) ,
  ((( &( "n" ) )) # Int64 |-> (n_2))
  ** ((( &( "d" ) )) # Int64 |-> (d))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (int64Array.seg ( &( "pr" ) ) (0 : Int) (m + 1) (ps ++ (d :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "pr" ) ) (m + 1) 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) (m + 1) (es ++ (e :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "ex" ) ) (m + 1) 40)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (e : Int) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : ((Z.rem n_2 d) ≠ (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (2 <= d)) (PreH7 : (d <= n)) (PreH8 : ((0 : Int) <= m)) (PreH9 : (m <= 29)) (PreH10 : (((@Zlength Int) (ps)) = m)) (PreH11 : (((@Zlength Int) (es)) = m)) (PreH12 : (ExtractionScale n_2 d e)) (PreH13 : (FactorExtract n n_2 d ps es e)) ,
  ((( &( "n" ) )) # Int64 |-> (n_2))
  ** ((( &( "d" ) )) # Int64 |-> (d))
  ** ((( &( "m" ) )) # Int |-> ((m + 1)))
  ** (int64Array.seg ( &( "pr" ) ) (0 : Int) (m + 1) (ps ++ (d :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "pr" ) ) (m + 1) 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) (m + 1) (es ++ (e :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "ex" ) ) (m + 1) 40)
|--
  “ ((d + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (d + 1)) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (e : Int) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : ((Z.rem n_2 d) ≠ (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (2 <= d)) (PreH7 : (d <= n)) (PreH8 : ((0 : Int) <= m)) (PreH9 : (m <= 29)) (PreH10 : (((@Zlength Int) (ps)) = m)) (PreH11 : (((@Zlength Int) (es)) = m)) (PreH12 : (ExtractionScale n_2 d e)) (PreH13 : (FactorExtract n n_2 d ps es e)) ,
  ((( &( "n" ) )) # Int64 |-> (n_2))
  ** ((( &( "d" ) )) # Int64 |-> (d))
  ** ((( &( "m" ) )) # Int |-> ((m + 1)))
  ** (int64Array.seg ( &( "pr" ) ) (0 : Int) (m + 1) (ps ++ (d :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "pr" ) ) (m + 1) 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) (m + 1) (es ++ (e :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "ex" ) ) (m + 1) 40)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : ((Z.rem n_2 d) ≠ (0 : Int))) (PreH2 : ((d * d) <= n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d) <= 1000000000000000000)) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Int) (ps)) = m)) (PreH13 : (((@Zlength Int) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es)) ,
  ((( &( "n" ) )) # Int64 |-> (n_2))
  ** ((( &( "d" ) )) # Int64 |-> (d))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  “ ((d + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (d + 1)) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : ((Z.rem n_2 d) ≠ (0 : Int))) (PreH2 : ((d * d) <= n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d) <= 1000000000000000000)) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Int) (ps)) = m)) (PreH13 : (((@Zlength Int) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es)) ,
  ((( &( "n" ) )) # Int64 |-> (n_2))
  ** ((( &( "d" ) )) # Int64 |-> (d))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : ((d * d) > n_2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (2 <= d)) (PreH7 : (d <= n)) (PreH8 : ((d * d) <= 1000000000000000000)) (PreH9 : ((0 : Int) <= m)) (PreH10 : (m <= 29)) (PreH11 : (((@Zlength Int) (ps)) = m)) (PreH12 : (((@Zlength Int) (es)) = m)) (PreH13 : (FactorScan n n_2 d ps es)) ,
  ((( &( "n" ) )) # Int64 |-> (n_2))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : (n_2 > 1)) (PreH2 : ((d * d) > n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d) <= 1000000000000000000)) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Int) (ps)) = m)) (PreH13 : (((@Zlength Int) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es)) ,
  (int64Array.seg ( &( "pr" ) ) (0 : Int) (m + 1) (ps ++ (n_2 :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "pr" ) ) (m + 1) 40)
  ** ((( &( "n" ) )) # Int64 |-> (n_2))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : (n_2 > 1)) (PreH2 : ((d * d) > n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d) <= 1000000000000000000)) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Int) (ps)) = m)) (PreH13 : (((@Zlength Int) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es)) ,
  (int64Array.seg ( &( "ex" ) ) (0 : Int) (m + 1) (es ++ (1 :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "ex" ) ) (m + 1) 40)
  ** (int64Array.seg ( &( "pr" ) ) (0 : Int) (m + 1) (ps ++ (n_2 :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "pr" ) ) (m + 1) 40)
  ** ((( &( "n" ) )) # Int64 |-> (n_2))
  ** ((( &( "m" ) )) # Int |-> (m))
|--
  “ ((m + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (m + 1)) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : (n_2 > 1)) (PreH2 : ((d * d) > n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d) <= 1000000000000000000)) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Int) (ps)) = m)) (PreH13 : (((@Zlength Int) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es)) ,
  (int64Array.seg ( &( "ex" ) ) (0 : Int) (m + 1) (es ++ (1 :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "ex" ) ) (m + 1) 40)
  ** (int64Array.seg ( &( "pr" ) ) (0 : Int) (m + 1) (ps ++ (n_2 :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "pr" ) ) (m + 1) 40)
  ** ((( &( "n" ) )) # Int64 |-> (n_2))
  ** ((( &( "m" ) )) # Int |-> (m))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= n_2)) (PreH4 : (n_2 <= n)) (PreH5 : (1 <= m)) (PreH6 : (m <= 30)) (PreH7 : (((@Zlength Int) (ps)) = m)) (PreH8 : (((@Zlength Int) (es)) = m)) (PreH9 : (PrimeFactorization n ps es)) ,
  ((( &( "maxe" ) )) # Int64 |->_)
  ** ((( &( "n" ) )) # Int64 |-> (n_2))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= n_2)) (PreH4 : (n_2 <= n)) (PreH5 : (1 <= m)) (PreH6 : (m <= 30)) (PreH7 : (((@Zlength Int) (ps)) = m)) (PreH8 : (((@Zlength Int) (es)) = m)) (PreH9 : (PrimeFactorization n ps es)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "maxe" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "n" ) )) # Int64 |-> (n_2))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (i : Int) (maxe : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Int) (ps)) = m)) (PreH9 : (((@Zlength Int) (es)) = m)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (PrefixMaximum es i maxe)) (PreH13 : (PrimeFactorization n ps es)) ,
  ((( &( "total" ) )) # Int64 |->_)
  ** ((( &( "n" ) )) # Int64 |-> (n_2))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "maxe" ) )) # Int64 |-> (maxe))
  ** (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (i : Int) (maxe : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) es (0 : Int)) > maxe)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Int) (ps)) = m)) (PreH10 : (((@Zlength Int) (es)) = m)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : (PrefixMaximum es i maxe)) (PreH14 : (PrimeFactorization n ps es)) ,
  (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** ((( &( "n" ) )) # Int64 |-> (n_2))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "maxe" ) )) # Int64 |-> ((Znth (i - (0 : Int)) es (0 : Int))))
  ** (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (i : Int) (maxe : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) es (0 : Int)) > maxe)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Int) (ps)) = m)) (PreH10 : (((@Zlength Int) (es)) = m)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : (PrefixMaximum es i maxe)) (PreH14 : (PrimeFactorization n ps es)) ,
  (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** ((( &( "n" ) )) # Int64 |-> (n_2))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "maxe" ) )) # Int64 |-> ((Znth (i - (0 : Int)) es (0 : Int))))
  ** (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (i : Int) (maxe : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) es (0 : Int)) <= maxe)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Int) (ps)) = m)) (PreH10 : (((@Zlength Int) (es)) = m)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : (PrefixMaximum es i maxe)) (PreH14 : (PrimeFactorization n ps es)) ,
  (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** ((( &( "n" ) )) # Int64 |-> (n_2))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "maxe" ) )) # Int64 |-> (maxe))
  ** (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (i : Int) (maxe : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) es (0 : Int)) <= maxe)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Int) (ps)) = m)) (PreH10 : (((@Zlength Int) (es)) = m)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : (PrefixMaximum es i maxe)) (PreH14 : (PrimeFactorization n ps es)) ,
  (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** ((( &( "n" ) )) # Int64 |-> (n_2))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "maxe" ) )) # Int64 |-> (maxe))
  ** (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (i : Int) (maxe : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Int) (ps)) = m)) (PreH9 : (((@Zlength Int) (es)) = m)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (PrefixMaximum es i maxe)) (PreH13 : (PrimeFactorization n ps es)) ,
  ((( &( "k" ) )) # Int64 |->_)
  ** ((( &( "total" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "n" ) )) # Int64 |-> (n_2))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "maxe" ) )) # Int64 |-> (maxe))
  ** (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (maxe : Int) (k : Int) (total : Int) ,
forall (PreH1 : (k <= maxe)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Int) (ps)) = m)) (PreH9 : (((@Zlength Int) (es)) = m)) (PreH10 : (1 <= maxe)) (PreH11 : (maxe <= 30)) (PreH12 : (1 <= k)) (PreH13 : (k <= (maxe + 1))) (PreH14 : (MaximumExponent es maxe)) (PreH15 : (LayerOptimalityCertificate n ps es maxe)) (PreH16 : (LayerSumPrefix n ps es maxe k total)) ,
  ((( &( "prod" ) )) # Int64 |->_)
  ** ((( &( "n" ) )) # Int64 |-> (n_2))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "maxe" ) )) # Int64 |-> (maxe))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (maxe : Int) (k : Int) (total : Int) ,
forall (PreH1 : (k <= maxe)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Int) (ps)) = m)) (PreH9 : (((@Zlength Int) (es)) = m)) (PreH10 : (1 <= maxe)) (PreH11 : (maxe <= 30)) (PreH12 : (1 <= k)) (PreH13 : (k <= (maxe + 1))) (PreH14 : (MaximumExponent es maxe)) (PreH15 : (LayerOptimalityCertificate n ps es maxe)) (PreH16 : (LayerSumPrefix n ps es maxe k total)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "prod" ) )) # Int64 |-> (1))
  ** ((( &( "n" ) )) # Int64 |-> (n_2))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "maxe" ) )) # Int64 |-> (maxe))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (maxe : Int) (k : Int) (i : Int) (total : Int) (prod_2 : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) es (0 : Int)) >= k)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Int) (ps)) = m)) (PreH10 : (((@Zlength Int) (es)) = m)) (PreH11 : (1 <= maxe)) (PreH12 : (maxe <= 30)) (PreH13 : (1 <= k)) (PreH14 : (k <= maxe)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= m)) (PreH17 : (MaximumExponent es maxe)) (PreH18 : (LayerOptimalityCertificate n ps es maxe)) (PreH19 : (LayerSumPrefix n ps es maxe k total)) (PreH20 : (LayerProductPrefix n ps es k i prod_2)) ,
  (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** ((( &( "n" ) )) # Int64 |-> (n_2))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "maxe" ) )) # Int64 |-> (maxe))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "prod" ) )) # Int64 |-> (prod_2))
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  “ ((prod_2 * (Znth (i - (0 : Int)) ps (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (prod_2 * (Znth (i - (0 : Int)) ps (0 : Int)))) ”
) ∨
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (maxe : Int) (k : Int) (i : Int) (total : Int) (prod_2 : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) es (0 : Int)) >= k)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Int) (ps)) = m)) (PreH10 : (((@Zlength Int) (es)) = m)) (PreH11 : (1 <= maxe)) (PreH12 : (maxe <= 30)) (PreH13 : (1 <= k)) (PreH14 : (k <= maxe)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= m)) (PreH17 : (MaximumExponent es maxe)) (PreH18 : (LayerOptimalityCertificate n ps es maxe)) (PreH19 : (LayerSumPrefix n ps es maxe k total)) (PreH20 : (LayerProductPrefix n ps es k i prod_2)) ,
  (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** ((( &( "n" ) )) # Int64 |-> (n_2))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "maxe" ) )) # Int64 |-> (maxe))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "prod" ) )) # Int64 |-> (prod_2))
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  “ ((prod_2 * (Znth (i - (0 : Int)) ps (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (prod_2 * (Znth (i - (0 : Int)) ps (0 : Int)))) ”
)

noncomputable def solver_safety_wit_32_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (maxe : Int) (k : Int) (i : Int) (total : Int) (prod_2 : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) es (0 : Int)) >= k)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Int) (ps)) = m)) (PreH10 : (((@Zlength Int) (es)) = m)) (PreH11 : (1 <= maxe)) (PreH12 : (maxe <= 30)) (PreH13 : (1 <= k)) (PreH14 : (k <= maxe)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= m)) (PreH17 : (MaximumExponent es maxe)) (PreH18 : (LayerOptimalityCertificate n ps es maxe)) (PreH19 : (LayerSumPrefix n ps es maxe k total)) (PreH20 : (LayerProductPrefix n ps es k i prod_2)) ,
  (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** ((( &( "n" ) )) # Int64 |-> (n_2))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "maxe" ) )) # Int64 |-> (maxe))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "prod" ) )) # Int64 |-> (prod_2))
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  “ ((prod_2 * (Znth (i - (0 : Int)) ps (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_32_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (maxe : Int) (k : Int) (i : Int) (total : Int) (prod_2 : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) es (0 : Int)) >= k)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Int) (ps)) = m)) (PreH10 : (((@Zlength Int) (es)) = m)) (PreH11 : (1 <= maxe)) (PreH12 : (maxe <= 30)) (PreH13 : (1 <= k)) (PreH14 : (k <= maxe)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= m)) (PreH17 : (MaximumExponent es maxe)) (PreH18 : (LayerOptimalityCertificate n ps es maxe)) (PreH19 : (LayerSumPrefix n ps es maxe k total)) (PreH20 : (LayerProductPrefix n ps es k i prod_2)) ,
  (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** ((( &( "n" ) )) # Int64 |-> (n_2))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "maxe" ) )) # Int64 |-> (maxe))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "prod" ) )) # Int64 |-> (prod_2))
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  “ ((-9223372036854775808) <= (prod_2 * (Znth (i - (0 : Int)) ps (0 : Int)))) ”

noncomputable def solver_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (maxe : Int) (k : Int) (i : Int) (total : Int) (prod_2 : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Int) (ps)) = m)) (PreH9 : (((@Zlength Int) (es)) = m)) (PreH10 : (1 <= maxe)) (PreH11 : (maxe <= 30)) (PreH12 : (1 <= k)) (PreH13 : (k <= maxe)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= m)) (PreH16 : (MaximumExponent es maxe)) (PreH17 : (LayerOptimalityCertificate n ps es maxe)) (PreH18 : (LayerSumPrefix n ps es maxe k total)) (PreH19 : (LayerProductPrefix n ps es k i prod_2)) ,
  ((( &( "n" ) )) # Int64 |-> (n_2))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "maxe" ) )) # Int64 |-> (maxe))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "prod" ) )) # Int64 |-> (prod_2))
  ** (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  “ ((total + prod_2) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (total + prod_2)) ”
) ∨
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (maxe : Int) (k : Int) (i : Int) (total : Int) (prod_2 : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Int) (ps)) = m)) (PreH9 : (((@Zlength Int) (es)) = m)) (PreH10 : (1 <= maxe)) (PreH11 : (maxe <= 30)) (PreH12 : (1 <= k)) (PreH13 : (k <= maxe)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= m)) (PreH16 : (MaximumExponent es maxe)) (PreH17 : (LayerOptimalityCertificate n ps es maxe)) (PreH18 : (LayerSumPrefix n ps es maxe k total)) (PreH19 : (LayerProductPrefix n ps es k i prod_2)) ,
  ((( &( "n" ) )) # Int64 |-> (n_2))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "maxe" ) )) # Int64 |-> (maxe))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "prod" ) )) # Int64 |-> (prod_2))
  ** (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  “ ((total + prod_2) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (total + prod_2)) ”
)

noncomputable def solver_safety_wit_33_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (maxe : Int) (k : Int) (i : Int) (total : Int) (prod_2 : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Int) (ps)) = m)) (PreH9 : (((@Zlength Int) (es)) = m)) (PreH10 : (1 <= maxe)) (PreH11 : (maxe <= 30)) (PreH12 : (1 <= k)) (PreH13 : (k <= maxe)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= m)) (PreH16 : (MaximumExponent es maxe)) (PreH17 : (LayerOptimalityCertificate n ps es maxe)) (PreH18 : (LayerSumPrefix n ps es maxe k total)) (PreH19 : (LayerProductPrefix n ps es k i prod_2)) ,
  ((( &( "n" ) )) # Int64 |-> (n_2))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "maxe" ) )) # Int64 |-> (maxe))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "prod" ) )) # Int64 |-> (prod_2))
  ** (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  “ ((total + prod_2) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_33_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (maxe : Int) (k : Int) (i : Int) (total : Int) (prod_2 : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Int) (ps)) = m)) (PreH9 : (((@Zlength Int) (es)) = m)) (PreH10 : (1 <= maxe)) (PreH11 : (maxe <= 30)) (PreH12 : (1 <= k)) (PreH13 : (k <= maxe)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= m)) (PreH16 : (MaximumExponent es maxe)) (PreH17 : (LayerOptimalityCertificate n ps es maxe)) (PreH18 : (LayerSumPrefix n ps es maxe k total)) (PreH19 : (LayerProductPrefix n ps es k i prod_2)) ,
  ((( &( "n" ) )) # Int64 |-> (n_2))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "maxe" ) )) # Int64 |-> (maxe))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "prod" ) )) # Int64 |-> (prod_2))
  ** (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  “ ((-9223372036854775808) <= (total + prod_2)) ”

noncomputable def solver_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (maxe : Int) (k : Int) (i : Int) (total : Int) (prod_2 : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) es (0 : Int)) >= k)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Int) (ps)) = m)) (PreH10 : (((@Zlength Int) (es)) = m)) (PreH11 : (1 <= maxe)) (PreH12 : (maxe <= 30)) (PreH13 : (1 <= k)) (PreH14 : (k <= maxe)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= m)) (PreH17 : (MaximumExponent es maxe)) (PreH18 : (LayerOptimalityCertificate n ps es maxe)) (PreH19 : (LayerSumPrefix n ps es maxe k total)) (PreH20 : (LayerProductPrefix n ps es k i prod_2)) ,
  (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** ((( &( "n" ) )) # Int64 |-> (n_2))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "maxe" ) )) # Int64 |-> (maxe))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "prod" ) )) # Int64 |-> ((prod_2 * (Znth (i - (0 : Int)) ps (0 : Int)))))
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (maxe : Int) (k : Int) (i : Int) (total : Int) (prod_2 : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) es (0 : Int)) >= k)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Int) (ps)) = m)) (PreH10 : (((@Zlength Int) (es)) = m)) (PreH11 : (1 <= maxe)) (PreH12 : (maxe <= 30)) (PreH13 : (1 <= k)) (PreH14 : (k <= maxe)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= m)) (PreH17 : (MaximumExponent es maxe)) (PreH18 : (LayerOptimalityCertificate n ps es maxe)) (PreH19 : (LayerSumPrefix n ps es maxe k total)) (PreH20 : (LayerProductPrefix n ps es k i prod_2)) ,
  (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** ((( &( "n" ) )) # Int64 |-> (n_2))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "maxe" ) )) # Int64 |-> (maxe))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "prod" ) )) # Int64 |-> ((prod_2 * (Znth (i - (0 : Int)) ps (0 : Int)))))
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (maxe : Int) (k : Int) (i : Int) (total : Int) (prod_2 : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) es (0 : Int)) < k)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Int) (ps)) = m)) (PreH10 : (((@Zlength Int) (es)) = m)) (PreH11 : (1 <= maxe)) (PreH12 : (maxe <= 30)) (PreH13 : (1 <= k)) (PreH14 : (k <= maxe)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= m)) (PreH17 : (MaximumExponent es maxe)) (PreH18 : (LayerOptimalityCertificate n ps es maxe)) (PreH19 : (LayerSumPrefix n ps es maxe k total)) (PreH20 : (LayerProductPrefix n ps es k i prod_2)) ,
  (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** ((( &( "n" ) )) # Int64 |-> (n_2))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "maxe" ) )) # Int64 |-> (maxe))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "prod" ) )) # Int64 |-> (prod_2))
  ** (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (maxe : Int) (k : Int) (i : Int) (total : Int) (prod_2 : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) es (0 : Int)) < k)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Int) (ps)) = m)) (PreH10 : (((@Zlength Int) (es)) = m)) (PreH11 : (1 <= maxe)) (PreH12 : (maxe <= 30)) (PreH13 : (1 <= k)) (PreH14 : (k <= maxe)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= m)) (PreH17 : (MaximumExponent es maxe)) (PreH18 : (LayerOptimalityCertificate n ps es maxe)) (PreH19 : (LayerSumPrefix n ps es maxe k total)) (PreH20 : (LayerProductPrefix n ps es k i prod_2)) ,
  (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** ((( &( "n" ) )) # Int64 |-> (n_2))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "maxe" ) )) # Int64 |-> (maxe))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "prod" ) )) # Int64 |-> (prod_2))
  ** (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (maxe : Int) (k : Int) (i : Int) (total : Int) (prod_2 : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Int) (ps)) = m)) (PreH9 : (((@Zlength Int) (es)) = m)) (PreH10 : (1 <= maxe)) (PreH11 : (maxe <= 30)) (PreH12 : (1 <= k)) (PreH13 : (k <= maxe)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= m)) (PreH16 : (MaximumExponent es maxe)) (PreH17 : (LayerOptimalityCertificate n ps es maxe)) (PreH18 : (LayerSumPrefix n ps es maxe k total)) (PreH19 : (LayerProductPrefix n ps es k i prod_2)) ,
  ((( &( "n" ) )) # Int64 |-> (n_2))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "maxe" ) )) # Int64 |-> (maxe))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "total" ) )) # Int64 |-> ((total + prod_2)))
  ** (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  “ ((k + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (k + 1)) ”

noncomputable def solver_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (maxe : Int) (k : Int) (i : Int) (total : Int) (prod_2 : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Int) (ps)) = m)) (PreH9 : (((@Zlength Int) (es)) = m)) (PreH10 : (1 <= maxe)) (PreH11 : (maxe <= 30)) (PreH12 : (1 <= k)) (PreH13 : (k <= maxe)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= m)) (PreH16 : (MaximumExponent es maxe)) (PreH17 : (LayerOptimalityCertificate n ps es maxe)) (PreH18 : (LayerSumPrefix n ps es maxe k total)) (PreH19 : (LayerProductPrefix n ps es k i prod_2)) ,
  ((( &( "n" ) )) # Int64 |-> (n_2))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "maxe" ) )) # Int64 |-> (maxe))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "total" ) )) # Int64 |-> ((total + prod_2)))
  ** (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 1000000000)) ,
  (int64Array.undef_full ( &( "ex" ) ) 40)
  ** (int64Array.undef_full ( &( "pr" ) ) 40)
|--
  EX ps : (List Int), EX es : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= n) ” &&
  “ (2 <= 2) ” &&
  “ (2 <= n) ” &&
  “ ((2 * 2) <= 1000000000000000000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 29) ” &&
  “ (((@Zlength Int) (ps)) = (0 : Int)) ” &&
  “ (((@Zlength Int) (es)) = (0 : Int)) ” &&
  “ (FactorScan n n 2 ps es) ”
  &&  (int64Array.seg ( &( "pr" ) ) (0 : Int) (0 : Int) ps)
  ** (int64Array.undef_seg ( &( "pr" ) ) (0 : Int) 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) (0 : Int) es)
  ** (int64Array.undef_seg ( &( "ex" ) ) (0 : Int) 40)
) ∨
(
forall (n : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 1000000000)) ,
  TT && emp 
|--
  “ (FactorScan n n 2 (@List.nil Int) (@List.nil Int)) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 1000000000)) ,
  (FactorScan n n 2 (@List.nil Int) (@List.nil Int))

noncomputable def solver_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 1000000000)) ,
  (((@Zlength Int) ((@List.nil Int))) = (0 : Int))

noncomputable def solver_entail_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 1000000000)) ,
  (((@Zlength Int) ((@List.nil Int))) = (0 : Int))

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : ((Z.rem n_2 d) = (0 : Int))) (PreH2 : ((d * d) <= n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d) <= 1000000000000000000)) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Int) (ps)) = m)) (PreH13 : (((@Zlength Int) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es)) ,
  (int64Array.seg ( &( "ex" ) ) (0 : Int) (m + 1) (es ++ ((0 : Int) :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "ex" ) ) (m + 1) 40)
  ** (int64Array.seg ( &( "pr" ) ) (0 : Int) (m + 1) (ps ++ (d :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "pr" ) ) (m + 1) 40)
|--
  EX ps_2 : (List Int), EX es_2 : (List Int), EX e : Int,
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= n) ” &&
  “ (2 <= d) ” &&
  “ (d <= n) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 29) ” &&
  “ (((@Zlength Int) (ps_2)) = m) ” &&
  “ (((@Zlength Int) (es_2)) = m) ” &&
  “ (ExtractionScale n_2 d e) ” &&
  “ (FactorExtract n n_2 d ps_2 es_2 e) ”
  &&  (int64Array.seg ( &( "pr" ) ) (0 : Int) (m + 1) (ps_2 ++ (d :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "pr" ) ) (m + 1) 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) (m + 1) (es_2 ++ (e :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "ex" ) ) (m + 1) 40)
) ∨
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : ((Z.rem n_2 d) = (0 : Int))) (PreH2 : ((d * d) <= n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d) <= 1000000000000000000)) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Int) (ps)) = m)) (PreH13 : (((@Zlength Int) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es)) ,
  TT && emp 
|--
  “ (FactorExtract n n_2 d ps es (0 : Int)) ” &&
  “ (ExtractionScale n_2 d (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : ((Z.rem n_2 d) = (0 : Int))) (PreH2 : ((d * d) <= n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d) <= 1000000000000000000)) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Int) (ps)) = m)) (PreH13 : (((@Zlength Int) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es)) ,
  (FactorExtract n n_2 d ps es (0 : Int))

noncomputable def solver_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : ((Z.rem n_2 d) = (0 : Int))) (PreH2 : ((d * d) <= n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d) <= 1000000000000000000)) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Int) (ps)) = m)) (PreH13 : (((@Zlength Int) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es)) ,
  (ExtractionScale n_2 d (0 : Int))

noncomputable def solver_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (ps : (List Int)) (es : (List Int)) (e : Int) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : ((Z.rem n_2 d) = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (2 <= d)) (PreH7 : (d <= n)) (PreH8 : ((0 : Int) <= m)) (PreH9 : (m <= 29)) (PreH10 : (((@Zlength Int) (ps)) = m)) (PreH11 : (((@Zlength Int) (es)) = m)) (PreH12 : (ExtractionScale n_2 d e)) (PreH13 : (FactorExtract n n_2 d ps es e)) ,
  (int64Array.full ( &( "ex" ) ) (m + 1) ((@replace_Znth Int) (m) (((Znth (m - (0 : Int)) (es ++ (e :: (@List.nil Int))) (0 : Int)) + 1)) ((es ++ (e :: (@List.nil Int))))))
  ** (int64Array.seg ( &( "pr" ) ) (0 : Int) (m + 1) (ps ++ (d :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "pr" ) ) (m + 1) 40)
  ** (int64Array.undef_seg ( &( "ex" ) ) (m + 1) 40)
|--
  EX ps_2 : (List Int), EX es_2 : (List Int), EX e_2 : Int,
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= (Z.quot n_2 d)) ” &&
  “ ((Z.quot n_2 d) <= n) ” &&
  “ (2 <= d) ” &&
  “ (d <= n) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 29) ” &&
  “ (((@Zlength Int) (ps_2)) = m) ” &&
  “ (((@Zlength Int) (es_2)) = m) ” &&
  “ (ExtractionScale (Z.quot n_2 d) d e_2) ” &&
  “ (FactorExtract n (Z.quot n_2 d) d ps_2 es_2 e_2) ”
  &&  (int64Array.seg ( &( "pr" ) ) (0 : Int) (m + 1) (ps_2 ++ (d :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "pr" ) ) (m + 1) 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) (m + 1) (es_2 ++ (e_2 :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "ex" ) ) (m + 1) 40)
) ∨
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (e : Int) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : ((Z.rem n_2 d) = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (2 <= d)) (PreH7 : (d <= n)) (PreH8 : ((0 : Int) <= m)) (PreH9 : (m <= 29)) (PreH10 : (((@Zlength Int) (ps)) = m)) (PreH11 : (((@Zlength Int) (es)) = m)) (PreH12 : (ExtractionScale n_2 d e)) (PreH13 : (FactorExtract n n_2 d ps es e)) ,
  (int64Array.full ( &( "ex" ) ) (m + 1) ((@replace_Znth Int) (m) (((Znth (m - (0 : Int)) (es ++ (e :: (@List.nil Int))) (0 : Int)) + 1)) ((es ++ (e :: (@List.nil Int))))))
|--
  EX ps_2 : (List Int), EX es_2 : (List Int), EX e_2 : Int,
  “ ((ps ++ (d :: (@List.nil Int))) = (ps_2 ++ (d :: (@List.nil Int)))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= (Z.quot n_2 d)) ” &&
  “ ((Z.quot n_2 d) <= n) ” &&
  “ (2 <= d) ” &&
  “ (d <= n) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 29) ” &&
  “ (((@Zlength Int) (ps_2)) = m) ” &&
  “ (((@Zlength Int) (es_2)) = m) ” &&
  “ (ExtractionScale (Z.quot n_2 d) d e_2) ” &&
  “ (FactorExtract n (Z.quot n_2 d) d ps_2 es_2 e_2) ”
  &&  (int64Array.seg ( &( "ex" ) ) (0 : Int) (m + 1) (es_2 ++ (e_2 :: (@List.nil Int))))
)

noncomputable def solver_entail_wit_4_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (ps : (List Int)) (es : (List Int)) (e : Int) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : ((Z.rem n_2 d) ≠ (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (2 <= d)) (PreH7 : (d <= n)) (PreH8 : ((0 : Int) <= m)) (PreH9 : (m <= 29)) (PreH10 : (((@Zlength Int) (ps)) = m)) (PreH11 : (((@Zlength Int) (es)) = m)) (PreH12 : (ExtractionScale n_2 d e)) (PreH13 : (FactorExtract n n_2 d ps es e)) ,
  (int64Array.seg ( &( "pr" ) ) (0 : Int) (m + 1) (ps ++ (d :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "pr" ) ) (m + 1) 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) (m + 1) (es ++ (e :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "ex" ) ) (m + 1) 40)
|--
  EX ps_2 : (List Int), EX es_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= n) ” &&
  “ (2 <= (d + 1)) ” &&
  “ ((d + 1) <= n) ” &&
  “ (((d + 1) * (d + 1)) <= 1000000000000000000) ” &&
  “ ((0 : Int) <= (m + 1)) ” &&
  “ ((m + 1) <= 29) ” &&
  “ (((@Zlength Int) (ps_2)) = (m + 1)) ” &&
  “ (((@Zlength Int) (es_2)) = (m + 1)) ” &&
  “ (FactorScan n n_2 (d + 1) ps_2 es_2) ”
  &&  (int64Array.seg ( &( "pr" ) ) (0 : Int) (m + 1) ps_2)
  ** (int64Array.undef_seg ( &( "pr" ) ) (m + 1) 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) (m + 1) es_2)
  ** (int64Array.undef_seg ( &( "ex" ) ) (m + 1) 40)
) ∨
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (e : Int) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : ((Z.rem n_2 d) ≠ (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (2 <= d)) (PreH7 : (d <= n)) (PreH8 : ((0 : Int) <= m)) (PreH9 : (m <= 29)) (PreH10 : (((@Zlength Int) (ps)) = m)) (PreH11 : (((@Zlength Int) (es)) = m)) (PreH12 : (ExtractionScale n_2 d e)) (PreH13 : (FactorExtract n n_2 d ps es e)) ,
  TT && emp 
|--
  “ (FactorScan n n_2 (d + 1) (ps ++ (d :: (@List.nil Int))) (es ++ (e :: (@List.nil Int)))) ” &&
  “ (((@Zlength Int) ((es ++ (e :: (@List.nil Int))))) = (m + 1)) ” &&
  “ (((@Zlength Int) ((ps ++ (d :: (@List.nil Int))))) = (m + 1)) ” &&
  “ ((m + 1) <= 29) ” &&
  “ (((d + 1) * (d + 1)) <= 1000000000000000000) ” &&
  “ ((d + 1) <= n) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (e : Int) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : ((Z.rem n_2 d) ≠ (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (2 <= d)) (PreH7 : (d <= n)) (PreH8 : ((0 : Int) <= m)) (PreH9 : (m <= 29)) (PreH10 : (((@Zlength Int) (ps)) = m)) (PreH11 : (((@Zlength Int) (es)) = m)) (PreH12 : (ExtractionScale n_2 d e)) (PreH13 : (FactorExtract n n_2 d ps es e)) ,
  (FactorScan n n_2 (d + 1) (ps ++ (d :: (@List.nil Int))) (es ++ (e :: (@List.nil Int))))

noncomputable def solver_entail_wit_4_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (e : Int) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : ((Z.rem n_2 d) ≠ (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (2 <= d)) (PreH7 : (d <= n)) (PreH8 : ((0 : Int) <= m)) (PreH9 : (m <= 29)) (PreH10 : (((@Zlength Int) (ps)) = m)) (PreH11 : (((@Zlength Int) (es)) = m)) (PreH12 : (ExtractionScale n_2 d e)) (PreH13 : (FactorExtract n n_2 d ps es e)) ,
  (((@Zlength Int) ((es ++ (e :: (@List.nil Int))))) = (m + 1))

noncomputable def solver_entail_wit_4_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (e : Int) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : ((Z.rem n_2 d) ≠ (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (2 <= d)) (PreH7 : (d <= n)) (PreH8 : ((0 : Int) <= m)) (PreH9 : (m <= 29)) (PreH10 : (((@Zlength Int) (ps)) = m)) (PreH11 : (((@Zlength Int) (es)) = m)) (PreH12 : (ExtractionScale n_2 d e)) (PreH13 : (FactorExtract n n_2 d ps es e)) ,
  (((@Zlength Int) ((ps ++ (d :: (@List.nil Int))))) = (m + 1))

noncomputable def solver_entail_wit_4_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (e : Int) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : ((Z.rem n_2 d) ≠ (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (2 <= d)) (PreH7 : (d <= n)) (PreH8 : ((0 : Int) <= m)) (PreH9 : (m <= 29)) (PreH10 : (((@Zlength Int) (ps)) = m)) (PreH11 : (((@Zlength Int) (es)) = m)) (PreH12 : (ExtractionScale n_2 d e)) (PreH13 : (FactorExtract n n_2 d ps es e)) ,
  ((m + 1) <= 29)

noncomputable def solver_entail_wit_4_1_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (e : Int) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : ((Z.rem n_2 d) ≠ (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (2 <= d)) (PreH7 : (d <= n)) (PreH8 : ((0 : Int) <= m)) (PreH9 : (m <= 29)) (PreH10 : (((@Zlength Int) (ps)) = m)) (PreH11 : (((@Zlength Int) (es)) = m)) (PreH12 : (ExtractionScale n_2 d e)) (PreH13 : (FactorExtract n n_2 d ps es e)) ,
  (((d + 1) * (d + 1)) <= 1000000000000000000)

noncomputable def solver_entail_wit_4_1_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (e : Int) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : ((Z.rem n_2 d) ≠ (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (2 <= d)) (PreH7 : (d <= n)) (PreH8 : ((0 : Int) <= m)) (PreH9 : (m <= 29)) (PreH10 : (((@Zlength Int) (ps)) = m)) (PreH11 : (((@Zlength Int) (es)) = m)) (PreH12 : (ExtractionScale n_2 d e)) (PreH13 : (FactorExtract n n_2 d ps es e)) ,
  ((d + 1) <= n)

noncomputable def solver_entail_wit_4_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : ((Z.rem n_2 d) ≠ (0 : Int))) (PreH2 : ((d * d) <= n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d) <= 1000000000000000000)) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Int) (ps)) = m)) (PreH13 : (((@Zlength Int) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es)) ,
  (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  EX ps_2 : (List Int), EX es_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= n) ” &&
  “ (2 <= (d + 1)) ” &&
  “ ((d + 1) <= n) ” &&
  “ (((d + 1) * (d + 1)) <= 1000000000000000000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 29) ” &&
  “ (((@Zlength Int) (ps_2)) = m) ” &&
  “ (((@Zlength Int) (es_2)) = m) ” &&
  “ (FactorScan n n_2 (d + 1) ps_2 es_2) ”
  &&  (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps_2)
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) m es_2)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
) ∨
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : ((Z.rem n_2 d) ≠ (0 : Int))) (PreH2 : ((d * d) <= n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d) <= 1000000000000000000)) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Int) (ps)) = m)) (PreH13 : (((@Zlength Int) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es)) ,
  TT && emp 
|--
  “ (FactorScan n n_2 (d + 1) ps es) ” &&
  “ (((d + 1) * (d + 1)) <= 1000000000000000000) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : ((Z.rem n_2 d) ≠ (0 : Int))) (PreH2 : ((d * d) <= n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d) <= 1000000000000000000)) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Int) (ps)) = m)) (PreH13 : (((@Zlength Int) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es)) ,
  (FactorScan n n_2 (d + 1) ps es)

noncomputable def solver_entail_wit_4_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : ((Z.rem n_2 d) ≠ (0 : Int))) (PreH2 : ((d * d) <= n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d) <= 1000000000000000000)) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Int) (ps)) = m)) (PreH13 : (((@Zlength Int) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es)) ,
  (((d + 1) * (d + 1)) <= 1000000000000000000)

noncomputable def solver_entail_wit_5_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : (n_2 > 1)) (PreH2 : ((d * d) > n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d) <= 1000000000000000000)) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Int) (ps)) = m)) (PreH13 : (((@Zlength Int) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es)) ,
  (int64Array.seg ( &( "ex" ) ) (0 : Int) (m + 1) (es ++ (1 :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "ex" ) ) (m + 1) 40)
  ** (int64Array.seg ( &( "pr" ) ) (0 : Int) (m + 1) (ps ++ (n_2 :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "pr" ) ) (m + 1) 40)
|--
  EX ps_2 : (List Int), EX es_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= n) ” &&
  “ (1 <= (m + 1)) ” &&
  “ ((m + 1) <= 30) ” &&
  “ (((@Zlength Int) (ps_2)) = (m + 1)) ” &&
  “ (((@Zlength Int) (es_2)) = (m + 1)) ” &&
  “ (PrimeFactorization n ps_2 es_2) ”
  &&  (int64Array.seg ( &( "pr" ) ) (0 : Int) (m + 1) ps_2)
  ** (int64Array.undef_seg ( &( "pr" ) ) (m + 1) 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) (m + 1) es_2)
  ** (int64Array.undef_seg ( &( "ex" ) ) (m + 1) 40)
) ∨
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : (n_2 > 1)) (PreH2 : ((d * d) > n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d) <= 1000000000000000000)) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Int) (ps)) = m)) (PreH13 : (((@Zlength Int) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es)) ,
  TT && emp 
|--
  “ (PrimeFactorization n (ps ++ (n_2 :: (@List.nil Int))) (es ++ (1 :: (@List.nil Int)))) ” &&
  “ (((@Zlength Int) ((es ++ (1 :: (@List.nil Int))))) = (m + 1)) ” &&
  “ (((@Zlength Int) ((ps ++ (n_2 :: (@List.nil Int))))) = (m + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : (n_2 > 1)) (PreH2 : ((d * d) > n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d) <= 1000000000000000000)) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Int) (ps)) = m)) (PreH13 : (((@Zlength Int) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es)) ,
  (PrimeFactorization n (ps ++ (n_2 :: (@List.nil Int))) (es ++ (1 :: (@List.nil Int))))

noncomputable def solver_entail_wit_5_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : (n_2 > 1)) (PreH2 : ((d * d) > n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d) <= 1000000000000000000)) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Int) (ps)) = m)) (PreH13 : (((@Zlength Int) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es)) ,
  (((@Zlength Int) ((es ++ (1 :: (@List.nil Int))))) = (m + 1))

noncomputable def solver_entail_wit_5_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : (n_2 > 1)) (PreH2 : ((d * d) > n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d) <= 1000000000000000000)) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Int) (ps)) = m)) (PreH13 : (((@Zlength Int) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es)) ,
  (((@Zlength Int) ((ps ++ (n_2 :: (@List.nil Int))))) = (m + 1))

noncomputable def solver_entail_wit_5_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : (n_2 <= 1)) (PreH2 : ((d * d) > n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d) <= 1000000000000000000)) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Int) (ps)) = m)) (PreH13 : (((@Zlength Int) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es)) ,
  (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  EX ps_2 : (List Int), EX es_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= n) ” &&
  “ (1 <= m) ” &&
  “ (m <= 30) ” &&
  “ (((@Zlength Int) (ps_2)) = m) ” &&
  “ (((@Zlength Int) (es_2)) = m) ” &&
  “ (PrimeFactorization n ps_2 es_2) ”
  &&  (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps_2)
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) m es_2)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
) ∨
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : (n_2 <= 1)) (PreH2 : ((d * d) > n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d) <= 1000000000000000000)) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Int) (ps)) = m)) (PreH13 : (((@Zlength Int) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es)) ,
  TT && emp 
|--
  “ (PrimeFactorization n ps es) ” &&
  “ (1 <= m) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : (n_2 <= 1)) (PreH2 : ((d * d) > n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d) <= 1000000000000000000)) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Int) (ps)) = m)) (PreH13 : (((@Zlength Int) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es)) ,
  (PrimeFactorization n ps es)

noncomputable def solver_entail_wit_5_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : (n_2 <= 1)) (PreH2 : ((d * d) > n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d) <= 1000000000000000000)) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Int) (ps)) = m)) (PreH13 : (((@Zlength Int) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es)) ,
  (1 <= m)

noncomputable def solver_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= n_2)) (PreH4 : (n_2 <= n)) (PreH5 : (1 <= m)) (PreH6 : (m <= 30)) (PreH7 : (((@Zlength Int) (ps)) = m)) (PreH8 : (((@Zlength Int) (es)) = m)) (PreH9 : (PrimeFactorization n ps es)) ,
  (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  EX ps_2 : (List Int), EX es_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= n) ” &&
  “ (1 <= m) ” &&
  “ (m <= 30) ” &&
  “ (((@Zlength Int) (ps_2)) = m) ” &&
  “ (((@Zlength Int) (es_2)) = m) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (PrefixMaximum es_2 (0 : Int) (0 : Int)) ” &&
  “ (PrimeFactorization n ps_2 es_2) ”
  &&  (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps_2)
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) m es_2)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
) ∨
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= n_2)) (PreH4 : (n_2 <= n)) (PreH5 : (1 <= m)) (PreH6 : (m <= 30)) (PreH7 : (((@Zlength Int) (ps)) = m)) (PreH8 : (((@Zlength Int) (es)) = m)) (PreH9 : (PrimeFactorization n ps es)) ,
  TT && emp 
|--
  “ (PrefixMaximum es (0 : Int) (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= n_2)) (PreH4 : (n_2 <= n)) (PreH5 : (1 <= m)) (PreH6 : (m <= 30)) (PreH7 : (((@Zlength Int) (ps)) = m)) (PreH8 : (((@Zlength Int) (es)) = m)) (PreH9 : (PrimeFactorization n ps es)) ,
  (PrefixMaximum es (0 : Int) (0 : Int))

noncomputable def solver_entail_wit_7_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (i : Int) (maxe : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) es (0 : Int)) > maxe)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Int) (ps)) = m)) (PreH10 : (((@Zlength Int) (es)) = m)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : (PrefixMaximum es i maxe)) (PreH14 : (PrimeFactorization n ps es)) ,
  (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  EX ps_2 : (List Int), EX es_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= n) ” &&
  “ (1 <= m) ” &&
  “ (m <= 30) ” &&
  “ (((@Zlength Int) (ps_2)) = m) ” &&
  “ (((@Zlength Int) (es_2)) = m) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ (PrefixMaximum es_2 (i + 1) (Znth (i - (0 : Int)) es (0 : Int))) ” &&
  “ (PrimeFactorization n ps_2 es_2) ”
  &&  (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps_2)
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) m es_2)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
) ∨
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (i : Int) (maxe : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) es (0 : Int)) > maxe)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Int) (ps)) = m)) (PreH10 : (((@Zlength Int) (es)) = m)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : (PrefixMaximum es i maxe)) (PreH14 : (PrimeFactorization n ps es)) ,
  TT && emp 
|--
  “ (PrefixMaximum es (i + 1) (Znth (i - (0 : Int)) es (0 : Int))) ”
  &&  emp
)

noncomputable def solver_entail_wit_7_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (i : Int) (maxe : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) es (0 : Int)) > maxe)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Int) (ps)) = m)) (PreH10 : (((@Zlength Int) (es)) = m)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : (PrefixMaximum es i maxe)) (PreH14 : (PrimeFactorization n ps es)) ,
  (PrefixMaximum es (i + 1) (Znth (i - (0 : Int)) es (0 : Int)))

noncomputable def solver_entail_wit_7_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (i : Int) (maxe : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) es (0 : Int)) <= maxe)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Int) (ps)) = m)) (PreH10 : (((@Zlength Int) (es)) = m)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : (PrefixMaximum es i maxe)) (PreH14 : (PrimeFactorization n ps es)) ,
  (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  EX ps_2 : (List Int), EX es_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= n) ” &&
  “ (1 <= m) ” &&
  “ (m <= 30) ” &&
  “ (((@Zlength Int) (ps_2)) = m) ” &&
  “ (((@Zlength Int) (es_2)) = m) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ (PrefixMaximum es_2 (i + 1) maxe) ” &&
  “ (PrimeFactorization n ps_2 es_2) ”
  &&  (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps_2)
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) m es_2)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
) ∨
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (i : Int) (maxe : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) es (0 : Int)) <= maxe)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Int) (ps)) = m)) (PreH10 : (((@Zlength Int) (es)) = m)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : (PrefixMaximum es i maxe)) (PreH14 : (PrimeFactorization n ps es)) ,
  TT && emp 
|--
  “ (PrefixMaximum es (i + 1) maxe) ”
  &&  emp
)

noncomputable def solver_entail_wit_7_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (i : Int) (maxe : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) es (0 : Int)) <= maxe)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Int) (ps)) = m)) (PreH10 : (((@Zlength Int) (es)) = m)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : (PrefixMaximum es i maxe)) (PreH14 : (PrimeFactorization n ps es)) ,
  (PrefixMaximum es (i + 1) maxe)

noncomputable def solver_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (i : Int) (maxe : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Int) (ps)) = m)) (PreH9 : (((@Zlength Int) (es)) = m)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (PrefixMaximum es i maxe)) (PreH13 : (PrimeFactorization n ps es)) ,
  (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  EX ps_2 : (List Int), EX es_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= n) ” &&
  “ (1 <= m) ” &&
  “ (m <= 30) ” &&
  “ (((@Zlength Int) (ps_2)) = m) ” &&
  “ (((@Zlength Int) (es_2)) = m) ” &&
  “ (1 <= maxe) ” &&
  “ (maxe <= 30) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (maxe + 1)) ” &&
  “ (MaximumExponent es_2 maxe) ” &&
  “ (LayerOptimalityCertificate n ps_2 es_2 maxe) ” &&
  “ (LayerSumPrefix n ps_2 es_2 maxe 1 (0 : Int)) ”
  &&  (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps_2)
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) m es_2)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
) ∨
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (i : Int) (maxe : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Int) (ps)) = m)) (PreH9 : (((@Zlength Int) (es)) = m)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (PrefixMaximum es i maxe)) (PreH13 : (PrimeFactorization n ps es)) ,
  TT && emp 
|--
  “ (LayerSumPrefix n ps es maxe 1 (0 : Int)) ” &&
  “ (LayerOptimalityCertificate n ps es maxe) ” &&
  “ (MaximumExponent es maxe) ” &&
  “ (1 <= (maxe + 1)) ” &&
  “ (maxe <= 30) ” &&
  “ (1 <= maxe) ”
  &&  emp
)

noncomputable def solver_entail_wit_8_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (i : Int) (maxe : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Int) (ps)) = m)) (PreH9 : (((@Zlength Int) (es)) = m)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (PrefixMaximum es i maxe)) (PreH13 : (PrimeFactorization n ps es)) ,
  (LayerSumPrefix n ps es maxe 1 (0 : Int))

noncomputable def solver_entail_wit_8_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (i : Int) (maxe : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Int) (ps)) = m)) (PreH9 : (((@Zlength Int) (es)) = m)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (PrefixMaximum es i maxe)) (PreH13 : (PrimeFactorization n ps es)) ,
  (LayerOptimalityCertificate n ps es maxe)

noncomputable def solver_entail_wit_8_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (i : Int) (maxe : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Int) (ps)) = m)) (PreH9 : (((@Zlength Int) (es)) = m)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (PrefixMaximum es i maxe)) (PreH13 : (PrimeFactorization n ps es)) ,
  (MaximumExponent es maxe)

noncomputable def solver_entail_wit_8_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (i : Int) (maxe : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Int) (ps)) = m)) (PreH9 : (((@Zlength Int) (es)) = m)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (PrefixMaximum es i maxe)) (PreH13 : (PrimeFactorization n ps es)) ,
  (1 <= (maxe + 1))

noncomputable def solver_entail_wit_8_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (i : Int) (maxe : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Int) (ps)) = m)) (PreH9 : (((@Zlength Int) (es)) = m)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (PrefixMaximum es i maxe)) (PreH13 : (PrimeFactorization n ps es)) ,
  (maxe <= 30)

noncomputable def solver_entail_wit_8_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (i : Int) (maxe : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Int) (ps)) = m)) (PreH9 : (((@Zlength Int) (es)) = m)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (PrefixMaximum es i maxe)) (PreH13 : (PrimeFactorization n ps es)) ,
  (1 <= maxe)

noncomputable def solver_entail_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (maxe : Int) (k : Int) (total : Int) ,
forall (PreH1 : (k <= maxe)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Int) (ps)) = m)) (PreH9 : (((@Zlength Int) (es)) = m)) (PreH10 : (1 <= maxe)) (PreH11 : (maxe <= 30)) (PreH12 : (1 <= k)) (PreH13 : (k <= (maxe + 1))) (PreH14 : (MaximumExponent es maxe)) (PreH15 : (LayerOptimalityCertificate n ps es maxe)) (PreH16 : (LayerSumPrefix n ps es maxe k total)) ,
  (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  EX ps_2 : (List Int), EX es_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= n) ” &&
  “ (1 <= m) ” &&
  “ (m <= 30) ” &&
  “ (((@Zlength Int) (ps_2)) = m) ” &&
  “ (((@Zlength Int) (es_2)) = m) ” &&
  “ (1 <= maxe) ” &&
  “ (maxe <= 30) ” &&
  “ (1 <= k) ” &&
  “ (k <= maxe) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (MaximumExponent es_2 maxe) ” &&
  “ (LayerOptimalityCertificate n ps_2 es_2 maxe) ” &&
  “ (LayerSumPrefix n ps_2 es_2 maxe k total) ” &&
  “ (LayerProductPrefix n ps_2 es_2 k (0 : Int) 1) ”
  &&  (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps_2)
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) m es_2)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
) ∨
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (maxe : Int) (k : Int) (total : Int) ,
forall (PreH1 : (k <= maxe)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Int) (ps)) = m)) (PreH9 : (((@Zlength Int) (es)) = m)) (PreH10 : (1 <= maxe)) (PreH11 : (maxe <= 30)) (PreH12 : (1 <= k)) (PreH13 : (k <= (maxe + 1))) (PreH14 : (MaximumExponent es maxe)) (PreH15 : (LayerOptimalityCertificate n ps es maxe)) (PreH16 : (LayerSumPrefix n ps es maxe k total)) ,
  TT && emp 
|--
  “ (LayerProductPrefix n ps es k (0 : Int) 1) ”
  &&  emp
)

noncomputable def solver_entail_wit_9_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (maxe : Int) (k : Int) (total : Int) ,
forall (PreH1 : (k <= maxe)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Int) (ps)) = m)) (PreH9 : (((@Zlength Int) (es)) = m)) (PreH10 : (1 <= maxe)) (PreH11 : (maxe <= 30)) (PreH12 : (1 <= k)) (PreH13 : (k <= (maxe + 1))) (PreH14 : (MaximumExponent es maxe)) (PreH15 : (LayerOptimalityCertificate n ps es maxe)) (PreH16 : (LayerSumPrefix n ps es maxe k total)) ,
  (LayerProductPrefix n ps es k (0 : Int) 1)

noncomputable def solver_entail_wit_10_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (maxe : Int) (k : Int) (i : Int) (total : Int) (prod_2 : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) es (0 : Int)) >= k)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Int) (ps)) = m)) (PreH10 : (((@Zlength Int) (es)) = m)) (PreH11 : (1 <= maxe)) (PreH12 : (maxe <= 30)) (PreH13 : (1 <= k)) (PreH14 : (k <= maxe)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= m)) (PreH17 : (MaximumExponent es maxe)) (PreH18 : (LayerOptimalityCertificate n ps es maxe)) (PreH19 : (LayerSumPrefix n ps es maxe k total)) (PreH20 : (LayerProductPrefix n ps es k i prod_2)) ,
  (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  EX ps_2 : (List Int), EX es_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= n) ” &&
  “ (1 <= m) ” &&
  “ (m <= 30) ” &&
  “ (((@Zlength Int) (ps_2)) = m) ” &&
  “ (((@Zlength Int) (es_2)) = m) ” &&
  “ (1 <= maxe) ” &&
  “ (maxe <= 30) ” &&
  “ (1 <= k) ” &&
  “ (k <= maxe) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ (MaximumExponent es_2 maxe) ” &&
  “ (LayerOptimalityCertificate n ps_2 es_2 maxe) ” &&
  “ (LayerSumPrefix n ps_2 es_2 maxe k total) ” &&
  “ (LayerProductPrefix n ps_2 es_2 k (i + 1) (prod_2 * (Znth (i - (0 : Int)) ps (0 : Int)))) ”
  &&  (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps_2)
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) m es_2)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
) ∨
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (maxe : Int) (k : Int) (i : Int) (total : Int) (prod_2 : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) es (0 : Int)) >= k)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Int) (ps)) = m)) (PreH10 : (((@Zlength Int) (es)) = m)) (PreH11 : (1 <= maxe)) (PreH12 : (maxe <= 30)) (PreH13 : (1 <= k)) (PreH14 : (k <= maxe)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= m)) (PreH17 : (MaximumExponent es maxe)) (PreH18 : (LayerOptimalityCertificate n ps es maxe)) (PreH19 : (LayerSumPrefix n ps es maxe k total)) (PreH20 : (LayerProductPrefix n ps es k i prod_2)) ,
  TT && emp 
|--
  “ (LayerProductPrefix n ps es k (i + 1) (prod_2 * (Znth (i - (0 : Int)) ps (0 : Int)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_10_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (maxe : Int) (k : Int) (i : Int) (total : Int) (prod_2 : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) es (0 : Int)) >= k)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Int) (ps)) = m)) (PreH10 : (((@Zlength Int) (es)) = m)) (PreH11 : (1 <= maxe)) (PreH12 : (maxe <= 30)) (PreH13 : (1 <= k)) (PreH14 : (k <= maxe)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= m)) (PreH17 : (MaximumExponent es maxe)) (PreH18 : (LayerOptimalityCertificate n ps es maxe)) (PreH19 : (LayerSumPrefix n ps es maxe k total)) (PreH20 : (LayerProductPrefix n ps es k i prod_2)) ,
  (LayerProductPrefix n ps es k (i + 1) (prod_2 * (Znth (i - (0 : Int)) ps (0 : Int))))

noncomputable def solver_entail_wit_10_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (maxe : Int) (k : Int) (i : Int) (total : Int) (prod_2 : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) es (0 : Int)) < k)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Int) (ps)) = m)) (PreH10 : (((@Zlength Int) (es)) = m)) (PreH11 : (1 <= maxe)) (PreH12 : (maxe <= 30)) (PreH13 : (1 <= k)) (PreH14 : (k <= maxe)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= m)) (PreH17 : (MaximumExponent es maxe)) (PreH18 : (LayerOptimalityCertificate n ps es maxe)) (PreH19 : (LayerSumPrefix n ps es maxe k total)) (PreH20 : (LayerProductPrefix n ps es k i prod_2)) ,
  (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  EX ps_2 : (List Int), EX es_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= n) ” &&
  “ (1 <= m) ” &&
  “ (m <= 30) ” &&
  “ (((@Zlength Int) (ps_2)) = m) ” &&
  “ (((@Zlength Int) (es_2)) = m) ” &&
  “ (1 <= maxe) ” &&
  “ (maxe <= 30) ” &&
  “ (1 <= k) ” &&
  “ (k <= maxe) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ (MaximumExponent es_2 maxe) ” &&
  “ (LayerOptimalityCertificate n ps_2 es_2 maxe) ” &&
  “ (LayerSumPrefix n ps_2 es_2 maxe k total) ” &&
  “ (LayerProductPrefix n ps_2 es_2 k (i + 1) prod_2) ”
  &&  (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps_2)
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) m es_2)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
) ∨
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (maxe : Int) (k : Int) (i : Int) (total : Int) (prod_2 : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) es (0 : Int)) < k)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Int) (ps)) = m)) (PreH10 : (((@Zlength Int) (es)) = m)) (PreH11 : (1 <= maxe)) (PreH12 : (maxe <= 30)) (PreH13 : (1 <= k)) (PreH14 : (k <= maxe)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= m)) (PreH17 : (MaximumExponent es maxe)) (PreH18 : (LayerOptimalityCertificate n ps es maxe)) (PreH19 : (LayerSumPrefix n ps es maxe k total)) (PreH20 : (LayerProductPrefix n ps es k i prod_2)) ,
  TT && emp 
|--
  “ (LayerProductPrefix n ps es k (i + 1) prod_2) ”
  &&  emp
)

noncomputable def solver_entail_wit_10_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (maxe : Int) (k : Int) (i : Int) (total : Int) (prod_2 : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) es (0 : Int)) < k)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Int) (ps)) = m)) (PreH10 : (((@Zlength Int) (es)) = m)) (PreH11 : (1 <= maxe)) (PreH12 : (maxe <= 30)) (PreH13 : (1 <= k)) (PreH14 : (k <= maxe)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= m)) (PreH17 : (MaximumExponent es maxe)) (PreH18 : (LayerOptimalityCertificate n ps es maxe)) (PreH19 : (LayerSumPrefix n ps es maxe k total)) (PreH20 : (LayerProductPrefix n ps es k i prod_2)) ,
  (LayerProductPrefix n ps es k (i + 1) prod_2)

noncomputable def solver_entail_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (maxe : Int) (k : Int) (i : Int) (total : Int) (prod_2 : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Int) (ps)) = m)) (PreH9 : (((@Zlength Int) (es)) = m)) (PreH10 : (1 <= maxe)) (PreH11 : (maxe <= 30)) (PreH12 : (1 <= k)) (PreH13 : (k <= maxe)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= m)) (PreH16 : (MaximumExponent es maxe)) (PreH17 : (LayerOptimalityCertificate n ps es maxe)) (PreH18 : (LayerSumPrefix n ps es maxe k total)) (PreH19 : (LayerProductPrefix n ps es k i prod_2)) ,
  (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  EX ps_2 : (List Int), EX es_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= n) ” &&
  “ (1 <= m) ” &&
  “ (m <= 30) ” &&
  “ (((@Zlength Int) (ps_2)) = m) ” &&
  “ (((@Zlength Int) (es_2)) = m) ” &&
  “ (1 <= maxe) ” &&
  “ (maxe <= 30) ” &&
  “ (1 <= (k + 1)) ” &&
  “ ((k + 1) <= (maxe + 1)) ” &&
  “ (MaximumExponent es_2 maxe) ” &&
  “ (LayerOptimalityCertificate n ps_2 es_2 maxe) ” &&
  “ (LayerSumPrefix n ps_2 es_2 maxe (k + 1) (total + prod_2)) ”
  &&  (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps_2)
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) m es_2)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
) ∨
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (maxe : Int) (k : Int) (i : Int) (total : Int) (prod_2 : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Int) (ps)) = m)) (PreH9 : (((@Zlength Int) (es)) = m)) (PreH10 : (1 <= maxe)) (PreH11 : (maxe <= 30)) (PreH12 : (1 <= k)) (PreH13 : (k <= maxe)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= m)) (PreH16 : (MaximumExponent es maxe)) (PreH17 : (LayerOptimalityCertificate n ps es maxe)) (PreH18 : (LayerSumPrefix n ps es maxe k total)) (PreH19 : (LayerProductPrefix n ps es k i prod_2)) ,
  TT && emp 
|--
  “ (LayerSumPrefix n ps es maxe (k + 1) (total + prod_2)) ”
  &&  emp
)

noncomputable def solver_entail_wit_11_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (maxe : Int) (k : Int) (i : Int) (total : Int) (prod_2 : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Int) (ps)) = m)) (PreH9 : (((@Zlength Int) (es)) = m)) (PreH10 : (1 <= maxe)) (PreH11 : (maxe <= 30)) (PreH12 : (1 <= k)) (PreH13 : (k <= maxe)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= m)) (PreH16 : (MaximumExponent es maxe)) (PreH17 : (LayerOptimalityCertificate n ps es maxe)) (PreH18 : (LayerSumPrefix n ps es maxe k total)) (PreH19 : (LayerProductPrefix n ps es k i prod_2)) ,
  (LayerSumPrefix n ps es maxe (k + 1) (total + prod_2))

noncomputable def solver_entail_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (maxe : Int) (k : Int) (total : Int) ,
forall (PreH1 : (k > maxe)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Int) (ps)) = m)) (PreH9 : (((@Zlength Int) (es)) = m)) (PreH10 : (1 <= maxe)) (PreH11 : (maxe <= 30)) (PreH12 : (1 <= k)) (PreH13 : (k <= (maxe + 1))) (PreH14 : (MaximumExponent es maxe)) (PreH15 : (LayerOptimalityCertificate n ps es maxe)) (PreH16 : (LayerSumPrefix n ps es maxe k total)) ,
  (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  EX ps_2 : (List Int), EX es_2 : (List Int),
  “ (1 <= n_2) ” &&
  “ (n_2 <= n) ” &&
  “ (1 <= m) ” &&
  “ (m <= 30) ” &&
  “ (((@Zlength Int) (ps_2)) = m) ” &&
  “ (((@Zlength Int) (es_2)) = m) ” &&
  “ (1 <= maxe) ” &&
  “ (maxe <= 30) ” &&
  “ (MaximumExponent es_2 maxe) ” &&
  “ (LayerOptimalityCertificate n ps_2 es_2 maxe) ” &&
  “ (LayerSumPrefix n ps_2 es_2 maxe (maxe + 1) total) ” &&
  “ (FactorizationAnswer n ps_2 es_2 total) ”
  &&  (int64Array.undef_full ( &( "pr" ) ) 40)
  ** (int64Array.undef_full ( &( "ex" ) ) 40)
) ∨
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (maxe : Int) (k : Int) (total : Int) ,
forall (PreH1 : (k > maxe)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Int) (ps)) = m)) (PreH9 : (((@Zlength Int) (es)) = m)) (PreH10 : (1 <= maxe)) (PreH11 : (maxe <= 30)) (PreH12 : (1 <= k)) (PreH13 : (k <= (maxe + 1))) (PreH14 : (MaximumExponent es maxe)) (PreH15 : (LayerOptimalityCertificate n ps es maxe)) (PreH16 : (LayerSumPrefix n ps es maxe k total)) ,
  (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  EX ps_2 : (List Int), EX es_2 : (List Int),
  “ (1 <= n_2) ” &&
  “ (n_2 <= n) ” &&
  “ (1 <= m) ” &&
  “ (m <= 30) ” &&
  “ (((@Zlength Int) (ps_2)) = m) ” &&
  “ (((@Zlength Int) (es_2)) = m) ” &&
  “ (1 <= maxe) ” &&
  “ (maxe <= 30) ” &&
  “ (MaximumExponent es_2 maxe) ” &&
  “ (LayerOptimalityCertificate n ps_2 es_2 maxe) ” &&
  “ (LayerSumPrefix n ps_2 es_2 maxe (maxe + 1) total) ” &&
  “ (FactorizationAnswer n ps_2 es_2 total) ”
  &&  (int64Array.undef_full ( &( "pr" ) ) 40)
  ** (int64Array.undef_full ( &( "ex" ) ) 40)
)

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (maxe : Int) (total : Int) ,
forall (PreH1 : (1 <= n_2)) (PreH2 : (n_2 <= n)) (PreH3 : (1 <= m)) (PreH4 : (m <= 30)) (PreH5 : (((@Zlength Int) (ps)) = m)) (PreH6 : (((@Zlength Int) (es)) = m)) (PreH7 : (1 <= maxe)) (PreH8 : (maxe <= 30)) (PreH9 : (MaximumExponent es maxe)) (PreH10 : (LayerOptimalityCertificate n ps es maxe)) (PreH11 : (LayerSumPrefix n ps es maxe (maxe + 1) total)) (PreH12 : (FactorizationAnswer n ps es total)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_lib.Spec  n total) ”
  &&  emp
) ∨
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (maxe : Int) (total : Int) ,
forall (PreH1 : (1 <= n_2)) (PreH2 : (n_2 <= n)) (PreH3 : (1 <= m)) (PreH4 : (m <= 30)) (PreH5 : (((@Zlength Int) (ps)) = m)) (PreH6 : (((@Zlength Int) (es)) = m)) (PreH7 : (1 <= maxe)) (PreH8 : (maxe <= 30)) (PreH9 : (MaximumExponent es maxe)) (PreH10 : (LayerOptimalityCertificate n ps es maxe)) (PreH11 : (LayerSumPrefix n ps es maxe (maxe + 1) total)) (PreH12 : (FactorizationAnswer n ps es total)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_lib.Spec  n total) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (maxe : Int) (total : Int) ,
forall (PreH1 : (1 <= n_2)) (PreH2 : (n_2 <= n)) (PreH3 : (1 <= m)) (PreH4 : (m <= 30)) (PreH5 : (((@Zlength Int) (ps)) = m)) (PreH6 : (((@Zlength Int) (es)) = m)) (PreH7 : (1 <= maxe)) (PreH8 : (maxe <= 30)) (PreH9 : (MaximumExponent es maxe)) (PreH10 : (LayerOptimalityCertificate n ps es maxe)) (PreH11 : (LayerSumPrefix n ps es maxe (maxe + 1) total)) (PreH12 : (FactorizationAnswer n ps es total)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_lib.Spec  n total)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : ((Z.rem n_2 d) = (0 : Int))) (PreH2 : ((d * d) <= n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d) <= 1000000000000000000)) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Int) (ps)) = m)) (PreH13 : (((@Zlength Int) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es)) ,
  (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  “ ((Z.rem n_2 d) = (0 : Int)) ” &&
  “ ((d * d) <= n_2) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= n) ” &&
  “ (2 <= d) ” &&
  “ (d <= n) ” &&
  “ ((d * d) <= 1000000000000000000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 29) ” &&
  “ (((@Zlength Int) (ps)) = m) ” &&
  “ (((@Zlength Int) (es)) = m) ” &&
  “ (FactorScan n n_2 d ps es) ”
  &&  (((( &( "pr" ) ) + (m * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_seg ( &( "pr" ) ) (m + 1) 40)
  ** (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : ((Z.rem n_2 d) = (0 : Int))) (PreH2 : ((d * d) <= n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d) <= 1000000000000000000)) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Int) (ps)) = m)) (PreH13 : (((@Zlength Int) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es)) ,
  (int64Array.seg ( &( "pr" ) ) (0 : Int) (m + 1) (ps ++ (d :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "pr" ) ) (m + 1) 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  “ ((Z.rem n_2 d) = (0 : Int)) ” &&
  “ ((d * d) <= n_2) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= n) ” &&
  “ (2 <= d) ” &&
  “ (d <= n) ” &&
  “ ((d * d) <= 1000000000000000000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 29) ” &&
  “ (((@Zlength Int) (ps)) = m) ” &&
  “ (((@Zlength Int) (es)) = m) ” &&
  “ (FactorScan n n_2 d ps es) ”
  &&  (((( &( "ex" ) ) + (m * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_seg ( &( "ex" ) ) (m + 1) 40)
  ** (int64Array.seg ( &( "pr" ) ) (0 : Int) (m + 1) (ps ++ (d :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "pr" ) ) (m + 1) 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (e : Int) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : ((Z.rem n_2 d) = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (2 <= d)) (PreH7 : (d <= n)) (PreH8 : ((0 : Int) <= m)) (PreH9 : (m <= 29)) (PreH10 : (((@Zlength Int) (ps)) = m)) (PreH11 : (((@Zlength Int) (es)) = m)) (PreH12 : (ExtractionScale n_2 d e)) (PreH13 : (FactorExtract n n_2 d ps es e)) ,
  (int64Array.seg ( &( "pr" ) ) (0 : Int) (m + 1) (ps ++ (d :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "pr" ) ) (m + 1) 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) (m + 1) (es ++ (e :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "ex" ) ) (m + 1) 40)
|--
  “ ((Z.rem n_2 d) = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= n) ” &&
  “ (2 <= d) ” &&
  “ (d <= n) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 29) ” &&
  “ (((@Zlength Int) (ps)) = m) ” &&
  “ (((@Zlength Int) (es)) = m) ” &&
  “ (ExtractionScale n_2 d e) ” &&
  “ (FactorExtract n n_2 d ps es e) ”
  &&  (((( &( "ex" ) ) + (m * sizeof(INT64)))) # Int64 |-> ((Znth (m - (0 : Int)) (es ++ (e :: (@List.nil Int))) (0 : Int))))
  ** (int64Array.missing_i ( &( "ex" ) ) m (0 : Int) (m + 1) (es ++ (e :: (@List.nil Int))))
  ** (int64Array.seg ( &( "pr" ) ) (0 : Int) (m + 1) (ps ++ (d :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "pr" ) ) (m + 1) 40)
  ** (int64Array.undef_seg ( &( "ex" ) ) (m + 1) 40)

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (e : Int) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : ((Z.rem n_2 d) = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (2 <= d)) (PreH7 : (d <= n)) (PreH8 : ((0 : Int) <= m)) (PreH9 : (m <= 29)) (PreH10 : (((@Zlength Int) (ps)) = m)) (PreH11 : (((@Zlength Int) (es)) = m)) (PreH12 : (ExtractionScale n_2 d e)) (PreH13 : (FactorExtract n n_2 d ps es e)) ,
  (int64Array.seg ( &( "ex" ) ) (0 : Int) (m + 1) (es ++ (e :: (@List.nil Int))))
  ** (int64Array.seg ( &( "pr" ) ) (0 : Int) (m + 1) (ps ++ (d :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "pr" ) ) (m + 1) 40)
  ** (int64Array.undef_seg ( &( "ex" ) ) (m + 1) 40)
|--
  “ ((Z.rem n_2 d) = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= n) ” &&
  “ (2 <= d) ” &&
  “ (d <= n) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 29) ” &&
  “ (((@Zlength Int) (ps)) = m) ” &&
  “ (((@Zlength Int) (es)) = m) ” &&
  “ (ExtractionScale n_2 d e) ” &&
  “ (FactorExtract n n_2 d ps es e) ”
  &&  (((( &( "ex" ) ) + (m * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i ( &( "ex" ) ) m (0 : Int) (m + 1) (es ++ (e :: (@List.nil Int))))
  ** (int64Array.seg ( &( "pr" ) ) (0 : Int) (m + 1) (ps ++ (d :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "pr" ) ) (m + 1) 40)
  ** (int64Array.undef_seg ( &( "ex" ) ) (m + 1) 40)

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : (n_2 > 1)) (PreH2 : ((d * d) > n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d) <= 1000000000000000000)) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Int) (ps)) = m)) (PreH13 : (((@Zlength Int) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es)) ,
  (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  “ (n_2 > 1) ” &&
  “ ((d * d) > n_2) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= n) ” &&
  “ (2 <= d) ” &&
  “ (d <= n) ” &&
  “ ((d * d) <= 1000000000000000000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 29) ” &&
  “ (((@Zlength Int) (ps)) = m) ” &&
  “ (((@Zlength Int) (es)) = m) ” &&
  “ (FactorScan n n_2 d ps es) ”
  &&  (((( &( "pr" ) ) + (m * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_seg ( &( "pr" ) ) (m + 1) 40)
  ** (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)

noncomputable def solver_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : (n_2 > 1)) (PreH2 : ((d * d) > n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d) <= 1000000000000000000)) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Int) (ps)) = m)) (PreH13 : (((@Zlength Int) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es)) ,
  (int64Array.seg ( &( "pr" ) ) (0 : Int) (m + 1) (ps ++ (n_2 :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "pr" ) ) (m + 1) 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  “ (n_2 > 1) ” &&
  “ ((d * d) > n_2) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= n) ” &&
  “ (2 <= d) ” &&
  “ (d <= n) ” &&
  “ ((d * d) <= 1000000000000000000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 29) ” &&
  “ (((@Zlength Int) (ps)) = m) ” &&
  “ (((@Zlength Int) (es)) = m) ” &&
  “ (FactorScan n n_2 d ps es) ”
  &&  (((( &( "ex" ) ) + (m * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_seg ( &( "ex" ) ) (m + 1) 40)
  ** (int64Array.seg ( &( "pr" ) ) (0 : Int) (m + 1) (ps ++ (n_2 :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "pr" ) ) (m + 1) 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)

noncomputable def solver_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (i : Int) (maxe : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Int) (ps)) = m)) (PreH9 : (((@Zlength Int) (es)) = m)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (PrefixMaximum es i maxe)) (PreH13 : (PrimeFactorization n ps es)) ,
  (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  “ (i < m) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= n) ” &&
  “ (1 <= m) ” &&
  “ (m <= 30) ” &&
  “ (((@Zlength Int) (ps)) = m) ” &&
  “ (((@Zlength Int) (es)) = m) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ (PrefixMaximum es i maxe) ” &&
  “ (PrimeFactorization n ps es) ”
  &&  (((( &( "ex" ) ) + (i * sizeof(INT64)))) # Int64 |-> ((Znth (i - (0 : Int)) es (0 : Int))))
  ** (int64Array.missing_i ( &( "ex" ) ) i (0 : Int) m es)
  ** (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)

noncomputable def solver_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (i : Int) (maxe : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) es (0 : Int)) > maxe)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Int) (ps)) = m)) (PreH10 : (((@Zlength Int) (es)) = m)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : (PrefixMaximum es i maxe)) (PreH14 : (PrimeFactorization n ps es)) ,
  (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  “ ((Znth (i - (0 : Int)) es (0 : Int)) > maxe) ” &&
  “ (i < m) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= n) ” &&
  “ (1 <= m) ” &&
  “ (m <= 30) ” &&
  “ (((@Zlength Int) (ps)) = m) ” &&
  “ (((@Zlength Int) (es)) = m) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ (PrefixMaximum es i maxe) ” &&
  “ (PrimeFactorization n ps es) ”
  &&  (((( &( "ex" ) ) + (i * sizeof(INT64)))) # Int64 |-> ((Znth (i - (0 : Int)) es (0 : Int))))
  ** (int64Array.missing_i ( &( "ex" ) ) i (0 : Int) m es)
  ** (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)

noncomputable def solver_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (maxe : Int) (k : Int) (i : Int) (total : Int) (prod_2 : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Int) (ps)) = m)) (PreH9 : (((@Zlength Int) (es)) = m)) (PreH10 : (1 <= maxe)) (PreH11 : (maxe <= 30)) (PreH12 : (1 <= k)) (PreH13 : (k <= maxe)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= m)) (PreH16 : (MaximumExponent es maxe)) (PreH17 : (LayerOptimalityCertificate n ps es maxe)) (PreH18 : (LayerSumPrefix n ps es maxe k total)) (PreH19 : (LayerProductPrefix n ps es k i prod_2)) ,
  (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  “ (i < m) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= n) ” &&
  “ (1 <= m) ” &&
  “ (m <= 30) ” &&
  “ (((@Zlength Int) (ps)) = m) ” &&
  “ (((@Zlength Int) (es)) = m) ” &&
  “ (1 <= maxe) ” &&
  “ (maxe <= 30) ” &&
  “ (1 <= k) ” &&
  “ (k <= maxe) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ (MaximumExponent es maxe) ” &&
  “ (LayerOptimalityCertificate n ps es maxe) ” &&
  “ (LayerSumPrefix n ps es maxe k total) ” &&
  “ (LayerProductPrefix n ps es k i prod_2) ”
  &&  (((( &( "ex" ) ) + (i * sizeof(INT64)))) # Int64 |-> ((Znth (i - (0 : Int)) es (0 : Int))))
  ** (int64Array.missing_i ( &( "ex" ) ) i (0 : Int) m es)
  ** (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)

noncomputable def solver_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (maxe : Int) (k : Int) (i : Int) (total : Int) (prod_2 : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) es (0 : Int)) >= k)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Int) (ps)) = m)) (PreH10 : (((@Zlength Int) (es)) = m)) (PreH11 : (1 <= maxe)) (PreH12 : (maxe <= 30)) (PreH13 : (1 <= k)) (PreH14 : (k <= maxe)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= m)) (PreH17 : (MaximumExponent es maxe)) (PreH18 : (LayerOptimalityCertificate n ps es maxe)) (PreH19 : (LayerSumPrefix n ps es maxe k total)) (PreH20 : (LayerProductPrefix n ps es k i prod_2)) ,
  (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  “ ((Znth (i - (0 : Int)) es (0 : Int)) >= k) ” &&
  “ (i < m) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= n) ” &&
  “ (1 <= m) ” &&
  “ (m <= 30) ” &&
  “ (((@Zlength Int) (ps)) = m) ” &&
  “ (((@Zlength Int) (es)) = m) ” &&
  “ (1 <= maxe) ” &&
  “ (maxe <= 30) ” &&
  “ (1 <= k) ” &&
  “ (k <= maxe) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ (MaximumExponent es maxe) ” &&
  “ (LayerOptimalityCertificate n ps es maxe) ” &&
  “ (LayerSumPrefix n ps es maxe k total) ” &&
  “ (LayerProductPrefix n ps es k i prod_2) ”
  &&  (((( &( "pr" ) ) + (i * sizeof(INT64)))) # Int64 |-> ((Znth (i - (0 : Int)) ps (0 : Int))))
  ** (int64Array.missing_i ( &( "pr" ) ) i (0 : Int) m ps)
  ** (int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (int64Array.undef_seg ( &( "ex" ) ) m 40)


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
  proof_of_solver_safety_wit_34 : solver_safety_wit_34 (programVariables := programVariables)
  proof_of_solver_safety_wit_35 : solver_safety_wit_35 (programVariables := programVariables)
  proof_of_solver_safety_wit_36 : solver_safety_wit_36 (programVariables := programVariables)
  proof_of_solver_safety_wit_37 : solver_safety_wit_37 (programVariables := programVariables)
  proof_of_solver_safety_wit_38 : solver_safety_wit_38 (programVariables := programVariables)
  proof_of_solver_safety_wit_39 : solver_safety_wit_39 (programVariables := programVariables)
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
  proof_of_solver_safety_wit_10 : solver_safety_wit_10 (programVariables := programVariables)
  proof_of_solver_safety_wit_32 : solver_safety_wit_32 (programVariables := programVariables)
  proof_of_solver_safety_wit_33 : solver_safety_wit_33 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3 : solver_entail_wit_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_1 : solver_entail_wit_4_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_2 : solver_entail_wit_4_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_5_1 : solver_entail_wit_5_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_5_2 : solver_entail_wit_5_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_6 : solver_entail_wit_6 (programVariables := programVariables)
  proof_of_solver_entail_wit_7_1 : solver_entail_wit_7_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_7_2 : solver_entail_wit_7_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_8 : solver_entail_wit_8 (programVariables := programVariables)
  proof_of_solver_entail_wit_9 : solver_entail_wit_9 (programVariables := programVariables)
  proof_of_solver_entail_wit_10_1 : solver_entail_wit_10_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_10_2 : solver_entail_wit_10_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_11 : solver_entail_wit_11 (programVariables := programVariables)
  proof_of_solver_entail_wit_12 : solver_entail_wit_12 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_goal
