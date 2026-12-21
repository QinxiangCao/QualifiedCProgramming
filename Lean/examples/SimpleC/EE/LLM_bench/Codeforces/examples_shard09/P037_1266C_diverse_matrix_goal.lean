import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_lib
import SimpleC.EE.LLM_bench.Codeforces.array2_ext_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P037_1266C_diverse_matrix_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (r : Int) (c : Int) (m : Int) ,
forall (PreH1 : (1 <= r)) (PreH2 : (r <= 500)) (PreH3 : (1 <= c)) (PreH4 : (c <= 500)) ,
  ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "m" ) )) # Ptr |-> (m))
  ** (intArray2.undef_full m r c)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (r : Int) (c : Int) (m : Int) ,
forall (PreH1 : (r = 1)) (PreH2 : (1 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) ,
  ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "m" ) )) # Ptr |-> (m))
  ** (intArray2.undef_full m r c)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (r : Int) (c : Int) (m : Int) ,
forall (PreH1 : (c = 1)) (PreH2 : (r = 1)) (PreH3 : (1 <= r)) (PreH4 : (r <= 500)) (PreH5 : (1 <= c)) (PreH6 : (c <= 500)) ,
  ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "m" ) )) # Ptr |-> (m))
  ** (intArray2.undef_full m r c)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (r : Int) (c : Int) (m : Int) (rows : (List (List (Option Int)))) ,
forall (PreH1 : (ConstructionPrefix r c rows (0 : Int))) (PreH2 : (r ≠ 1)) (PreH3 : (1 <= r)) (PreH4 : (r <= 500)) (PreH5 : (1 <= c)) (PreH6 : (c <= 500)) ,
  (intArray2.mixed_full m r c rows)
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "m" ) )) # Ptr |-> (m))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (r : Int) (c : Int) (m : Int) (rows : (List (List (Option Int)))) ,
forall (PreH1 : (ConstructionPrefix r c rows (0 : Int))) (PreH2 : (c ≠ 1)) (PreH3 : (r = 1)) (PreH4 : (1 <= r)) (PreH5 : (r <= 500)) (PreH6 : (1 <= c)) (PreH7 : (c <= 500)) ,
  (intArray2.mixed_full m r c rows)
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "m" ) )) # Ptr |-> (m))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (r : Int) (c : Int) (m : Int) (rows : (List (List (Option Int)))) ,
forall (PreH1 : (r = 1)) (PreH2 : (ConstructionPrefix r c rows (0 : Int))) (PreH3 : (r ≠ 1)) (PreH4 : (1 <= r)) (PreH5 : (r <= 500)) (PreH6 : (1 <= c)) (PreH7 : (c <= 500)) ,
  (intArray2.mixed_full m r c rows)
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "m" ) )) # Ptr |-> (m))
|--
  “ False ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (r : Int) (c : Int) (m : Int) (rows : (List (List (Option Int)))) ,
forall (PreH1 : (r ≠ 1)) (PreH2 : (ConstructionPrefix r c rows (0 : Int))) (PreH3 : (c ≠ 1)) (PreH4 : (r = 1)) (PreH5 : (1 <= r)) (PreH6 : (r <= 500)) (PreH7 : (1 <= c)) (PreH8 : (c <= 500)) ,
  (intArray2.mixed_full m r c rows)
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "m" ) )) # Ptr |-> (m))
|--
  “ False ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (r : Int) (c : Int) (m : Int) (rows : (List (List (Option Int)))) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (r = 1)) (PreH2 : (2 <= c)) (PreH3 : (c <= 500)) (PreH4 : (ConstructionPrefix r c rows (0 : Int))) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "m" ) )) # Ptr |-> (m))
  ** (intArray.mixed_full m c (Znth (0 : Int) rows __default))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (r : Int) (c : Int) (m : Int) (rows : (List (List (Option Int)))) (j : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (j <= c)) (PreH2 : (r = 1)) (PreH3 : (2 <= c)) (PreH4 : (c <= 500)) (PreH5 : (1 <= j)) (PreH6 : (j <= (c + 1))) (PreH7 : ((0 : Int) <= (j - 1))) (PreH8 : ((j - 1) <= c)) (PreH9 : (ConstructionPrefix r c rows (j - 1))) ,
  (intArray.mixed_full m c ((@replace_Znth (Option Int)) ((j - 1)) (((@Option.some Int) ((j + 1)))) ((Znth (0 : Int) rows __default))))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "m" ) )) # Ptr |-> (m))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (r : Int) (c : Int) (m : Int) (rows : (List (List (Option Int)))) (j : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (j <= c)) (PreH2 : (r = 1)) (PreH3 : (2 <= c)) (PreH4 : (c <= 500)) (PreH5 : (1 <= j)) (PreH6 : (j <= (c + 1))) (PreH7 : ((0 : Int) <= (j - 1))) (PreH8 : ((j - 1) <= c)) (PreH9 : (ConstructionPrefix r c rows (j - 1))) ,
  (intArray.mixed_full m c ((@replace_Znth (Option Int)) ((j - 1)) (((@Option.some Int) ((j + 1)))) ((Znth (0 : Int) rows __default))))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "m" ) )) # Ptr |-> (m))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (r : Int) (c : Int) (m : Int) (rows : (List (List (Option Int)))) (j : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (j <= c)) (PreH2 : (r = 1)) (PreH3 : (2 <= c)) (PreH4 : (c <= 500)) (PreH5 : (1 <= j)) (PreH6 : (j <= (c + 1))) (PreH7 : ((0 : Int) <= (j - 1))) (PreH8 : ((j - 1) <= c)) (PreH9 : (ConstructionPrefix r c rows (j - 1))) ,
  ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "m" ) )) # Ptr |-> (m))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.mixed_full m c (Znth (0 : Int) rows __default))
|--
  “ ((j - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j - 1)) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (r : Int) (c : Int) (m : Int) (rows : (List (List (Option Int)))) (j : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (j <= c)) (PreH2 : (r = 1)) (PreH3 : (2 <= c)) (PreH4 : (c <= 500)) (PreH5 : (1 <= j)) (PreH6 : (j <= (c + 1))) (PreH7 : ((0 : Int) <= (j - 1))) (PreH8 : ((j - 1) <= c)) (PreH9 : (ConstructionPrefix r c rows (j - 1))) ,
  ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "m" ) )) # Ptr |-> (m))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.mixed_full m c (Znth (0 : Int) rows __default))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (r : Int) (c : Int) (m : Int) (rows : (List (List (Option Int)))) (j : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (j <= c)) (PreH2 : (r = 1)) (PreH3 : (2 <= c)) (PreH4 : (c <= 500)) (PreH5 : (1 <= j)) (PreH6 : (j <= (c + 1))) (PreH7 : ((0 : Int) <= (j - 1))) (PreH8 : ((j - 1) <= c)) (PreH9 : (ConstructionPrefix r c rows (j - 1))) ,
  ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "m" ) )) # Ptr |-> (m))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.mixed_full m c (Znth (0 : Int) rows __default))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (r : Int) (c : Int) (m : Int) (rows : (List (List (Option Int)))) (j : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (j <= c)) (PreH2 : (r = 1)) (PreH3 : (2 <= c)) (PreH4 : (c <= 500)) (PreH5 : (1 <= j)) (PreH6 : (j <= (c + 1))) (PreH7 : ((0 : Int) <= (j - 1))) (PreH8 : ((j - 1) <= c)) (PreH9 : (ConstructionPrefix r c rows (j - 1))) ,
  ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "m" ) )) # Ptr |-> (m))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.mixed_full m c (Znth (0 : Int) rows __default))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (r : Int) (c : Int) (m : Int) (rows : (List (List (Option Int)))) (j : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (j > c)) (PreH2 : (r = 1)) (PreH3 : (2 <= c)) (PreH4 : (c <= 500)) (PreH5 : (1 <= j)) (PreH6 : (j <= (c + 1))) (PreH7 : ((0 : Int) <= (j - 1))) (PreH8 : ((j - 1) <= c)) (PreH9 : (ConstructionPrefix r c rows (j - 1))) ,
  ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "m" ) )) # Ptr |-> (m))
  ** (intArray.mixed_full m c (Znth (0 : Int) rows __default))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (r : Int) (c : Int) (m : Int) (rows : (List (List (Option Int)))) ,
forall (PreH1 : (r ≠ 1)) (PreH2 : (ConstructionPrefix r c rows (0 : Int))) (PreH3 : (r ≠ 1)) (PreH4 : (1 <= r)) (PreH5 : (r <= 500)) (PreH6 : (1 <= c)) (PreH7 : (c <= 500)) ,
  ((( &( "i" ) )) # Int |->_)
  ** (intArray2.mixed_full m r c rows)
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "m" ) )) # Ptr |-> (m))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (r : Int) (c : Int) (m : Int) (rows : (List (List (Option Int)))) (i : Int) ,
forall (PreH1 : (i <= r)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= (r + 1))) (PreH8 : ((0 : Int) <= ((i - 1) * c))) (PreH9 : (((i - 1) * c) <= (r * c))) (PreH10 : ((r * c) <= 250000)) (PreH11 : (ConstructionPrefix r c rows ((i - 1) * c))) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "m" ) )) # Ptr |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray2.mixed_full m r c rows)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (r : Int) (c : Int) (m : Int) (rows : (List (List (Option Int)))) (i : Int) (j : Int) ,
forall (PreH1 : (j > c)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= r)) (PreH8 : (1 <= j)) (PreH9 : (j <= (c + 1))) (PreH10 : ((0 : Int) <= (((i - 1) * c) + (j - 1)))) (PreH11 : ((((i - 1) * c) + (j - 1)) <= (r * c))) (PreH12 : ((r * c) <= 250000)) (PreH13 : (1 <= ((c + i) * j))) (PreH14 : ((j <= c) -> (((c + i) * j) <= 500000))) (PreH15 : (ConstructionPrefix r c rows (((i - 1) * c) + (j - 1)))) ,
  ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "m" ) )) # Ptr |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray2.mixed_full m r c rows)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (r : Int) (c : Int) (m : Int) (rows : (List (List (Option Int)))) (i : Int) (j : Int) ,
forall (PreH1 : (j > c)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= r)) (PreH8 : (1 <= j)) (PreH9 : (j <= (c + 1))) (PreH10 : ((0 : Int) <= (((i - 1) * c) + (j - 1)))) (PreH11 : ((((i - 1) * c) + (j - 1)) <= (r * c))) (PreH12 : ((r * c) <= 250000)) (PreH13 : (1 <= ((c + i) * j))) (PreH14 : ((j <= c) -> (((c + i) * j) <= 500000))) (PreH15 : (ConstructionPrefix r c rows (((i - 1) * c) + (j - 1)))) ,
  ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "m" ) )) # Ptr |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray2.mixed_full m r c rows)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (r : Int) (c : Int) (m : Int) (rows : (List (List (Option Int)))) (i : Int) (j : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (j <= c)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= r)) (PreH8 : (1 <= j)) (PreH9 : (j <= (c + 1))) (PreH10 : ((0 : Int) <= (((i - 1) * c) + (j - 1)))) (PreH11 : ((((i - 1) * c) + (j - 1)) <= (r * c))) (PreH12 : ((r * c) <= 250000)) (PreH13 : (1 <= ((c + i) * j))) (PreH14 : ((j <= c) -> (((c + i) * j) <= 500000))) (PreH15 : (ConstructionPrefix r c rows (((i - 1) * c) + (j - 1)))) ,
  (((m + ((((i - 1) * c) + (j - 1)) * sizeof(INT)))) # Int |-> (((c + i) * j)))
  ** (intArray.mixed_missing_i (m + (((i - 1) * c) * sizeof(INT))) (j - 1) (0 : Int) c (Znth (i - 1) rows __default))
  ** (intArray2.mixed_missing_i m (i - 1) (0 : Int) r c rows)
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "m" ) )) # Ptr |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (r : Int) (c : Int) (m : Int) (rows : (List (List (Option Int)))) (i : Int) (j : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (j <= c)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= r)) (PreH8 : (1 <= j)) (PreH9 : (j <= (c + 1))) (PreH10 : ((0 : Int) <= (((i - 1) * c) + (j - 1)))) (PreH11 : ((((i - 1) * c) + (j - 1)) <= (r * c))) (PreH12 : ((r * c) <= 250000)) (PreH13 : (1 <= ((c + i) * j))) (PreH14 : ((j <= c) -> (((c + i) * j) <= 500000))) (PreH15 : (ConstructionPrefix r c rows (((i - 1) * c) + (j - 1)))) ,
  (((m + ((((i - 1) * c) + (j - 1)) * sizeof(INT)))) # Int |-> (((c + i) * j)))
  ** (intArray.mixed_missing_i (m + (((i - 1) * c) * sizeof(INT))) (j - 1) (0 : Int) c (Znth (i - 1) rows __default))
  ** (intArray2.mixed_missing_i m (i - 1) (0 : Int) r c rows)
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "m" ) )) # Ptr |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (r : Int) (c : Int) (m : Int) (rows : (List (List (Option Int)))) (i : Int) (j : Int) ,
forall (PreH1 : (j <= c)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= r)) (PreH8 : (1 <= j)) (PreH9 : (j <= (c + 1))) (PreH10 : ((0 : Int) <= (((i - 1) * c) + (j - 1)))) (PreH11 : ((((i - 1) * c) + (j - 1)) <= (r * c))) (PreH12 : ((r * c) <= 250000)) (PreH13 : (1 <= ((c + i) * j))) (PreH14 : ((j <= c) -> (((c + i) * j) <= 500000))) (PreH15 : (ConstructionPrefix r c rows (((i - 1) * c) + (j - 1)))) ,
  ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "m" ) )) # Ptr |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray2.mixed_full m r c rows)
|--
  “ ((((i - 1) * c) + (j - 1)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((i - 1) * c) + (j - 1))) ”

noncomputable def solver_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (r : Int) (c : Int) (m : Int) (rows : (List (List (Option Int)))) (i : Int) (j : Int) ,
forall (PreH1 : (j <= c)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= r)) (PreH8 : (1 <= j)) (PreH9 : (j <= (c + 1))) (PreH10 : ((0 : Int) <= (((i - 1) * c) + (j - 1)))) (PreH11 : ((((i - 1) * c) + (j - 1)) <= (r * c))) (PreH12 : ((r * c) <= 250000)) (PreH13 : (1 <= ((c + i) * j))) (PreH14 : ((j <= c) -> (((c + i) * j) <= 500000))) (PreH15 : (ConstructionPrefix r c rows (((i - 1) * c) + (j - 1)))) ,
  ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "m" ) )) # Ptr |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray2.mixed_full m r c rows)
|--
  “ ((j - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j - 1)) ”

noncomputable def solver_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (r : Int) (c : Int) (m : Int) (rows : (List (List (Option Int)))) (i : Int) (j : Int) ,
forall (PreH1 : (j <= c)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= r)) (PreH8 : (1 <= j)) (PreH9 : (j <= (c + 1))) (PreH10 : ((0 : Int) <= (((i - 1) * c) + (j - 1)))) (PreH11 : ((((i - 1) * c) + (j - 1)) <= (r * c))) (PreH12 : ((r * c) <= 250000)) (PreH13 : (1 <= ((c + i) * j))) (PreH14 : ((j <= c) -> (((c + i) * j) <= 500000))) (PreH15 : (ConstructionPrefix r c rows (((i - 1) * c) + (j - 1)))) ,
  ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "m" ) )) # Ptr |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray2.mixed_full m r c rows)
|--
  “ (((i - 1) * c) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((i - 1) * c)) ”

noncomputable def solver_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (r : Int) (c : Int) (m : Int) (rows : (List (List (Option Int)))) (i : Int) (j : Int) ,
forall (PreH1 : (j <= c)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= r)) (PreH8 : (1 <= j)) (PreH9 : (j <= (c + 1))) (PreH10 : ((0 : Int) <= (((i - 1) * c) + (j - 1)))) (PreH11 : ((((i - 1) * c) + (j - 1)) <= (r * c))) (PreH12 : ((r * c) <= 250000)) (PreH13 : (1 <= ((c + i) * j))) (PreH14 : ((j <= c) -> (((c + i) * j) <= 500000))) (PreH15 : (ConstructionPrefix r c rows (((i - 1) * c) + (j - 1)))) ,
  ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "m" ) )) # Ptr |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray2.mixed_full m r c rows)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (r : Int) (c : Int) (m : Int) (rows : (List (List (Option Int)))) (i : Int) (j : Int) ,
forall (PreH1 : (j <= c)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= r)) (PreH8 : (1 <= j)) (PreH9 : (j <= (c + 1))) (PreH10 : ((0 : Int) <= (((i - 1) * c) + (j - 1)))) (PreH11 : ((((i - 1) * c) + (j - 1)) <= (r * c))) (PreH12 : ((r * c) <= 250000)) (PreH13 : (1 <= ((c + i) * j))) (PreH14 : ((j <= c) -> (((c + i) * j) <= 500000))) (PreH15 : (ConstructionPrefix r c rows (((i - 1) * c) + (j - 1)))) ,
  ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "m" ) )) # Ptr |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray2.mixed_full m r c rows)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (r : Int) (c : Int) (m : Int) (rows : (List (List (Option Int)))) (i : Int) (j : Int) ,
forall (PreH1 : (j <= c)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= r)) (PreH8 : (1 <= j)) (PreH9 : (j <= (c + 1))) (PreH10 : ((0 : Int) <= (((i - 1) * c) + (j - 1)))) (PreH11 : ((((i - 1) * c) + (j - 1)) <= (r * c))) (PreH12 : ((r * c) <= 250000)) (PreH13 : (1 <= ((c + i) * j))) (PreH14 : ((j <= c) -> (((c + i) * j) <= 500000))) (PreH15 : (ConstructionPrefix r c rows (((i - 1) * c) + (j - 1)))) ,
  ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "m" ) )) # Ptr |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray2.mixed_full m r c rows)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (r : Int) (c : Int) (m : Int) (rows : (List (List (Option Int)))) (i : Int) (j : Int) ,
forall (PreH1 : (j <= c)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= r)) (PreH8 : (1 <= j)) (PreH9 : (j <= (c + 1))) (PreH10 : ((0 : Int) <= (((i - 1) * c) + (j - 1)))) (PreH11 : ((((i - 1) * c) + (j - 1)) <= (r * c))) (PreH12 : ((r * c) <= 250000)) (PreH13 : (1 <= ((c + i) * j))) (PreH14 : ((j <= c) -> (((c + i) * j) <= 500000))) (PreH15 : (ConstructionPrefix r c rows (((i - 1) * c) + (j - 1)))) ,
  ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "m" ) )) # Ptr |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray2.mixed_full m r c rows)
|--
  “ (((c + i) * j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((c + i) * j)) ”

noncomputable def solver_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (r : Int) (c : Int) (m : Int) (rows : (List (List (Option Int)))) (i : Int) (j : Int) ,
forall (PreH1 : (j <= c)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= r)) (PreH8 : (1 <= j)) (PreH9 : (j <= (c + 1))) (PreH10 : ((0 : Int) <= (((i - 1) * c) + (j - 1)))) (PreH11 : ((((i - 1) * c) + (j - 1)) <= (r * c))) (PreH12 : ((r * c) <= 250000)) (PreH13 : (1 <= ((c + i) * j))) (PreH14 : ((j <= c) -> (((c + i) * j) <= 500000))) (PreH15 : (ConstructionPrefix r c rows (((i - 1) * c) + (j - 1)))) ,
  ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "m" ) )) # Ptr |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray2.mixed_full m r c rows)
|--
  “ ((c + i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (c + i)) ”

noncomputable def solver_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (r : Int) (c : Int) (m : Int) (rows : (List (List (Option Int)))) (i : Int) ,
forall (PreH1 : (i > r)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= (r + 1))) (PreH8 : ((0 : Int) <= ((i - 1) * c))) (PreH9 : (((i - 1) * c) <= (r * c))) (PreH10 : ((r * c) <= 250000)) (PreH11 : (ConstructionPrefix r c rows ((i - 1) * c))) ,
  ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "m" ) )) # Ptr |-> (m))
  ** (intArray2.mixed_full m r c rows)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (r : Int) (c : Int) (m : Int) (rows : (List (List (Option Int)))) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (r = 1)) (PreH2 : (ConstructionPrefix r c rows (0 : Int))) (PreH3 : (c ≠ 1)) (PreH4 : (r = 1)) (PreH5 : (1 <= r)) (PreH6 : (r <= 500)) (PreH7 : (1 <= c)) (PreH8 : (c <= 500)) ,
  (intArray2.mixed_full m r c rows)
|--
  EX rows_2 : (List (List (Option Int))),
  “ (r = 1) ” &&
  “ (2 <= c) ” &&
  “ (c <= 500) ” &&
  “ (ConstructionPrefix r c rows_2 (0 : Int)) ”
  &&  (intArray.mixed_full m c (Znth (0 : Int) rows_2 __default))
) ∨
(
forall (r : Int) (c : Int) (m : Int) (rows : (List (List (Option Int)))) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (r = 1)) (PreH2 : (ConstructionPrefix r c rows (0 : Int))) (PreH3 : (c ≠ 1)) (PreH4 : (r = 1)) (PreH5 : (1 <= r)) (PreH6 : (r <= 500)) (PreH7 : (1 <= c)) (PreH8 : (c <= 500)) ,
  (intArray2.mixed_full m r c rows)
|--
  EX rows_2 : (List (List (Option Int))),
  “ (r = 1) ” &&
  “ (2 <= c) ” &&
  “ (c <= 500) ” &&
  “ (ConstructionPrefix r c rows_2 (0 : Int)) ”
  &&  (intArray.mixed_full m c (Znth (0 : Int) rows_2 __default))
)

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (r : Int) (c : Int) (m : Int) (rows : (List (List (Option Int)))) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (r = 1)) (PreH2 : (2 <= c)) (PreH3 : (c <= 500)) (PreH4 : (ConstructionPrefix r c rows (0 : Int))) ,
  (intArray.mixed_full m c (Znth (0 : Int) rows __default))
|--
  EX rows_2 : (List (List (Option Int))),
  “ (r = 1) ” &&
  “ (2 <= c) ” &&
  “ (c <= 500) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (c + 1)) ” &&
  “ ((0 : Int) <= (1 - 1)) ” &&
  “ ((1 - 1) <= c) ” &&
  “ (ConstructionPrefix r c rows_2 (1 - 1)) ”
  &&  (intArray.mixed_full m c (Znth (0 : Int) rows_2 __default))

noncomputable def solver_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (r : Int) (c : Int) (m : Int) (rows : (List (List (Option Int)))) (j : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (j <= c)) (PreH2 : (r = 1)) (PreH3 : (2 <= c)) (PreH4 : (c <= 500)) (PreH5 : (1 <= j)) (PreH6 : (j <= (c + 1))) (PreH7 : ((0 : Int) <= (j - 1))) (PreH8 : ((j - 1) <= c)) (PreH9 : (ConstructionPrefix r c rows (j - 1))) ,
  (intArray.mixed_full m c ((@replace_Znth (Option Int)) ((j - 1)) (((@Option.some Int) ((j + 1)))) ((Znth (0 : Int) rows __default))))
|--
  EX rows_2 : (List (List (Option Int))),
  “ (r = 1) ” &&
  “ (2 <= c) ” &&
  “ (c <= 500) ” &&
  “ (1 <= (j + 1)) ” &&
  “ ((j + 1) <= (c + 1)) ” &&
  “ ((0 : Int) <= ((j + 1) - 1)) ” &&
  “ (((j + 1) - 1) <= c) ” &&
  “ (ConstructionPrefix r c rows_2 ((j + 1) - 1)) ”
  &&  (intArray.mixed_full m c (Znth (0 : Int) rows_2 __default))
) ∨
(
forall (r : Int) (c : Int) (rows : (List (List (Option Int)))) (j : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (j <= c)) (PreH2 : (r = 1)) (PreH3 : (2 <= c)) (PreH4 : (c <= 500)) (PreH5 : (1 <= j)) (PreH6 : (j <= (c + 1))) (PreH7 : ((0 : Int) <= (j - 1))) (PreH8 : ((j - 1) <= c)) (PreH9 : (ConstructionPrefix r c rows (j - 1))) ,
  TT && emp 
|--
  EX rows_2 : (List (List (Option Int))),
  “ (((@replace_Znth (Option Int)) ((j - 1)) (((@Option.some Int) ((j + 1)))) ((Znth (0 : Int) rows __default))) = (Znth (0 : Int) rows_2 __default)) ” &&
  “ (1 <= (j + 1)) ” &&
  “ ((j + 1) <= (c + 1)) ” &&
  “ ((0 : Int) <= ((j + 1) - 1)) ” &&
  “ (((j + 1) - 1) <= c) ” &&
  “ (ConstructionPrefix 1 c rows_2 ((j + 1) - 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (r : Int) (c : Int) (m : Int) (rows : (List (List (Option Int)))) ,
forall (PreH1 : (r ≠ 1)) (PreH2 : (ConstructionPrefix r c rows (0 : Int))) (PreH3 : (r ≠ 1)) (PreH4 : (1 <= r)) (PreH5 : (r <= 500)) (PreH6 : (1 <= c)) (PreH7 : (c <= 500)) ,
  (intArray2.mixed_full m r c rows)
|--
  EX rows_2 : (List (List (Option Int))),
  “ (2 <= r) ” &&
  “ (r <= 500) ” &&
  “ (1 <= c) ” &&
  “ (c <= 500) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (r + 1)) ” &&
  “ ((0 : Int) <= ((1 - 1) * c)) ” &&
  “ (((1 - 1) * c) <= (r * c)) ” &&
  “ ((r * c) <= 250000) ” &&
  “ (ConstructionPrefix r c rows_2 ((1 - 1) * c)) ”
  &&  (intArray2.mixed_full m r c rows_2)
) ∨
(
forall (r : Int) (c : Int) (rows : (List (List (Option Int)))) ,
forall (PreH1 : (r ≠ 1)) (PreH2 : (ConstructionPrefix r c rows (0 : Int))) (PreH3 : (r ≠ 1)) (PreH4 : (1 <= r)) (PreH5 : (r <= 500)) (PreH6 : (1 <= c)) (PreH7 : (c <= 500)) ,
  TT && emp 
|--
  “ (ConstructionPrefix r c rows ((1 - 1) * c)) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (r : Int) (c : Int) (rows : (List (List (Option Int)))) ,
forall (PreH1 : (r ≠ 1)) (PreH2 : (ConstructionPrefix r c rows (0 : Int))) (PreH3 : (r ≠ 1)) (PreH4 : (1 <= r)) (PreH5 : (r <= 500)) (PreH6 : (1 <= c)) (PreH7 : (c <= 500)) ,
  (ConstructionPrefix r c rows ((1 - 1) * c))

noncomputable def solver_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (r : Int) (c : Int) (m : Int) (rows : (List (List (Option Int)))) (i : Int) ,
forall (PreH1 : (i <= r)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= (r + 1))) (PreH8 : ((0 : Int) <= ((i - 1) * c))) (PreH9 : (((i - 1) * c) <= (r * c))) (PreH10 : ((r * c) <= 250000)) (PreH11 : (ConstructionPrefix r c rows ((i - 1) * c))) ,
  (intArray2.mixed_full m r c rows)
|--
  EX rows_2 : (List (List (Option Int))),
  “ (2 <= r) ” &&
  “ (r <= 500) ” &&
  “ (1 <= c) ” &&
  “ (c <= 500) ” &&
  “ (1 <= i) ” &&
  “ (i <= r) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (c + 1)) ” &&
  “ ((0 : Int) <= (((i - 1) * c) + (1 - 1))) ” &&
  “ ((((i - 1) * c) + (1 - 1)) <= (r * c)) ” &&
  “ ((r * c) <= 250000) ” &&
  “ (1 <= ((c + i) * 1)) ” &&
  “ ((1 <= c) -> (((c + i) * 1) <= 500000)) ” &&
  “ (ConstructionPrefix r c rows_2 (((i - 1) * c) + (1 - 1))) ”
  &&  (intArray2.mixed_full m r c rows_2)
) ∨
(
forall (r : Int) (c : Int) (rows : (List (List (Option Int)))) (i : Int) ,
forall (PreH1 : (i <= r)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= (r + 1))) (PreH8 : ((0 : Int) <= ((i - 1) * c))) (PreH9 : (((i - 1) * c) <= (r * c))) (PreH10 : ((r * c) <= 250000)) (PreH11 : (ConstructionPrefix r c rows ((i - 1) * c))) ,
  TT && emp 
|--
  “ (ConstructionPrefix r c rows (((i - 1) * c) + (1 - 1))) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (r : Int) (c : Int) (rows : (List (List (Option Int)))) (i : Int) ,
forall (PreH1 : (i <= r)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= (r + 1))) (PreH8 : ((0 : Int) <= ((i - 1) * c))) (PreH9 : (((i - 1) * c) <= (r * c))) (PreH10 : ((r * c) <= 250000)) (PreH11 : (ConstructionPrefix r c rows ((i - 1) * c))) ,
  (ConstructionPrefix r c rows (((i - 1) * c) + (1 - 1)))

noncomputable def solver_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (r : Int) (c : Int) (m : Int) (rows : (List (List (Option Int)))) (i : Int) (j : Int) ,
forall (PreH1 : (j > c)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= r)) (PreH8 : (1 <= j)) (PreH9 : (j <= (c + 1))) (PreH10 : ((0 : Int) <= (((i - 1) * c) + (j - 1)))) (PreH11 : ((((i - 1) * c) + (j - 1)) <= (r * c))) (PreH12 : ((r * c) <= 250000)) (PreH13 : (1 <= ((c + i) * j))) (PreH14 : ((j <= c) -> (((c + i) * j) <= 500000))) (PreH15 : (ConstructionPrefix r c rows (((i - 1) * c) + (j - 1)))) ,
  (intArray2.mixed_full m r c rows)
|--
  EX rows_2 : (List (List (Option Int))),
  “ (2 <= r) ” &&
  “ (r <= 500) ” &&
  “ (1 <= c) ” &&
  “ (c <= 500) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= (r + 1)) ” &&
  “ ((0 : Int) <= (((i + 1) - 1) * c)) ” &&
  “ ((((i + 1) - 1) * c) <= (r * c)) ” &&
  “ ((r * c) <= 250000) ” &&
  “ (ConstructionPrefix r c rows_2 (((i + 1) - 1) * c)) ”
  &&  (intArray2.mixed_full m r c rows_2)
) ∨
(
forall (r : Int) (c : Int) (rows : (List (List (Option Int)))) (i : Int) (j : Int) ,
forall (PreH1 : (j > c)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= r)) (PreH8 : (1 <= j)) (PreH9 : (j <= (c + 1))) (PreH10 : ((0 : Int) <= (((i - 1) * c) + (j - 1)))) (PreH11 : ((((i - 1) * c) + (j - 1)) <= (r * c))) (PreH12 : ((r * c) <= 250000)) (PreH13 : (1 <= ((c + i) * j))) (PreH14 : ((j <= c) -> (((c + i) * j) <= 500000))) (PreH15 : (ConstructionPrefix r c rows (((i - 1) * c) + (j - 1)))) ,
  TT && emp 
|--
  “ (ConstructionPrefix r c rows (((i + 1) - 1) * c)) ” &&
  “ ((((i + 1) - 1) * c) <= (r * c)) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (r : Int) (c : Int) (rows : (List (List (Option Int)))) (i : Int) (j : Int) ,
forall (PreH1 : (j > c)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= r)) (PreH8 : (1 <= j)) (PreH9 : (j <= (c + 1))) (PreH10 : ((0 : Int) <= (((i - 1) * c) + (j - 1)))) (PreH11 : ((((i - 1) * c) + (j - 1)) <= (r * c))) (PreH12 : ((r * c) <= 250000)) (PreH13 : (1 <= ((c + i) * j))) (PreH14 : ((j <= c) -> (((c + i) * j) <= 500000))) (PreH15 : (ConstructionPrefix r c rows (((i - 1) * c) + (j - 1)))) ,
  (ConstructionPrefix r c rows (((i + 1) - 1) * c))

noncomputable def solver_entail_wit_6_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (r : Int) (c : Int) (rows : (List (List (Option Int)))) (i : Int) (j : Int) ,
forall (PreH1 : (j > c)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= r)) (PreH8 : (1 <= j)) (PreH9 : (j <= (c + 1))) (PreH10 : ((0 : Int) <= (((i - 1) * c) + (j - 1)))) (PreH11 : ((((i - 1) * c) + (j - 1)) <= (r * c))) (PreH12 : ((r * c) <= 250000)) (PreH13 : (1 <= ((c + i) * j))) (PreH14 : ((j <= c) -> (((c + i) * j) <= 500000))) (PreH15 : (ConstructionPrefix r c rows (((i - 1) * c) + (j - 1)))) ,
  ((((i + 1) - 1) * c) <= (r * c))

noncomputable def solver_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (r : Int) (c : Int) (m : Int) (rows : (List (List (Option Int)))) (i : Int) (j : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (j <= c)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= r)) (PreH8 : (1 <= j)) (PreH9 : (j <= (c + 1))) (PreH10 : ((0 : Int) <= (((i - 1) * c) + (j - 1)))) (PreH11 : ((((i - 1) * c) + (j - 1)) <= (r * c))) (PreH12 : ((r * c) <= 250000)) (PreH13 : (1 <= ((c + i) * j))) (PreH14 : ((j <= c) -> (((c + i) * j) <= 500000))) (PreH15 : (ConstructionPrefix r c rows (((i - 1) * c) + (j - 1)))) ,
  (((m + ((((i - 1) * c) + (j - 1)) * sizeof(INT)))) # Int |-> (((c + i) * j)))
  ** (intArray.mixed_missing_i (m + (((i - 1) * c) * sizeof(INT))) (j - 1) (0 : Int) c (Znth (i - 1) rows __default))
  ** (intArray2.mixed_missing_i m (i - 1) (0 : Int) r c rows)
|--
  EX rows_2 : (List (List (Option Int))),
  “ (2 <= r) ” &&
  “ (r <= 500) ” &&
  “ (1 <= c) ” &&
  “ (c <= 500) ” &&
  “ (1 <= i) ” &&
  “ (i <= r) ” &&
  “ (1 <= (j + 1)) ” &&
  “ ((j + 1) <= (c + 1)) ” &&
  “ ((0 : Int) <= (((i - 1) * c) + ((j + 1) - 1))) ” &&
  “ ((((i - 1) * c) + ((j + 1) - 1)) <= (r * c)) ” &&
  “ ((r * c) <= 250000) ” &&
  “ (1 <= ((c + i) * (j + 1))) ” &&
  “ (((j + 1) <= c) -> (((c + i) * (j + 1)) <= 500000)) ” &&
  “ (ConstructionPrefix r c rows_2 (((i - 1) * c) + ((j + 1) - 1))) ”
  &&  (intArray2.mixed_full m r c rows_2)
) ∨
(
forall (r : Int) (c : Int) (m : Int) (rows : (List (List (Option Int)))) (i : Int) (j : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (((c + i) * j) <= INT_MAX)) (PreH2 : (((c + i) * j) >= INT_MIN)) (PreH3 : (j <= c)) (PreH4 : (2 <= r)) (PreH5 : (r <= 500)) (PreH6 : (1 <= c)) (PreH7 : (c <= 500)) (PreH8 : (1 <= i)) (PreH9 : (i <= r)) (PreH10 : (1 <= j)) (PreH11 : (j <= (c + 1))) (PreH12 : ((0 : Int) <= (((i - 1) * c) + (j - 1)))) (PreH13 : ((((i - 1) * c) + (j - 1)) <= (r * c))) (PreH14 : ((r * c) <= 250000)) (PreH15 : (1 <= ((c + i) * j))) (PreH16 : ((j <= c) -> (((c + i) * j) <= 500000))) (PreH17 : (ConstructionPrefix r c rows (((i - 1) * c) + (j - 1)))) ,
  (((m + ((((i - 1) * c) + (j - 1)) * sizeof(INT)))) # Int |-> (((c + i) * j)))
  ** (intArray.mixed_missing_i (m + (((i - 1) * c) * sizeof(INT))) (j - 1) (0 : Int) c (Znth (i - 1) rows __default))
  ** (intArray2.mixed_missing_i m (i - 1) (0 : Int) r c rows)
|--
  EX rows_2 : (List (List (Option Int))),
  “ (2 <= r) ” &&
  “ (r <= 500) ” &&
  “ (1 <= c) ” &&
  “ (c <= 500) ” &&
  “ (1 <= i) ” &&
  “ (i <= r) ” &&
  “ (1 <= (j + 1)) ” &&
  “ ((j + 1) <= (c + 1)) ” &&
  “ ((0 : Int) <= (((i - 1) * c) + ((j + 1) - 1))) ” &&
  “ ((((i - 1) * c) + ((j + 1) - 1)) <= (r * c)) ” &&
  “ ((r * c) <= 250000) ” &&
  “ (1 <= ((c + i) * (j + 1))) ” &&
  “ (((j + 1) <= c) -> (((c + i) * (j + 1)) <= 500000)) ” &&
  “ (ConstructionPrefix r c rows_2 (((i - 1) * c) + ((j + 1) - 1))) ”
  &&  (intArray2.mixed_full m r c rows_2)
)

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (r : Int) (c : Int) (m : Int) (rows : (List (List (Option Int)))) (i : Int) ,
forall (PreH1 : (i > r)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= (r + 1))) (PreH8 : ((0 : Int) <= ((i - 1) * c))) (PreH9 : (((i - 1) * c) <= (r * c))) (PreH10 : ((r * c) <= 250000)) (PreH11 : (ConstructionPrefix r c rows ((i - 1) * c))) ,
  (intArray2.mixed_full m r c rows)
|--
  EX out_spec : (Option (List (List Int))), EX matrix : (List (List Int)),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_lib.Spec  r c out_spec) ” &&
  “ (out_spec = ((@Option.some (List (List Int))) (matrix))) ” &&
  “ (1 = 1) ”
  &&  (intArray2.full m r c matrix)
) ∨
(
forall (r : Int) (c : Int) (rows : (List (List (Option Int)))) (i : Int) ,
forall (PreH1 : (i > r)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= (r + 1))) (PreH8 : ((0 : Int) <= ((i - 1) * c))) (PreH9 : (((i - 1) * c) <= (r * c))) (PreH10 : ((r * c) <= 250000)) (PreH11 : (ConstructionPrefix r c rows ((i - 1) * c))) ,
  TT && emp 
|--
  EX matrix : (List (List Int)),
  “ (rows = ( SimpleC.EE.LLM_bench.Codeforces.Array2.some_rows  (matrix))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_lib.Spec  r c ((@Option.some (List (List Int))) (matrix))) ”
  &&  emp
)

noncomputable def solver_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (r : Int) (c : Int) (m : Int) (rows : (List (List (Option Int)))) (j : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (j > c)) (PreH2 : (r = 1)) (PreH3 : (2 <= c)) (PreH4 : (c <= 500)) (PreH5 : (1 <= j)) (PreH6 : (j <= (c + 1))) (PreH7 : ((0 : Int) <= (j - 1))) (PreH8 : ((j - 1) <= c)) (PreH9 : (ConstructionPrefix r c rows (j - 1))) ,
  (intArray.mixed_full m c (Znth (0 : Int) rows __default))
|--
  EX out_spec : (Option (List (List Int))), EX matrix : (List (List Int)),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_lib.Spec  r c out_spec) ” &&
  “ (out_spec = ((@Option.some (List (List Int))) (matrix))) ” &&
  “ (1 = 1) ”
  &&  (intArray2.full m r c matrix)
) ∨
(
forall (r : Int) (c : Int) (m : Int) (rows : (List (List (Option Int)))) (j : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (j > c)) (PreH2 : (r = 1)) (PreH3 : (2 <= c)) (PreH4 : (c <= 500)) (PreH5 : (1 <= j)) (PreH6 : (j <= (c + 1))) (PreH7 : ((0 : Int) <= (j - 1))) (PreH8 : ((j - 1) <= c)) (PreH9 : (ConstructionPrefix r c rows (j - 1))) ,
  (intArray.mixed_full m c (Znth (0 : Int) rows __default))
|--
  EX matrix : (List (List Int)),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_lib.Spec  r c ((@Option.some (List (List Int))) (matrix))) ”
  &&  (intArray2.full m r c matrix)
)

noncomputable def solver_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (r : Int) (c : Int) (m : Int) ,
forall (PreH1 : (c = 1)) (PreH2 : (r = 1)) (PreH3 : (1 <= r)) (PreH4 : (r <= 500)) (PreH5 : (1 <= c)) (PreH6 : (c <= 500)) ,
  (intArray2.undef_full m r c)
|--
  EX out_spec : (Option (List (List Int))),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_lib.Spec  r c out_spec) ” &&
  “ (out_spec = (@Option.none (List (List Int)))) ” &&
  “ ((0 : Int) = (0 : Int)) ”
  &&  (intArray2.undef_full m r c)
) ∨
(
forall (r : Int) (c : Int) ,
forall (PreH1 : (c = 1)) (PreH2 : (r = 1)) (PreH3 : (1 <= r)) (PreH4 : (r <= 500)) (PreH5 : (1 <= c)) (PreH6 : (c <= 500)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_lib.Spec  1 1 (@Option.none (List (List Int)))) ”
  &&  emp
)

noncomputable def solver_return_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (r : Int) (c : Int) ,
forall (PreH1 : (c = 1)) (PreH2 : (r = 1)) (PreH3 : (1 <= r)) (PreH4 : (r <= 500)) (PreH5 : (1 <= c)) (PreH6 : (c <= 500)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_lib.Spec  1 1 (@Option.none (List (List Int))))

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (r : Int) (c : Int) (m : Int) ,
forall (PreH1 : (c ≠ 1)) (PreH2 : (r = 1)) (PreH3 : (1 <= r)) (PreH4 : (r <= 500)) (PreH5 : (1 <= c)) (PreH6 : (c <= 500)) ,
  (intArray2.undef_full m r c)
|--
  “ (c ≠ 1) ” &&
  “ (r = 1) ” &&
  “ (1 <= r) ” &&
  “ (r <= 500) ” &&
  “ (1 <= c) ” &&
  “ (c <= 500) ”
  &&  (intArray2.undef_full m r c)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (r : Int) (c : Int) (m : Int) ,
forall (PreH1 : (r ≠ 1)) (PreH2 : (1 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) ,
  (intArray2.undef_full m r c)
|--
  “ (r ≠ 1) ” &&
  “ (1 <= r) ” &&
  “ (r <= 500) ” &&
  “ (1 <= c) ” &&
  “ (c <= 500) ”
  &&  (intArray2.undef_full m r c)

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (r : Int) (c : Int) (m : Int) (rows : (List (List (Option Int)))) (j : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (j <= c)) (PreH2 : (r = 1)) (PreH3 : (2 <= c)) (PreH4 : (c <= 500)) (PreH5 : (1 <= j)) (PreH6 : (j <= (c + 1))) (PreH7 : ((0 : Int) <= (j - 1))) (PreH8 : ((j - 1) <= c)) (PreH9 : (ConstructionPrefix r c rows (j - 1))) ,
  (intArray.mixed_full m c (Znth (0 : Int) rows __default))
|--
  “ (j <= c) ” &&
  “ (r = 1) ” &&
  “ (2 <= c) ” &&
  “ (c <= 500) ” &&
  “ (1 <= j) ” &&
  “ (j <= (c + 1)) ” &&
  “ ((0 : Int) <= (j - 1)) ” &&
  “ ((j - 1) <= c) ” &&
  “ (ConstructionPrefix r c rows (j - 1)) ”
  &&  (((m + ((j - 1) * sizeof(INT)))) # Int |->_)
  ** (intArray.mixed_missing_i m (j - 1) (0 : Int) c (Znth (0 : Int) rows __default))

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (r : Int) (c : Int) (m : Int) (rows : (List (List (Option Int)))) (i : Int) (j : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (j <= c)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= r)) (PreH8 : (1 <= j)) (PreH9 : (j <= (c + 1))) (PreH10 : ((0 : Int) <= (((i - 1) * c) + (j - 1)))) (PreH11 : ((((i - 1) * c) + (j - 1)) <= (r * c))) (PreH12 : ((r * c) <= 250000)) (PreH13 : (1 <= ((c + i) * j))) (PreH14 : ((j <= c) -> (((c + i) * j) <= 500000))) (PreH15 : (ConstructionPrefix r c rows (((i - 1) * c) + (j - 1)))) ,
  (intArray2.mixed_full m r c rows)
|--
  “ (j <= c) ” &&
  “ (2 <= r) ” &&
  “ (r <= 500) ” &&
  “ (1 <= c) ” &&
  “ (c <= 500) ” &&
  “ (1 <= i) ” &&
  “ (i <= r) ” &&
  “ (1 <= j) ” &&
  “ (j <= (c + 1)) ” &&
  “ ((0 : Int) <= (((i - 1) * c) + (j - 1))) ” &&
  “ ((((i - 1) * c) + (j - 1)) <= (r * c)) ” &&
  “ ((r * c) <= 250000) ” &&
  “ (1 <= ((c + i) * j)) ” &&
  “ ((j <= c) -> (((c + i) * j) <= 500000)) ” &&
  “ (ConstructionPrefix r c rows (((i - 1) * c) + (j - 1))) ”
  &&  (((m + ((((i - 1) * c) + (j - 1)) * sizeof(INT)))) # Int |->_)
  ** (intArray.mixed_missing_i (m + (((i - 1) * c) * sizeof(INT))) (j - 1) (0 : Int) c (Znth (i - 1) rows __default))
  ** (intArray2.mixed_missing_i m (i - 1) (0 : Int) r c rows)

noncomputable def solver_which_implies_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (r : Int) (c : Int) (m : Int) ,
  (intArray2.undef_full m r c)
|--
  EX rows : (List (List (Option Int))),
  “ (ConstructionPrefix r c rows (0 : Int)) ”
  &&  (intArray2.mixed_full m r c rows)
) ∨
(
forall (r : Int) (c : Int) (m : Int) ,
  (intArray2.undef_full m r c)
|--
  EX rows : (List (List (Option Int))),
  “ (ConstructionPrefix r c rows (0 : Int)) ”
  &&  (intArray2.mixed_full m r c rows)
)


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
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_3 : solver_entail_wit_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_4 : solver_entail_wit_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_5 : solver_entail_wit_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_6 : solver_entail_wit_6 (programVariables := programVariables)
  proof_of_solver_entail_wit_7 : solver_entail_wit_7 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
  proof_of_solver_return_wit_2 : solver_return_wit_2 (programVariables := programVariables)
  proof_of_solver_return_wit_3 : solver_return_wit_3 (programVariables := programVariables)
  proof_of_solver_which_implies_wit_1 : solver_which_implies_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_goal
