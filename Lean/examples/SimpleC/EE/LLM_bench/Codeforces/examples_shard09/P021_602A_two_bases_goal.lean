import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P021_602A_two_bases_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P021_602A_two_bases_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P021_602A_two_bases_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P021_602A_two_bases_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P021_602A_two_bases_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P021_602A_two_bases_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P021_602A_two_bases_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P021_602A_two_bases_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def numeral_value_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P021_602A_two_bases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (digits : (List Int)) (d : Int) (n : Int) (b : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 10)) (PreH3 : (2 <= b)) (PreH4 : (b <= 40)) (PreH5 : (n = ((@Zlength Int) (digits)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k digits (0 : Int))) ∧ ((Znth k digits (0 : Int)) < b)))) ,
  ((( &( "v" ) )) # Int64 |->_)
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** (intArray.full d n digits)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def numeral_value_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P021_602A_two_bases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (digits : (List Int)) (d : Int) (n : Int) (b : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 10)) (PreH3 : (2 <= b)) (PreH4 : (b <= 40)) (PreH5 : (n = ((@Zlength Int) (digits)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k digits (0 : Int))) ∧ ((Znth k digits (0 : Int)) < b)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** (intArray.full d n digits)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def numeral_value_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P021_602A_two_bases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (digits : (List Int)) (d : Int) (n : Int) (b : Int) (i : Int) (v : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10)) (PreH4 : (2 <= b)) (PreH5 : (b <= 40)) (PreH6 : (n = ((@Zlength Int) (digits)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k digits (0 : Int))) ∧ ((Znth k digits (0 : Int)) < b)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (v = (numeral (b) (((@sublist Int) ((0 : Int)) (i) (digits)))))) (PreH11 : ((0 : Int) <= v)) (PreH12 : (v <= ((Z.pow (40) (i)) - 1))) ,
  (intArray.full d n digits)
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int64 |-> (((v * b) + (Znth i digits (0 : Int)))))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def numeral_value_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P021_602A_two_bases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (digits : (List Int)) (d : Int) (n : Int) (b : Int) (i : Int) (v : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10)) (PreH4 : (2 <= b)) (PreH5 : (b <= 40)) (PreH6 : (n = ((@Zlength Int) (digits)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k digits (0 : Int))) ∧ ((Znth k digits (0 : Int)) < b)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (v = (numeral (b) (((@sublist Int) ((0 : Int)) (i) (digits)))))) (PreH11 : ((0 : Int) <= v)) (PreH12 : (v <= ((Z.pow (40) (i)) - 1))) ,
  (intArray.full d n digits)
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int64 |-> (((v * b) + (Znth i digits (0 : Int)))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def numeral_value_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P021_602A_two_bases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (digits : (List Int)) (d : Int) (n : Int) (b : Int) (i : Int) (v : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10)) (PreH4 : (2 <= b)) (PreH5 : (b <= 40)) (PreH6 : (n = ((@Zlength Int) (digits)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k digits (0 : Int))) ∧ ((Znth k digits (0 : Int)) < b)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (v = (numeral (b) (((@sublist Int) ((0 : Int)) (i) (digits)))))) (PreH11 : ((0 : Int) <= v)) (PreH12 : (v <= ((Z.pow (40) (i)) - 1))) ,
  (intArray.full d n digits)
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int64 |-> (v))
|--
  “ (((v * b) + (Znth i digits (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((v * b) + (Znth i digits (0 : Int)))) ”
) ∨
(
forall (digits : (List Int)) (d : Int) (n : Int) (b : Int) (i : Int) (v : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10)) (PreH4 : (2 <= b)) (PreH5 : (b <= 40)) (PreH6 : (n = ((@Zlength Int) (digits)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k digits (0 : Int))) ∧ ((Znth k digits (0 : Int)) < b)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (v = (numeral (b) (((@sublist Int) ((0 : Int)) (i) (digits)))))) (PreH11 : ((0 : Int) <= v)) (PreH12 : (v <= ((Z.pow (40) (i)) - 1))) ,
  (intArray.full d n digits)
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int64 |-> (v))
|--
  “ (((v * b) + (Znth i digits (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((v * b) + (Znth i digits (0 : Int)))) ”
)

noncomputable def numeral_value_safety_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P021_602A_two_bases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (digits : (List Int)) (d : Int) (n : Int) (b : Int) (i : Int) (v : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10)) (PreH4 : (2 <= b)) (PreH5 : (b <= 40)) (PreH6 : (n = ((@Zlength Int) (digits)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k digits (0 : Int))) ∧ ((Znth k digits (0 : Int)) < b)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (v = (numeral (b) (((@sublist Int) ((0 : Int)) (i) (digits)))))) (PreH11 : ((0 : Int) <= v)) (PreH12 : (v <= ((Z.pow (40) (i)) - 1))) ,
  (intArray.full d n digits)
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int64 |-> (v))
|--
  “ (((v * b) + (Znth i digits (0 : Int))) <= 9223372036854775807) ”

noncomputable def numeral_value_safety_wit_5_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P021_602A_two_bases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (digits : (List Int)) (d : Int) (n : Int) (b : Int) (i : Int) (v : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10)) (PreH4 : (2 <= b)) (PreH5 : (b <= 40)) (PreH6 : (n = ((@Zlength Int) (digits)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k digits (0 : Int))) ∧ ((Znth k digits (0 : Int)) < b)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (v = (numeral (b) (((@sublist Int) ((0 : Int)) (i) (digits)))))) (PreH11 : ((0 : Int) <= v)) (PreH12 : (v <= ((Z.pow (40) (i)) - 1))) ,
  (intArray.full d n digits)
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int64 |-> (v))
|--
  “ ((-9223372036854775808) <= ((v * b) + (Znth i digits (0 : Int)))) ”

noncomputable def numeral_value_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P021_602A_two_bases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (digits : (List Int)) (d : Int) (n : Int) (b : Int) (i : Int) (v : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10)) (PreH4 : (2 <= b)) (PreH5 : (b <= 40)) (PreH6 : (n = ((@Zlength Int) (digits)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k digits (0 : Int))) ∧ ((Znth k digits (0 : Int)) < b)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (v = (numeral (b) (((@sublist Int) ((0 : Int)) (i) (digits)))))) (PreH11 : ((0 : Int) <= v)) (PreH12 : (v <= ((Z.pow (40) (i)) - 1))) ,
  ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** (intArray.full d n digits)
|--
  “ ((v * b) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (v * b)) ”
) ∨
(
forall (digits : (List Int)) (d : Int) (n : Int) (b : Int) (i : Int) (v : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10)) (PreH4 : (2 <= b)) (PreH5 : (b <= 40)) (PreH6 : (n = ((@Zlength Int) (digits)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k digits (0 : Int))) ∧ ((Znth k digits (0 : Int)) < b)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (v = (numeral (b) (((@sublist Int) ((0 : Int)) (i) (digits)))))) (PreH11 : ((0 : Int) <= v)) (PreH12 : (v <= ((Z.pow (40) (i)) - 1))) ,
  ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** (intArray.full d n digits)
|--
  “ ((v * b) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (v * b)) ”
)

noncomputable def numeral_value_safety_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P021_602A_two_bases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (digits : (List Int)) (d : Int) (n : Int) (b : Int) (i : Int) (v : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10)) (PreH4 : (2 <= b)) (PreH5 : (b <= 40)) (PreH6 : (n = ((@Zlength Int) (digits)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k digits (0 : Int))) ∧ ((Znth k digits (0 : Int)) < b)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (v = (numeral (b) (((@sublist Int) ((0 : Int)) (i) (digits)))))) (PreH11 : ((0 : Int) <= v)) (PreH12 : (v <= ((Z.pow (40) (i)) - 1))) ,
  ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** (intArray.full d n digits)
|--
  “ ((v * b) <= 9223372036854775807) ”

noncomputable def numeral_value_safety_wit_6_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P021_602A_two_bases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (digits : (List Int)) (d : Int) (n : Int) (b : Int) (i : Int) (v : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10)) (PreH4 : (2 <= b)) (PreH5 : (b <= 40)) (PreH6 : (n = ((@Zlength Int) (digits)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k digits (0 : Int))) ∧ ((Znth k digits (0 : Int)) < b)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (v = (numeral (b) (((@sublist Int) ((0 : Int)) (i) (digits)))))) (PreH11 : ((0 : Int) <= v)) (PreH12 : (v <= ((Z.pow (40) (i)) - 1))) ,
  ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** (intArray.full d n digits)
|--
  “ ((-9223372036854775808) <= (v * b)) ”

noncomputable def numeral_value_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P021_602A_two_bases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (digits : (List Int)) (d : Int) (n : Int) (b : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 10)) (PreH3 : (2 <= b)) (PreH4 : (b <= 40)) (PreH5 : (n = ((@Zlength Int) (digits)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k digits (0 : Int))) ∧ ((Znth k digits (0 : Int)) < b)))) ,
  (intArray.full d n digits)
|--
  “ (1 <= n) ” &&
  “ (n <= 10) ” &&
  “ (2 <= b) ” &&
  “ (b <= 40) ” &&
  “ (n = ((@Zlength Int) (digits))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k digits (0 : Int))) ∧ ((Znth k digits (0 : Int)) < b))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) = (numeral (b) (((@sublist Int) ((0 : Int)) ((0 : Int)) (digits))))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((Z.pow (40) ((0 : Int))) - 1)) ”
  &&  (intArray.full d n digits)
) ∨
(
forall (digits : (List Int)) (n : Int) (b : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 10)) (PreH3 : (2 <= b)) (PreH4 : (b <= 40)) (PreH5 : (n = ((@Zlength Int) (digits)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k digits (0 : Int))) ∧ ((Znth k digits (0 : Int)) < b)))) ,
  TT && emp 
|--
  “ ((0 : Int) <= ((Z.pow (40) ((0 : Int))) - 1)) ” &&
  “ ((0 : Int) = (numeral (b) (((@sublist Int) ((0 : Int)) ((0 : Int)) (digits))))) ”
  &&  emp
)

noncomputable def numeral_value_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P021_602A_two_bases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (digits : (List Int)) (n : Int) (b : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 10)) (PreH3 : (2 <= b)) (PreH4 : (b <= 40)) (PreH5 : (n = ((@Zlength Int) (digits)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k digits (0 : Int))) ∧ ((Znth k digits (0 : Int)) < b)))) ,
  ((0 : Int) <= ((Z.pow (40) ((0 : Int))) - 1))

noncomputable def numeral_value_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P021_602A_two_bases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (digits : (List Int)) (n : Int) (b : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 10)) (PreH3 : (2 <= b)) (PreH4 : (b <= 40)) (PreH5 : (n = ((@Zlength Int) (digits)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k digits (0 : Int))) ∧ ((Znth k digits (0 : Int)) < b)))) ,
  ((0 : Int) = (numeral (b) (((@sublist Int) ((0 : Int)) ((0 : Int)) (digits)))))

noncomputable def numeral_value_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P021_602A_two_bases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (digits : (List Int)) (d : Int) (n : Int) (b : Int) (i : Int) (v : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10)) (PreH4 : (2 <= b)) (PreH5 : (b <= 40)) (PreH6 : (n = ((@Zlength Int) (digits)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k digits (0 : Int))) ∧ ((Znth k digits (0 : Int)) < b)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (v = (numeral (b) (((@sublist Int) ((0 : Int)) (i) (digits)))))) (PreH11 : ((0 : Int) <= v)) (PreH12 : (v <= ((Z.pow (40) (i)) - 1))) ,
  (intArray.full d n digits)
|--
  “ (1 <= n) ” &&
  “ (n <= 10) ” &&
  “ (2 <= b) ” &&
  “ (b <= 40) ” &&
  “ (n = ((@Zlength Int) (digits))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k digits (0 : Int))) ∧ ((Znth k digits (0 : Int)) < b))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((v * b) + (Znth i digits (0 : Int))) = (numeral (b) (((@sublist Int) ((0 : Int)) ((i + 1)) (digits))))) ” &&
  “ ((0 : Int) <= ((v * b) + (Znth i digits (0 : Int)))) ” &&
  “ (((v * b) + (Znth i digits (0 : Int))) <= ((Z.pow (40) ((i + 1))) - 1)) ”
  &&  (intArray.full d n digits)
) ∨
(
forall (digits : (List Int)) (n : Int) (b : Int) (i : Int) (v : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10)) (PreH4 : (2 <= b)) (PreH5 : (b <= 40)) (PreH6 : (n = ((@Zlength Int) (digits)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k digits (0 : Int))) ∧ ((Znth k digits (0 : Int)) < b)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (v = (numeral (b) (((@sublist Int) ((0 : Int)) (i) (digits)))))) (PreH11 : ((0 : Int) <= v)) (PreH12 : (v <= ((Z.pow (40) (i)) - 1))) ,
  TT && emp 
|--
  “ (((v * b) + (Znth i digits (0 : Int))) <= ((Z.pow (40) ((i + 1))) - 1)) ” &&
  “ (((v * b) + (Znth i digits (0 : Int))) = (numeral (b) (((@sublist Int) ((0 : Int)) ((i + 1)) (digits))))) ”
  &&  emp
)

noncomputable def numeral_value_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P021_602A_two_bases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (digits : (List Int)) (n : Int) (b : Int) (i : Int) (v : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10)) (PreH4 : (2 <= b)) (PreH5 : (b <= 40)) (PreH6 : (n = ((@Zlength Int) (digits)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k digits (0 : Int))) ∧ ((Znth k digits (0 : Int)) < b)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (v = (numeral (b) (((@sublist Int) ((0 : Int)) (i) (digits)))))) (PreH11 : ((0 : Int) <= v)) (PreH12 : (v <= ((Z.pow (40) (i)) - 1))) ,
  (((v * b) + (Znth i digits (0 : Int))) <= ((Z.pow (40) ((i + 1))) - 1))

noncomputable def numeral_value_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P021_602A_two_bases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (digits : (List Int)) (n : Int) (b : Int) (i : Int) (v : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10)) (PreH4 : (2 <= b)) (PreH5 : (b <= 40)) (PreH6 : (n = ((@Zlength Int) (digits)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k digits (0 : Int))) ∧ ((Znth k digits (0 : Int)) < b)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (v = (numeral (b) (((@sublist Int) ((0 : Int)) (i) (digits)))))) (PreH11 : ((0 : Int) <= v)) (PreH12 : (v <= ((Z.pow (40) (i)) - 1))) ,
  (((v * b) + (Znth i digits (0 : Int))) = (numeral (b) (((@sublist Int) ((0 : Int)) ((i + 1)) (digits)))))

noncomputable def numeral_value_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P021_602A_two_bases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (digits : (List Int)) (d : Int) (n : Int) (b : Int) (i : Int) (v : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10)) (PreH4 : (2 <= b)) (PreH5 : (b <= 40)) (PreH6 : (n = ((@Zlength Int) (digits)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k digits (0 : Int))) ∧ ((Znth k digits (0 : Int)) < b)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (v = (numeral (b) (((@sublist Int) ((0 : Int)) (i) (digits)))))) (PreH11 : ((0 : Int) <= v)) (PreH12 : (v <= ((Z.pow (40) (i)) - 1))) ,
  (intArray.full d n digits)
|--
  “ (v = (numeral (b) (digits))) ”
  &&  (intArray.full d n digits)
) ∨
(
forall (digits : (List Int)) (n : Int) (b : Int) (i : Int) (v : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10)) (PreH4 : (2 <= b)) (PreH5 : (b <= 40)) (PreH6 : (n = ((@Zlength Int) (digits)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k digits (0 : Int))) ∧ ((Znth k digits (0 : Int)) < b)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (v = (numeral (b) (((@sublist Int) ((0 : Int)) (i) (digits)))))) (PreH11 : ((0 : Int) <= v)) (PreH12 : (v <= ((Z.pow (40) (i)) - 1))) ,
  TT && emp 
|--
  “ (v = (numeral (b) (digits))) ”
  &&  emp
)

noncomputable def numeral_value_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P021_602A_two_bases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (digits : (List Int)) (n : Int) (b : Int) (i : Int) (v : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10)) (PreH4 : (2 <= b)) (PreH5 : (b <= 40)) (PreH6 : (n = ((@Zlength Int) (digits)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k digits (0 : Int))) ∧ ((Znth k digits (0 : Int)) < b)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (v = (numeral (b) (((@sublist Int) ((0 : Int)) (i) (digits)))))) (PreH11 : ((0 : Int) <= v)) (PreH12 : (v <= ((Z.pow (40) (i)) - 1))) ,
  (v = (numeral (b) (digits)))

noncomputable def numeral_value_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P021_602A_two_bases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (digits : (List Int)) (d : Int) (n : Int) (b : Int) (i : Int) (v : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10)) (PreH4 : (2 <= b)) (PreH5 : (b <= 40)) (PreH6 : (n = ((@Zlength Int) (digits)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k digits (0 : Int))) ∧ ((Znth k digits (0 : Int)) < b)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (v = (numeral (b) (((@sublist Int) ((0 : Int)) (i) (digits)))))) (PreH11 : ((0 : Int) <= v)) (PreH12 : (v <= ((Z.pow (40) (i)) - 1))) ,
  (intArray.full d n digits)
|--
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 10) ” &&
  “ (2 <= b) ” &&
  “ (b <= 40) ” &&
  “ (n = ((@Zlength Int) (digits))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k digits (0 : Int))) ∧ ((Znth k digits (0 : Int)) < b))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (v = (numeral (b) (((@sublist Int) ((0 : Int)) (i) (digits))))) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= ((Z.pow (40) (i)) - 1)) ”
  &&  (((d + (i * sizeof(INT)))) # Int |-> ((Znth i digits (0 : Int))))
  ** (intArray.missing_i d i (0 : Int) n digits)

noncomputable def solver_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P021_602A_two_bases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_digits : (List Int)) (y_digits : (List Int)) (bx : Int) (basey : Int) (x : Int) (n : Int) (y : Int) (m : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval < retval_2)) (PreH2 : (retval_2 = (numeral (basey) (y_digits)))) (PreH3 : (retval = (numeral (bx) (x_digits)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 10)) (PreH6 : (1 <= m)) (PreH7 : (m <= 10)) (PreH8 : (2 <= bx)) (PreH9 : (bx <= 40)) (PreH10 : (2 <= basey)) (PreH11 : (basey <= 40)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i x_digits (0 : Int))) ∧ ((Znth i x_digits (0 : Int)) < bx)))) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((0 : Int) <= (Znth i y_digits (0 : Int))) ∧ ((Znth i y_digits (0 : Int)) < basey)))) (PreH14 : (Pre bx basey x_digits y_digits)) (PreH15 : (n = ((@Zlength Int) (x_digits)))) (PreH16 : (m = ((@Zlength Int) (y_digits)))) ,
  (intArray.full y m y_digits)
  ** ((( &( "vy" ) )) # Int64 |-> (retval_2))
  ** (intArray.full x n x_digits)
  ** ((( &( "vx" ) )) # Int64 |-> (retval))
  ** ((( &( "bx" ) )) # Int |-> (bx))
  ** ((( &( "basey" ) )) # Int |-> (basey))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "m" ) )) # Int |-> (m))
|--
  “ (60 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 60) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P021_602A_two_bases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_digits : (List Int)) (y_digits : (List Int)) (bx : Int) (basey : Int) (x : Int) (n : Int) (y : Int) (m : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval > retval_2)) (PreH2 : (retval >= retval_2)) (PreH3 : (retval_2 = (numeral (basey) (y_digits)))) (PreH4 : (retval = (numeral (bx) (x_digits)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 10)) (PreH7 : (1 <= m)) (PreH8 : (m <= 10)) (PreH9 : (2 <= bx)) (PreH10 : (bx <= 40)) (PreH11 : (2 <= basey)) (PreH12 : (basey <= 40)) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i x_digits (0 : Int))) ∧ ((Znth i x_digits (0 : Int)) < bx)))) (PreH14 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((0 : Int) <= (Znth i y_digits (0 : Int))) ∧ ((Znth i y_digits (0 : Int)) < basey)))) (PreH15 : (Pre bx basey x_digits y_digits)) (PreH16 : (n = ((@Zlength Int) (x_digits)))) (PreH17 : (m = ((@Zlength Int) (y_digits)))) ,
  (intArray.full y m y_digits)
  ** ((( &( "vy" ) )) # Int64 |-> (retval_2))
  ** (intArray.full x n x_digits)
  ** ((( &( "vx" ) )) # Int64 |-> (retval))
  ** ((( &( "bx" ) )) # Int |-> (bx))
  ** ((( &( "basey" ) )) # Int |-> (basey))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "m" ) )) # Int |-> (m))
|--
  “ (62 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 62) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P021_602A_two_bases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_digits : (List Int)) (y_digits : (List Int)) (bx : Int) (basey : Int) (x : Int) (n : Int) (y : Int) (m : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval <= retval_2)) (PreH2 : (retval >= retval_2)) (PreH3 : (retval_2 = (numeral (basey) (y_digits)))) (PreH4 : (retval = (numeral (bx) (x_digits)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 10)) (PreH7 : (1 <= m)) (PreH8 : (m <= 10)) (PreH9 : (2 <= bx)) (PreH10 : (bx <= 40)) (PreH11 : (2 <= basey)) (PreH12 : (basey <= 40)) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i x_digits (0 : Int))) ∧ ((Znth i x_digits (0 : Int)) < bx)))) (PreH14 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((0 : Int) <= (Znth i y_digits (0 : Int))) ∧ ((Znth i y_digits (0 : Int)) < basey)))) (PreH15 : (Pre bx basey x_digits y_digits)) (PreH16 : (n = ((@Zlength Int) (x_digits)))) (PreH17 : (m = ((@Zlength Int) (y_digits)))) ,
  (intArray.full y m y_digits)
  ** ((( &( "vy" ) )) # Int64 |-> (retval_2))
  ** (intArray.full x n x_digits)
  ** ((( &( "vx" ) )) # Int64 |-> (retval))
  ** ((( &( "bx" ) )) # Int |-> (bx))
  ** ((( &( "basey" ) )) # Int |-> (basey))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "m" ) )) # Int |-> (m))
|--
  “ (61 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 61) ”

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P021_602A_two_bases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x_digits : (List Int)) (y_digits : (List Int)) (bx : Int) (basey : Int) (x : Int) (n : Int) (y : Int) (m : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval < retval_2)) (PreH2 : (retval_2 = (numeral (basey) (y_digits)))) (PreH3 : (retval = (numeral (bx) (x_digits)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 10)) (PreH6 : (1 <= m)) (PreH7 : (m <= 10)) (PreH8 : (2 <= bx)) (PreH9 : (bx <= 40)) (PreH10 : (2 <= basey)) (PreH11 : (basey <= 40)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i x_digits (0 : Int))) ∧ ((Znth i x_digits (0 : Int)) < bx)))) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((0 : Int) <= (Znth i y_digits (0 : Int))) ∧ ((Znth i y_digits (0 : Int)) < basey)))) (PreH14 : (Pre bx basey x_digits y_digits)) (PreH15 : (n = ((@Zlength Int) (x_digits)))) (PreH16 : (m = ((@Zlength Int) (y_digits)))) ,
  (intArray.full y m y_digits)
  ** (intArray.full x n x_digits)
|--
  “ (Spec bx basey x_digits y_digits 60) ”
  &&  (intArray.full x n x_digits)
  ** (intArray.full y m y_digits)
) ∨
(
forall (x_digits : (List Int)) (y_digits : (List Int)) (bx : Int) (basey : Int) (n : Int) (m : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval < retval_2)) (PreH2 : (retval_2 = (numeral (basey) (y_digits)))) (PreH3 : (retval = (numeral (bx) (x_digits)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 10)) (PreH6 : (1 <= m)) (PreH7 : (m <= 10)) (PreH8 : (2 <= bx)) (PreH9 : (bx <= 40)) (PreH10 : (2 <= basey)) (PreH11 : (basey <= 40)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i x_digits (0 : Int))) ∧ ((Znth i x_digits (0 : Int)) < bx)))) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((0 : Int) <= (Znth i y_digits (0 : Int))) ∧ ((Znth i y_digits (0 : Int)) < basey)))) (PreH14 : (Pre bx basey x_digits y_digits)) (PreH15 : (n = ((@Zlength Int) (x_digits)))) (PreH16 : (m = ((@Zlength Int) (y_digits)))) ,
  TT && emp 
|--
  “ (Spec bx basey x_digits y_digits 60) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P021_602A_two_bases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_digits : (List Int)) (y_digits : (List Int)) (bx : Int) (basey : Int) (n : Int) (m : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval < retval_2)) (PreH2 : (retval_2 = (numeral (basey) (y_digits)))) (PreH3 : (retval = (numeral (bx) (x_digits)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 10)) (PreH6 : (1 <= m)) (PreH7 : (m <= 10)) (PreH8 : (2 <= bx)) (PreH9 : (bx <= 40)) (PreH10 : (2 <= basey)) (PreH11 : (basey <= 40)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i x_digits (0 : Int))) ∧ ((Znth i x_digits (0 : Int)) < bx)))) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((0 : Int) <= (Znth i y_digits (0 : Int))) ∧ ((Znth i y_digits (0 : Int)) < basey)))) (PreH14 : (Pre bx basey x_digits y_digits)) (PreH15 : (n = ((@Zlength Int) (x_digits)))) (PreH16 : (m = ((@Zlength Int) (y_digits)))) ,
  (Spec bx basey x_digits y_digits 60)

noncomputable def solver_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P021_602A_two_bases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x_digits : (List Int)) (y_digits : (List Int)) (bx : Int) (basey : Int) (x : Int) (n : Int) (y : Int) (m : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval > retval_2)) (PreH2 : (retval >= retval_2)) (PreH3 : (retval_2 = (numeral (basey) (y_digits)))) (PreH4 : (retval = (numeral (bx) (x_digits)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 10)) (PreH7 : (1 <= m)) (PreH8 : (m <= 10)) (PreH9 : (2 <= bx)) (PreH10 : (bx <= 40)) (PreH11 : (2 <= basey)) (PreH12 : (basey <= 40)) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i x_digits (0 : Int))) ∧ ((Znth i x_digits (0 : Int)) < bx)))) (PreH14 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((0 : Int) <= (Znth i y_digits (0 : Int))) ∧ ((Znth i y_digits (0 : Int)) < basey)))) (PreH15 : (Pre bx basey x_digits y_digits)) (PreH16 : (n = ((@Zlength Int) (x_digits)))) (PreH17 : (m = ((@Zlength Int) (y_digits)))) ,
  (intArray.full y m y_digits)
  ** (intArray.full x n x_digits)
|--
  “ (Spec bx basey x_digits y_digits 62) ”
  &&  (intArray.full x n x_digits)
  ** (intArray.full y m y_digits)
) ∨
(
forall (x_digits : (List Int)) (y_digits : (List Int)) (bx : Int) (basey : Int) (n : Int) (m : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval > retval_2)) (PreH2 : (retval >= retval_2)) (PreH3 : (retval_2 = (numeral (basey) (y_digits)))) (PreH4 : (retval = (numeral (bx) (x_digits)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 10)) (PreH7 : (1 <= m)) (PreH8 : (m <= 10)) (PreH9 : (2 <= bx)) (PreH10 : (bx <= 40)) (PreH11 : (2 <= basey)) (PreH12 : (basey <= 40)) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i x_digits (0 : Int))) ∧ ((Znth i x_digits (0 : Int)) < bx)))) (PreH14 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((0 : Int) <= (Znth i y_digits (0 : Int))) ∧ ((Znth i y_digits (0 : Int)) < basey)))) (PreH15 : (Pre bx basey x_digits y_digits)) (PreH16 : (n = ((@Zlength Int) (x_digits)))) (PreH17 : (m = ((@Zlength Int) (y_digits)))) ,
  TT && emp 
|--
  “ (Spec bx basey x_digits y_digits 62) ”
  &&  emp
)

noncomputable def solver_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P021_602A_two_bases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_digits : (List Int)) (y_digits : (List Int)) (bx : Int) (basey : Int) (n : Int) (m : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval > retval_2)) (PreH2 : (retval >= retval_2)) (PreH3 : (retval_2 = (numeral (basey) (y_digits)))) (PreH4 : (retval = (numeral (bx) (x_digits)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 10)) (PreH7 : (1 <= m)) (PreH8 : (m <= 10)) (PreH9 : (2 <= bx)) (PreH10 : (bx <= 40)) (PreH11 : (2 <= basey)) (PreH12 : (basey <= 40)) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i x_digits (0 : Int))) ∧ ((Znth i x_digits (0 : Int)) < bx)))) (PreH14 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((0 : Int) <= (Znth i y_digits (0 : Int))) ∧ ((Znth i y_digits (0 : Int)) < basey)))) (PreH15 : (Pre bx basey x_digits y_digits)) (PreH16 : (n = ((@Zlength Int) (x_digits)))) (PreH17 : (m = ((@Zlength Int) (y_digits)))) ,
  (Spec bx basey x_digits y_digits 62)

noncomputable def solver_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P021_602A_two_bases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x_digits : (List Int)) (y_digits : (List Int)) (bx : Int) (basey : Int) (x : Int) (n : Int) (y : Int) (m : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval <= retval_2)) (PreH2 : (retval >= retval_2)) (PreH3 : (retval_2 = (numeral (basey) (y_digits)))) (PreH4 : (retval = (numeral (bx) (x_digits)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 10)) (PreH7 : (1 <= m)) (PreH8 : (m <= 10)) (PreH9 : (2 <= bx)) (PreH10 : (bx <= 40)) (PreH11 : (2 <= basey)) (PreH12 : (basey <= 40)) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i x_digits (0 : Int))) ∧ ((Znth i x_digits (0 : Int)) < bx)))) (PreH14 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((0 : Int) <= (Znth i y_digits (0 : Int))) ∧ ((Znth i y_digits (0 : Int)) < basey)))) (PreH15 : (Pre bx basey x_digits y_digits)) (PreH16 : (n = ((@Zlength Int) (x_digits)))) (PreH17 : (m = ((@Zlength Int) (y_digits)))) ,
  (intArray.full y m y_digits)
  ** (intArray.full x n x_digits)
|--
  “ (Spec bx basey x_digits y_digits 61) ”
  &&  (intArray.full x n x_digits)
  ** (intArray.full y m y_digits)
) ∨
(
forall (x_digits : (List Int)) (y_digits : (List Int)) (bx : Int) (basey : Int) (n : Int) (m : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval <= retval_2)) (PreH2 : (retval >= retval_2)) (PreH3 : (retval_2 = (numeral (basey) (y_digits)))) (PreH4 : (retval = (numeral (bx) (x_digits)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 10)) (PreH7 : (1 <= m)) (PreH8 : (m <= 10)) (PreH9 : (2 <= bx)) (PreH10 : (bx <= 40)) (PreH11 : (2 <= basey)) (PreH12 : (basey <= 40)) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i x_digits (0 : Int))) ∧ ((Znth i x_digits (0 : Int)) < bx)))) (PreH14 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((0 : Int) <= (Znth i y_digits (0 : Int))) ∧ ((Znth i y_digits (0 : Int)) < basey)))) (PreH15 : (Pre bx basey x_digits y_digits)) (PreH16 : (n = ((@Zlength Int) (x_digits)))) (PreH17 : (m = ((@Zlength Int) (y_digits)))) ,
  TT && emp 
|--
  “ (Spec bx basey x_digits y_digits 61) ”
  &&  emp
)

noncomputable def solver_return_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P021_602A_two_bases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_digits : (List Int)) (y_digits : (List Int)) (bx : Int) (basey : Int) (n : Int) (m : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval <= retval_2)) (PreH2 : (retval >= retval_2)) (PreH3 : (retval_2 = (numeral (basey) (y_digits)))) (PreH4 : (retval = (numeral (bx) (x_digits)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 10)) (PreH7 : (1 <= m)) (PreH8 : (m <= 10)) (PreH9 : (2 <= bx)) (PreH10 : (bx <= 40)) (PreH11 : (2 <= basey)) (PreH12 : (basey <= 40)) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i x_digits (0 : Int))) ∧ ((Znth i x_digits (0 : Int)) < bx)))) (PreH14 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((0 : Int) <= (Znth i y_digits (0 : Int))) ∧ ((Znth i y_digits (0 : Int)) < basey)))) (PreH15 : (Pre bx basey x_digits y_digits)) (PreH16 : (n = ((@Zlength Int) (x_digits)))) (PreH17 : (m = ((@Zlength Int) (y_digits)))) ,
  (Spec bx basey x_digits y_digits 61)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P021_602A_two_bases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_digits : (List Int)) (y_digits : (List Int)) (bx : Int) (basey : Int) (x : Int) (n : Int) (y : Int) (m : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 10)) (PreH3 : (1 <= m)) (PreH4 : (m <= 10)) (PreH5 : (2 <= bx)) (PreH6 : (bx <= 40)) (PreH7 : (2 <= basey)) (PreH8 : (basey <= 40)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i x_digits (0 : Int))) ∧ ((Znth i x_digits (0 : Int)) < bx)))) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((0 : Int) <= (Znth i y_digits (0 : Int))) ∧ ((Znth i y_digits (0 : Int)) < basey)))) (PreH11 : (Pre bx basey x_digits y_digits)) (PreH12 : (n = ((@Zlength Int) (x_digits)))) (PreH13 : (m = ((@Zlength Int) (y_digits)))) ,
  (intArray.full x n x_digits)
  ** (intArray.full y m y_digits)
|--
  “ (1 <= n) ” &&
  “ (n <= 10) ” &&
  “ (2 <= bx) ” &&
  “ (bx <= 40) ” &&
  “ (n = ((@Zlength Int) (x_digits))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k x_digits (0 : Int))) ∧ ((Znth k x_digits (0 : Int)) < bx))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 10) ” &&
  “ (1 <= m) ” &&
  “ (m <= 10) ” &&
  “ (2 <= bx) ” &&
  “ (bx <= 40) ” &&
  “ (2 <= basey) ” &&
  “ (basey <= 40) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i x_digits (0 : Int))) ∧ ((Znth i x_digits (0 : Int)) < bx))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((0 : Int) <= (Znth i y_digits (0 : Int))) ∧ ((Znth i y_digits (0 : Int)) < basey))) ” &&
  “ (Pre bx basey x_digits y_digits) ” &&
  “ (n = ((@Zlength Int) (x_digits))) ” &&
  “ (m = ((@Zlength Int) (y_digits))) ”
  &&  (intArray.full x n x_digits)
  ** (intArray.full y m y_digits)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P021_602A_two_bases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_digits : (List Int)) (y_digits : (List Int)) (bx : Int) (basey : Int) (x : Int) (n : Int) (y : Int) (m : Int) (retval : Int) ,
forall (PreH1 : (retval = (numeral (bx) (x_digits)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 10)) (PreH4 : (1 <= m)) (PreH5 : (m <= 10)) (PreH6 : (2 <= bx)) (PreH7 : (bx <= 40)) (PreH8 : (2 <= basey)) (PreH9 : (basey <= 40)) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i x_digits (0 : Int))) ∧ ((Znth i x_digits (0 : Int)) < bx)))) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((0 : Int) <= (Znth i y_digits (0 : Int))) ∧ ((Znth i y_digits (0 : Int)) < basey)))) (PreH12 : (Pre bx basey x_digits y_digits)) (PreH13 : (n = ((@Zlength Int) (x_digits)))) (PreH14 : (m = ((@Zlength Int) (y_digits)))) ,
  (intArray.full x n x_digits)
  ** (intArray.full y m y_digits)
|--
  “ (1 <= m) ” &&
  “ (m <= 10) ” &&
  “ (2 <= basey) ” &&
  “ (basey <= 40) ” &&
  “ (m = ((@Zlength Int) (y_digits))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= (Znth k y_digits (0 : Int))) ∧ ((Znth k y_digits (0 : Int)) < basey))) ” &&
  “ (retval = (numeral (bx) (x_digits))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 10) ” &&
  “ (1 <= m) ” &&
  “ (m <= 10) ” &&
  “ (2 <= bx) ” &&
  “ (bx <= 40) ” &&
  “ (2 <= basey) ” &&
  “ (basey <= 40) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i x_digits (0 : Int))) ∧ ((Znth i x_digits (0 : Int)) < bx))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((0 : Int) <= (Znth i y_digits (0 : Int))) ∧ ((Znth i y_digits (0 : Int)) < basey))) ” &&
  “ (Pre bx basey x_digits y_digits) ” &&
  “ (n = ((@Zlength Int) (x_digits))) ” &&
  “ (m = ((@Zlength Int) (y_digits))) ”
  &&  (intArray.full y m y_digits)
  ** (intArray.full x n x_digits)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_numeral_value_safety_wit_1 : numeral_value_safety_wit_1 (programVariables := programVariables)
  proof_of_numeral_value_safety_wit_2 : numeral_value_safety_wit_2 (programVariables := programVariables)
  proof_of_numeral_value_safety_wit_3 : numeral_value_safety_wit_3 (programVariables := programVariables)
  proof_of_numeral_value_safety_wit_4 : numeral_value_safety_wit_4 (programVariables := programVariables)
  proof_of_numeral_value_partial_solve_wit_1 : numeral_value_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_1 : solver_safety_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_2 : solver_safety_wit_2 (programVariables := programVariables)
  proof_of_solver_safety_wit_3 : solver_safety_wit_3 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_numeral_value_safety_wit_5 : numeral_value_safety_wit_5 (programVariables := programVariables)
  proof_of_numeral_value_safety_wit_6 : numeral_value_safety_wit_6 (programVariables := programVariables)
  proof_of_numeral_value_entail_wit_1 : numeral_value_entail_wit_1 (programVariables := programVariables)
  proof_of_numeral_value_entail_wit_2 : numeral_value_entail_wit_2 (programVariables := programVariables)
  proof_of_numeral_value_return_wit_1 : numeral_value_return_wit_1 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
  proof_of_solver_return_wit_2 : solver_return_wit_2 (programVariables := programVariables)
  proof_of_solver_return_wit_3 : solver_return_wit_3 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P021_602A_two_bases_goal
