import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P075_1474D_cleaning_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (old_pre0 : Int) (old_okpre0 : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (((pre + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (old_pre0))
  ** (int64Array.missing_i_shape pre (0 : Int) (0 : Int) (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (((okpre + ((0 : Int) * sizeof(CHAR)))) # Char |-> (old_okpre0))
  ** (charArray.missing_i_shape okpre (0 : Int) (0 : Int) (n + 1))
  ** (charArray.full_shape oksuf (n + 2))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (old_pre0 : Int) (old_okpre0 : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (((pre + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (old_pre0))
  ** (int64Array.missing_i_shape pre (0 : Int) (0 : Int) (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (((okpre + ((0 : Int) * sizeof(CHAR)))) # Char |-> (old_okpre0))
  ** (charArray.missing_i_shape okpre (0 : Int) (0 : Int) (n + 1))
  ** (charArray.full_shape oksuf (n + 2))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (old_okpre0 : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (((pre + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((0 : Int)))
  ** (int64Array.missing_i_shape pre (0 : Int) (0 : Int) (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (((okpre + ((0 : Int) * sizeof(CHAR)))) # Char |-> (old_okpre0))
  ** (charArray.missing_i_shape okpre (0 : Int) (0 : Int) (n + 1))
  ** (charArray.full_shape oksuf (n + 2))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (old_okpre0 : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (((pre + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((0 : Int)))
  ** (int64Array.missing_i_shape pre (0 : Int) (0 : Int) (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (((okpre + ((0 : Int) * sizeof(CHAR)))) # Char |-> (old_okpre0))
  ** (charArray.missing_i_shape okpre (0 : Int) (0 : Int) (n + 1))
  ** (charArray.full_shape oksuf (n + 2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (((pre + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((0 : Int)))
  ** (int64Array.missing_i_shape pre (0 : Int) (0 : Int) (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (((okpre + ((0 : Int) * sizeof(CHAR)))) # Char |-> (1))
  ** (charArray.missing_i_shape okpre (0 : Int) (0 : Int) (n + 1))
  ** (charArray.full_shape oksuf (n + 2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (old_pre_i : Int) (old_okpre_i : Int) (i : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Int) (pre_values)) = i)) (PreH8 : (((@Zlength Int) (okpre_values)) = i)) (PreH9 : (PrefixResidualState values pre_values okpre_values)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) ,
  (int64Array.seg pre (0 : Int) (i + 1) (pre_values ++ (old_pre_i :: (@List.nil Int))))
  ** (charArray.seg okpre (0 : Int) (i + 1) (okpre_values ++ (old_okpre_i :: (@List.nil Int))))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.missing_i_shape pre i i (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.missing_i_shape okpre i i (n + 1))
  ** (charArray.full_shape oksuf (n + 2))
|--
  “ (((Znth i ((0 : Int) :: values) (0 : Int)) - (Znth ((i - 1) - (0 : Int)) (pre_values ++ (old_pre_i :: (@List.nil Int))) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth i ((0 : Int) :: values) (0 : Int)) - (Znth ((i - 1) - (0 : Int)) (pre_values ++ (old_pre_i :: (@List.nil Int))) (0 : Int)))) ”
) ∨
(
forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (old_pre_i : Int) (old_okpre_i : Int) (i : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Int) (pre_values)) = i)) (PreH8 : (((@Zlength Int) (okpre_values)) = i)) (PreH9 : (PrefixResidualState values pre_values okpre_values)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) ,
  (int64Array.seg pre (0 : Int) (i + 1) (pre_values ++ (old_pre_i :: (@List.nil Int))))
  ** (charArray.seg okpre (0 : Int) (i + 1) (okpre_values ++ (old_okpre_i :: (@List.nil Int))))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.missing_i_shape pre i i (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.missing_i_shape okpre i i (n + 1))
  ** (charArray.full_shape oksuf (n + 2))
|--
  “ (((Znth i ((0 : Int) :: values) (0 : Int)) - (Znth ((i - 1) - (0 : Int)) (pre_values ++ (old_pre_i :: (@List.nil Int))) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth i ((0 : Int) :: values) (0 : Int)) - (Znth ((i - 1) - (0 : Int)) (pre_values ++ (old_pre_i :: (@List.nil Int))) (0 : Int)))) ”
)

noncomputable def solver_safety_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (old_pre_i : Int) (old_okpre_i : Int) (i : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Int) (pre_values)) = i)) (PreH8 : (((@Zlength Int) (okpre_values)) = i)) (PreH9 : (PrefixResidualState values pre_values okpre_values)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) ,
  (int64Array.seg pre (0 : Int) (i + 1) (pre_values ++ (old_pre_i :: (@List.nil Int))))
  ** (charArray.seg okpre (0 : Int) (i + 1) (okpre_values ++ (old_okpre_i :: (@List.nil Int))))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.missing_i_shape pre i i (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.missing_i_shape okpre i i (n + 1))
  ** (charArray.full_shape oksuf (n + 2))
|--
  “ (((Znth i ((0 : Int) :: values) (0 : Int)) - (Znth ((i - 1) - (0 : Int)) (pre_values ++ (old_pre_i :: (@List.nil Int))) (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_6_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (old_pre_i : Int) (old_okpre_i : Int) (i : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Int) (pre_values)) = i)) (PreH8 : (((@Zlength Int) (okpre_values)) = i)) (PreH9 : (PrefixResidualState values pre_values okpre_values)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) ,
  (int64Array.seg pre (0 : Int) (i + 1) (pre_values ++ (old_pre_i :: (@List.nil Int))))
  ** (charArray.seg okpre (0 : Int) (i + 1) (okpre_values ++ (old_okpre_i :: (@List.nil Int))))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.missing_i_shape pre i i (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.missing_i_shape okpre i i (n + 1))
  ** (charArray.full_shape oksuf (n + 2))
|--
  “ ((-9223372036854775808) <= ((Znth i ((0 : Int) :: values) (0 : Int)) - (Znth ((i - 1) - (0 : Int)) (pre_values ++ (old_pre_i :: (@List.nil Int))) (0 : Int)))) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (old_pre_i : Int) (old_okpre_i : Int) (i : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Int) (pre_values)) = i)) (PreH8 : (((@Zlength Int) (okpre_values)) = i)) (PreH9 : (PrefixResidualState values pre_values okpre_values)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) ,
  (int64Array.seg pre (0 : Int) (i + 1) (pre_values ++ (old_pre_i :: (@List.nil Int))))
  ** (charArray.seg okpre (0 : Int) (i + 1) (okpre_values ++ (old_okpre_i :: (@List.nil Int))))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.missing_i_shape pre i i (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.missing_i_shape okpre i i (n + 1))
  ** (charArray.full_shape oksuf (n + 2))
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (old_pre_i : Int) (old_okpre_i : Int) (i : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Int) (pre_values)) = i)) (PreH8 : (((@Zlength Int) (okpre_values)) = i)) (PreH9 : (PrefixResidualState values pre_values okpre_values)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) ,
  (int64Array.seg pre (0 : Int) (i + 1) (pre_values ++ (old_pre_i :: (@List.nil Int))))
  ** (charArray.seg okpre (0 : Int) (i + 1) (okpre_values ++ (old_okpre_i :: (@List.nil Int))))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.missing_i_shape pre i i (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.missing_i_shape okpre i i (n + 1))
  ** (charArray.full_shape oksuf (n + 2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (old_pre_i : Int) (old_okpre_i : Int) (i : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Int) (pre_values)) = i)) (PreH8 : (((@Zlength Int) (okpre_values)) = i)) (PreH9 : (PrefixResidualState values pre_values okpre_values)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) ,
  (int64Array.full pre (i + 1) ((@replace_Znth Int) (i) (((Znth i ((0 : Int) :: values) (0 : Int)) - (Znth ((i - 1) - (0 : Int)) (pre_values ++ (old_pre_i :: (@List.nil Int))) (0 : Int)))) ((pre_values ++ (old_pre_i :: (@List.nil Int))))))
  ** (charArray.seg okpre (0 : Int) (i + 1) (okpre_values ++ (old_okpre_i :: (@List.nil Int))))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.missing_i_shape pre i i (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.missing_i_shape okpre i i (n + 1))
  ** (charArray.full_shape oksuf (n + 2))
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (old_pre_i : Int) (old_okpre_i : Int) (i : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Int) (pre_values)) = i)) (PreH8 : (((@Zlength Int) (okpre_values)) = i)) (PreH9 : (PrefixResidualState values pre_values okpre_values)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) ,
  (int64Array.full pre (i + 1) ((@replace_Znth Int) (i) (((Znth i ((0 : Int) :: values) (0 : Int)) - (Znth ((i - 1) - (0 : Int)) (pre_values ++ (old_pre_i :: (@List.nil Int))) (0 : Int)))) ((pre_values ++ (old_pre_i :: (@List.nil Int))))))
  ** (charArray.seg okpre (0 : Int) (i + 1) (okpre_values ++ (old_okpre_i :: (@List.nil Int))))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.missing_i_shape pre i i (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.missing_i_shape okpre i i (n + 1))
  ** (charArray.full_shape oksuf (n + 2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (old_pre_i : Int) (old_okpre_i : Int) (i : Int) ,
forall (PreH1 : ((Znth ((i - 1) - (0 : Int)) (okpre_values ++ (old_okpre_i :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (pre_values)) = i)) (PreH9 : (((@Zlength Int) (okpre_values)) = i)) (PreH10 : (PrefixResidualState values pre_values okpre_values)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) ,
  (int64Array.full pre (i + 1) ((@replace_Znth Int) (i) (((Znth i ((0 : Int) :: values) (0 : Int)) - (Znth ((i - 1) - (0 : Int)) (pre_values ++ (old_pre_i :: (@List.nil Int))) (0 : Int)))) ((pre_values ++ (old_pre_i :: (@List.nil Int))))))
  ** (charArray.seg okpre (0 : Int) (i + 1) (okpre_values ++ (old_okpre_i :: (@List.nil Int))))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.missing_i_shape pre i i (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.missing_i_shape okpre i i (n + 1))
  ** (charArray.full_shape oksuf (n + 2))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (old_pre_i : Int) (old_okpre_i : Int) (i : Int) ,
forall (PreH1 : ((Znth ((i - 1) - (0 : Int)) (okpre_values ++ (old_okpre_i :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (pre_values)) = i)) (PreH9 : (((@Zlength Int) (okpre_values)) = i)) (PreH10 : (PrefixResidualState values pre_values okpre_values)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) ,
  (charArray.full okpre (i + 1) ((@replace_Znth Int) (i) ((0 : Int)) ((okpre_values ++ (old_okpre_i :: (@List.nil Int))))))
  ** (int64Array.full pre (i + 1) ((@replace_Znth Int) (i) (((Znth i ((0 : Int) :: values) (0 : Int)) - (Znth ((i - 1) - (0 : Int)) (pre_values ++ (old_pre_i :: (@List.nil Int))) (0 : Int)))) ((pre_values ++ (old_pre_i :: (@List.nil Int))))))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.missing_i_shape pre i i (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.missing_i_shape okpre i i (n + 1))
  ** (charArray.full_shape oksuf (n + 2))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (old_pre_i : Int) (old_okpre_i : Int) (i : Int) ,
forall (PreH1 : ((Znth ((i - 1) - (0 : Int)) (okpre_values ++ (old_okpre_i :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (pre_values)) = i)) (PreH9 : (((@Zlength Int) (okpre_values)) = i)) (PreH10 : (PrefixResidualState values pre_values okpre_values)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) ,
  (charArray.full okpre (i + 1) ((@replace_Znth Int) (i) ((0 : Int)) ((okpre_values ++ (old_okpre_i :: (@List.nil Int))))))
  ** (int64Array.full pre (i + 1) ((@replace_Znth Int) (i) (((Znth i ((0 : Int) :: values) (0 : Int)) - (Znth ((i - 1) - (0 : Int)) (pre_values ++ (old_pre_i :: (@List.nil Int))) (0 : Int)))) ((pre_values ++ (old_pre_i :: (@List.nil Int))))))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.missing_i_shape pre i i (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.missing_i_shape okpre i i (n + 1))
  ** (charArray.full_shape oksuf (n + 2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (old_pre_i : Int) (old_okpre_i : Int) (i : Int) ,
forall (PreH1 : ((Znth i ((@replace_Znth Int) (i) (((Znth i ((0 : Int) :: values) (0 : Int)) - (Znth ((i - 1) - (0 : Int)) (pre_values ++ (old_pre_i :: (@List.nil Int))) (0 : Int)))) ((pre_values ++ (old_pre_i :: (@List.nil Int))))) (0 : Int)) >= (0 : Int))) (PreH2 : ((Znth ((i - 1) - (0 : Int)) (okpre_values ++ (old_okpre_i :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (pre_values)) = i)) (PreH10 : (((@Zlength Int) (okpre_values)) = i)) (PreH11 : (PrefixResidualState values pre_values okpre_values)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) ,
  (charArray.full okpre (i + 1) ((@replace_Znth Int) (i) (1) ((okpre_values ++ (old_okpre_i :: (@List.nil Int))))))
  ** (int64Array.full pre (i + 1) ((@replace_Znth Int) (i) (((Znth i ((0 : Int) :: values) (0 : Int)) - (Znth ((i - 1) - (0 : Int)) (pre_values ++ (old_pre_i :: (@List.nil Int))) (0 : Int)))) ((pre_values ++ (old_pre_i :: (@List.nil Int))))))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.missing_i_shape pre i i (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.missing_i_shape okpre i i (n + 1))
  ** (charArray.full_shape oksuf (n + 2))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (old_pre_i : Int) (old_okpre_i : Int) (i : Int) ,
forall (PreH1 : ((Znth i ((@replace_Znth Int) (i) (((Znth i ((0 : Int) :: values) (0 : Int)) - (Znth ((i - 1) - (0 : Int)) (pre_values ++ (old_pre_i :: (@List.nil Int))) (0 : Int)))) ((pre_values ++ (old_pre_i :: (@List.nil Int))))) (0 : Int)) >= (0 : Int))) (PreH2 : ((Znth ((i - 1) - (0 : Int)) (okpre_values ++ (old_okpre_i :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (pre_values)) = i)) (PreH10 : (((@Zlength Int) (okpre_values)) = i)) (PreH11 : (PrefixResidualState values pre_values okpre_values)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) ,
  (charArray.full okpre (i + 1) ((@replace_Znth Int) (i) (1) ((okpre_values ++ (old_okpre_i :: (@List.nil Int))))))
  ** (int64Array.full pre (i + 1) ((@replace_Znth Int) (i) (((Znth i ((0 : Int) :: values) (0 : Int)) - (Znth ((i - 1) - (0 : Int)) (pre_values ++ (old_pre_i :: (@List.nil Int))) (0 : Int)))) ((pre_values ++ (old_pre_i :: (@List.nil Int))))))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.missing_i_shape pre i i (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.missing_i_shape okpre i i (n + 1))
  ** (charArray.full_shape oksuf (n + 2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (old_pre_i : Int) (old_okpre_i : Int) (i : Int) ,
forall (PreH1 : ((Znth i ((@replace_Znth Int) (i) (((Znth i ((0 : Int) :: values) (0 : Int)) - (Znth ((i - 1) - (0 : Int)) (pre_values ++ (old_pre_i :: (@List.nil Int))) (0 : Int)))) ((pre_values ++ (old_pre_i :: (@List.nil Int))))) (0 : Int)) < (0 : Int))) (PreH2 : ((Znth ((i - 1) - (0 : Int)) (okpre_values ++ (old_okpre_i :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (pre_values)) = i)) (PreH10 : (((@Zlength Int) (okpre_values)) = i)) (PreH11 : (PrefixResidualState values pre_values okpre_values)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) ,
  (charArray.full okpre (i + 1) ((@replace_Znth Int) (i) ((0 : Int)) ((okpre_values ++ (old_okpre_i :: (@List.nil Int))))))
  ** (int64Array.full pre (i + 1) ((@replace_Znth Int) (i) (((Znth i ((0 : Int) :: values) (0 : Int)) - (Znth ((i - 1) - (0 : Int)) (pre_values ++ (old_pre_i :: (@List.nil Int))) (0 : Int)))) ((pre_values ++ (old_pre_i :: (@List.nil Int))))))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.missing_i_shape pre i i (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.missing_i_shape okpre i i (n + 1))
  ** (charArray.full_shape oksuf (n + 2))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (old_pre_i : Int) (old_okpre_i : Int) (i : Int) ,
forall (PreH1 : ((Znth i ((@replace_Znth Int) (i) (((Znth i ((0 : Int) :: values) (0 : Int)) - (Znth ((i - 1) - (0 : Int)) (pre_values ++ (old_pre_i :: (@List.nil Int))) (0 : Int)))) ((pre_values ++ (old_pre_i :: (@List.nil Int))))) (0 : Int)) < (0 : Int))) (PreH2 : ((Znth ((i - 1) - (0 : Int)) (okpre_values ++ (old_okpre_i :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (pre_values)) = i)) (PreH10 : (((@Zlength Int) (okpre_values)) = i)) (PreH11 : (PrefixResidualState values pre_values okpre_values)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) ,
  (charArray.full okpre (i + 1) ((@replace_Znth Int) (i) ((0 : Int)) ((okpre_values ++ (old_okpre_i :: (@List.nil Int))))))
  ** (int64Array.full pre (i + 1) ((@replace_Znth Int) (i) (((Znth i ((0 : Int) :: values) (0 : Int)) - (Znth ((i - 1) - (0 : Int)) (pre_values ++ (old_pre_i :: (@List.nil Int))) (0 : Int)))) ((pre_values ++ (old_pre_i :: (@List.nil Int))))))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.missing_i_shape pre i i (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.missing_i_shape okpre i i (n + 1))
  ** (charArray.full_shape oksuf (n + 2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (old_suf_terminal : Int) (old_oksuf_terminal : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH6 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH7 : (PrefixResidualState values pre_values okpre_values)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (((suf + ((n + 1) * sizeof(INT64)))) # Int64 |-> (old_suf_terminal))
  ** (int64Array.missing_i_shape suf (n + 1) (0 : Int) (n + 2))
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (((oksuf + ((n + 1) * sizeof(CHAR)))) # Char |-> (old_oksuf_terminal))
  ** (charArray.missing_i_shape oksuf (n + 1) (0 : Int) (n + 2))
|--
  “ ((n + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n + 1)) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (old_suf_terminal : Int) (old_oksuf_terminal : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH6 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH7 : (PrefixResidualState values pre_values okpre_values)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (((suf + ((n + 1) * sizeof(INT64)))) # Int64 |-> (old_suf_terminal))
  ** (int64Array.missing_i_shape suf (n + 1) (0 : Int) (n + 2))
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (((oksuf + ((n + 1) * sizeof(CHAR)))) # Char |-> (old_oksuf_terminal))
  ** (charArray.missing_i_shape oksuf (n + 1) (0 : Int) (n + 2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (old_suf_terminal : Int) (old_oksuf_terminal : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH6 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH7 : (PrefixResidualState values pre_values okpre_values)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (((suf + ((n + 1) * sizeof(INT64)))) # Int64 |-> (old_suf_terminal))
  ** (int64Array.missing_i_shape suf (n + 1) (0 : Int) (n + 2))
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (((oksuf + ((n + 1) * sizeof(CHAR)))) # Char |-> (old_oksuf_terminal))
  ** (charArray.missing_i_shape oksuf (n + 1) (0 : Int) (n + 2))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (old_oksuf_terminal : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH6 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH7 : (PrefixResidualState values pre_values okpre_values)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (((suf + ((n + 1) * sizeof(INT64)))) # Int64 |-> ((0 : Int)))
  ** (int64Array.missing_i_shape suf (n + 1) (0 : Int) (n + 2))
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (((oksuf + ((n + 1) * sizeof(CHAR)))) # Char |-> (old_oksuf_terminal))
  ** (charArray.missing_i_shape oksuf (n + 1) (0 : Int) (n + 2))
|--
  “ ((n + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n + 1)) ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (old_oksuf_terminal : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH6 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH7 : (PrefixResidualState values pre_values okpre_values)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (((suf + ((n + 1) * sizeof(INT64)))) # Int64 |-> ((0 : Int)))
  ** (int64Array.missing_i_shape suf (n + 1) (0 : Int) (n + 2))
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (((oksuf + ((n + 1) * sizeof(CHAR)))) # Char |-> (old_oksuf_terminal))
  ** (charArray.missing_i_shape oksuf (n + 1) (0 : Int) (n + 2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (old_oksuf_terminal : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH6 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH7 : (PrefixResidualState values pre_values okpre_values)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (((suf + ((n + 1) * sizeof(INT64)))) # Int64 |-> ((0 : Int)))
  ** (int64Array.missing_i_shape suf (n + 1) (0 : Int) (n + 2))
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (((oksuf + ((n + 1) * sizeof(CHAR)))) # Char |-> (old_oksuf_terminal))
  ** (charArray.missing_i_shape oksuf (n + 1) (0 : Int) (n + 2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH8 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (suf_values)) = ((n + 1) - i))) (PreH10 : (((@Zlength Int) (oksuf_values)) = ((n + 1) - i))) (PreH11 : (PrefixResidualState values pre_values okpre_values)) (PreH12 : (SuffixResidualState values (i + 1) suf_values oksuf_values)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH14 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q)))))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg_shape suf (0 : Int) (i + 1))
  ** (int64Array.seg suf (i + 1) (n + 2) suf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (charArray.seg_shape oksuf (0 : Int) (i + 1))
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (suf_prefix : (List Int)) (oksuf_prefix : (List Int)) (i : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH8 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (suf_values)) = ((n + 1) - i))) (PreH10 : (((@Zlength Int) (oksuf_values)) = ((n + 1) - i))) (PreH11 : (((@Zlength Int) (suf_prefix)) = (i + 1))) (PreH12 : (((@Zlength Int) (oksuf_prefix)) = (i + 1))) (PreH13 : (PrefixResidualState values pre_values okpre_values)) (PreH14 : (SuffixResidualState values (i + 1) suf_values oksuf_values)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH16 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q)))))) ,
  (int64Array.seg suf (i + 1) (n + 2) suf_values)
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg suf (0 : Int) (i + 1) suf_prefix)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (charArray.seg oksuf (0 : Int) (i + 1) oksuf_prefix)
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values)
|--
  “ (((Znth i ((0 : Int) :: values) (0 : Int)) - (Znth ((i + 1) - (i + 1)) suf_values (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth i ((0 : Int) :: values) (0 : Int)) - (Znth ((i + 1) - (i + 1)) suf_values (0 : Int)))) ”
) ∨
(
forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (suf_prefix : (List Int)) (oksuf_prefix : (List Int)) (i : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH8 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (suf_values)) = ((n + 1) - i))) (PreH10 : (((@Zlength Int) (oksuf_values)) = ((n + 1) - i))) (PreH11 : (((@Zlength Int) (suf_prefix)) = (i + 1))) (PreH12 : (((@Zlength Int) (oksuf_prefix)) = (i + 1))) (PreH13 : (PrefixResidualState values pre_values okpre_values)) (PreH14 : (SuffixResidualState values (i + 1) suf_values oksuf_values)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH16 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q)))))) ,
  (int64Array.seg suf (i + 1) (n + 2) suf_values)
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg suf (0 : Int) (i + 1) suf_prefix)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (charArray.seg oksuf (0 : Int) (i + 1) oksuf_prefix)
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values)
|--
  “ (((Znth i ((0 : Int) :: values) (0 : Int)) - (Znth ((i + 1) - (i + 1)) suf_values (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth i ((0 : Int) :: values) (0 : Int)) - (Znth ((i + 1) - (i + 1)) suf_values (0 : Int)))) ”
)

noncomputable def solver_safety_wit_25_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (suf_prefix : (List Int)) (oksuf_prefix : (List Int)) (i : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH8 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (suf_values)) = ((n + 1) - i))) (PreH10 : (((@Zlength Int) (oksuf_values)) = ((n + 1) - i))) (PreH11 : (((@Zlength Int) (suf_prefix)) = (i + 1))) (PreH12 : (((@Zlength Int) (oksuf_prefix)) = (i + 1))) (PreH13 : (PrefixResidualState values pre_values okpre_values)) (PreH14 : (SuffixResidualState values (i + 1) suf_values oksuf_values)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH16 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q)))))) ,
  (int64Array.seg suf (i + 1) (n + 2) suf_values)
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg suf (0 : Int) (i + 1) suf_prefix)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (charArray.seg oksuf (0 : Int) (i + 1) oksuf_prefix)
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values)
|--
  “ (((Znth i ((0 : Int) :: values) (0 : Int)) - (Znth ((i + 1) - (i + 1)) suf_values (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_25_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (suf_prefix : (List Int)) (oksuf_prefix : (List Int)) (i : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH8 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (suf_values)) = ((n + 1) - i))) (PreH10 : (((@Zlength Int) (oksuf_values)) = ((n + 1) - i))) (PreH11 : (((@Zlength Int) (suf_prefix)) = (i + 1))) (PreH12 : (((@Zlength Int) (oksuf_prefix)) = (i + 1))) (PreH13 : (PrefixResidualState values pre_values okpre_values)) (PreH14 : (SuffixResidualState values (i + 1) suf_values oksuf_values)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH16 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q)))))) ,
  (int64Array.seg suf (i + 1) (n + 2) suf_values)
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg suf (0 : Int) (i + 1) suf_prefix)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (charArray.seg oksuf (0 : Int) (i + 1) oksuf_prefix)
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values)
|--
  “ ((-9223372036854775808) <= ((Znth i ((0 : Int) :: values) (0 : Int)) - (Znth ((i + 1) - (i + 1)) suf_values (0 : Int)))) ”

noncomputable def solver_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (suf_prefix : (List Int)) (oksuf_prefix : (List Int)) (i : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH8 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (suf_values)) = ((n + 1) - i))) (PreH10 : (((@Zlength Int) (oksuf_values)) = ((n + 1) - i))) (PreH11 : (((@Zlength Int) (suf_prefix)) = (i + 1))) (PreH12 : (((@Zlength Int) (oksuf_prefix)) = (i + 1))) (PreH13 : (PrefixResidualState values pre_values okpre_values)) (PreH14 : (SuffixResidualState values (i + 1) suf_values oksuf_values)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH16 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q)))))) ,
  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg suf (0 : Int) (i + 1) suf_prefix)
  ** (int64Array.seg suf (i + 1) (n + 2) suf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (charArray.seg oksuf (0 : Int) (i + 1) oksuf_prefix)
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (suf_prefix : (List Int)) (oksuf_prefix : (List Int)) (i : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH8 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (suf_values)) = ((n + 1) - i))) (PreH10 : (((@Zlength Int) (oksuf_values)) = ((n + 1) - i))) (PreH11 : (((@Zlength Int) (suf_prefix)) = (i + 1))) (PreH12 : (((@Zlength Int) (oksuf_prefix)) = (i + 1))) (PreH13 : (PrefixResidualState values pre_values okpre_values)) (PreH14 : (SuffixResidualState values (i + 1) suf_values oksuf_values)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH16 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q)))))) ,
  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg suf (0 : Int) (i + 1) suf_prefix)
  ** (int64Array.seg suf (i + 1) (n + 2) suf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (charArray.seg oksuf (0 : Int) (i + 1) oksuf_prefix)
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (suf_leading : (List Int)) (oksuf_prefix : (List Int)) (new_suf_i : Int) (i : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH8 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (suf_values)) = ((n + 1) - i))) (PreH10 : (((@Zlength Int) (oksuf_values)) = ((n + 1) - i))) (PreH11 : (((@Zlength Int) (suf_leading)) = i)) (PreH12 : (((@Zlength Int) (oksuf_prefix)) = (i + 1))) (PreH13 : (PrefixResidualState values pre_values okpre_values)) (PreH14 : (SuffixResidualState values (i + 1) suf_values oksuf_values)) (PreH15 : (new_suf_i = ((Znth (i - 1) values (0 : Int)) - (Znth (0 : Int) suf_values (0 : Int))))) (PreH16 : (((-1000000000) * ((n - i) + 1)) <= new_suf_i)) (PreH17 : (new_suf_i <= (1000000000 * ((n - i) + 1)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH19 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q)))))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg suf (0 : Int) i suf_leading)
  ** (((suf + (i * sizeof(INT64)))) # Int64 |-> (new_suf_i))
  ** (int64Array.seg suf (i + 1) (n + 2) suf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (charArray.seg oksuf (0 : Int) (i + 1) oksuf_prefix)
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (suf_leading : (List Int)) (oksuf_prefix : (List Int)) (new_suf_i : Int) (i : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH8 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (suf_values)) = ((n + 1) - i))) (PreH10 : (((@Zlength Int) (oksuf_values)) = ((n + 1) - i))) (PreH11 : (((@Zlength Int) (suf_leading)) = i)) (PreH12 : (((@Zlength Int) (oksuf_prefix)) = (i + 1))) (PreH13 : (PrefixResidualState values pre_values okpre_values)) (PreH14 : (SuffixResidualState values (i + 1) suf_values oksuf_values)) (PreH15 : (new_suf_i = ((Znth (i - 1) values (0 : Int)) - (Znth (0 : Int) suf_values (0 : Int))))) (PreH16 : (((-1000000000) * ((n - i) + 1)) <= new_suf_i)) (PreH17 : (new_suf_i <= (1000000000 * ((n - i) + 1)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH19 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q)))))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg suf (0 : Int) i suf_leading)
  ** (((suf + (i * sizeof(INT64)))) # Int64 |-> (new_suf_i))
  ** (int64Array.seg suf (i + 1) (n + 2) suf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (charArray.seg oksuf (0 : Int) (i + 1) oksuf_prefix)
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (suf_leading : (List Int)) (oksuf_prefix : (List Int)) (new_suf_i : Int) (i : Int) ,
forall (PreH1 : ((Znth ((i + 1) - (i + 1)) oksuf_values (0 : Int)) ≠ (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH10 : (((@Zlength Int) (suf_values)) = ((n + 1) - i))) (PreH11 : (((@Zlength Int) (oksuf_values)) = ((n + 1) - i))) (PreH12 : (((@Zlength Int) (suf_leading)) = i)) (PreH13 : (((@Zlength Int) (oksuf_prefix)) = (i + 1))) (PreH14 : (PrefixResidualState values pre_values okpre_values)) (PreH15 : (SuffixResidualState values (i + 1) suf_values oksuf_values)) (PreH16 : (new_suf_i = ((Znth (i - 1) values (0 : Int)) - (Znth (0 : Int) suf_values (0 : Int))))) (PreH17 : (((-1000000000) * ((n - i) + 1)) <= new_suf_i)) (PreH18 : (new_suf_i <= (1000000000 * ((n - i) + 1)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH20 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q)))))) ,
  (int64Array.seg suf (0 : Int) (i + 1) (suf_leading ++ (new_suf_i :: (@List.nil Int))))
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg suf (i + 1) (n + 2) suf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (charArray.seg oksuf (0 : Int) (i + 1) oksuf_prefix)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (suf_leading : (List Int)) (oksuf_leading : (List Int)) (new_suf_i : Int) (new_oksuf_i : Int) (i : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH8 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (suf_values)) = ((n + 1) - i))) (PreH10 : (((@Zlength Int) (oksuf_values)) = ((n + 1) - i))) (PreH11 : (((@Zlength Int) (suf_leading)) = i)) (PreH12 : (((@Zlength Int) (oksuf_leading)) = i)) (PreH13 : (PrefixResidualState values pre_values okpre_values)) (PreH14 : (SuffixResidualState values (i + 1) suf_values oksuf_values)) (PreH15 : (new_suf_i = ((Znth (i - 1) values (0 : Int)) - (Znth (0 : Int) suf_values (0 : Int))))) (PreH16 : (new_oksuf_i = (0 : Int))) (PreH17 : ((new_oksuf_i = 1) -> (((Znth (0 : Int) oksuf_values (0 : Int)) = 1) ∧ ((0 : Int) <= new_suf_i)))) (PreH18 : ((((Znth (0 : Int) oksuf_values (0 : Int)) = 1) ∧ ((0 : Int) <= new_suf_i)) -> (new_oksuf_i = 1))) (PreH19 : (((-1000000000) * ((n - i) + 1)) <= new_suf_i)) (PreH20 : (new_suf_i <= (1000000000 * ((n - i) + 1)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH22 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q)))))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg suf (0 : Int) i suf_leading)
  ** (((suf + (i * sizeof(INT64)))) # Int64 |-> (new_suf_i))
  ** (int64Array.seg suf (i + 1) (n + 2) suf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (charArray.seg oksuf (0 : Int) i oksuf_leading)
  ** (((oksuf + (i * sizeof(CHAR)))) # Char |-> (new_oksuf_i))
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (suf_leading : (List Int)) (oksuf_leading : (List Int)) (new_suf_i : Int) (new_oksuf_i : Int) (i : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH8 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (suf_values)) = ((n + 1) - i))) (PreH10 : (((@Zlength Int) (oksuf_values)) = ((n + 1) - i))) (PreH11 : (((@Zlength Int) (suf_leading)) = i)) (PreH12 : (((@Zlength Int) (oksuf_leading)) = i)) (PreH13 : (PrefixResidualState values pre_values okpre_values)) (PreH14 : (SuffixResidualState values (i + 1) suf_values oksuf_values)) (PreH15 : (new_suf_i = ((Znth (i - 1) values (0 : Int)) - (Znth (0 : Int) suf_values (0 : Int))))) (PreH16 : (new_oksuf_i = (0 : Int))) (PreH17 : ((new_oksuf_i = 1) -> (((Znth (0 : Int) oksuf_values (0 : Int)) = 1) ∧ ((0 : Int) <= new_suf_i)))) (PreH18 : ((((Znth (0 : Int) oksuf_values (0 : Int)) = 1) ∧ ((0 : Int) <= new_suf_i)) -> (new_oksuf_i = 1))) (PreH19 : (((-1000000000) * ((n - i) + 1)) <= new_suf_i)) (PreH20 : (new_suf_i <= (1000000000 * ((n - i) + 1)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH22 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q)))))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg suf (0 : Int) i suf_leading)
  ** (((suf + (i * sizeof(INT64)))) # Int64 |-> (new_suf_i))
  ** (int64Array.seg suf (i + 1) (n + 2) suf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (charArray.seg oksuf (0 : Int) i oksuf_leading)
  ** (((oksuf + (i * sizeof(CHAR)))) # Char |-> (new_oksuf_i))
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (suf_leading : (List Int)) (oksuf_leading : (List Int)) (new_suf_i : Int) (new_oksuf_i : Int) (i : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH8 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (suf_values)) = ((n + 1) - i))) (PreH10 : (((@Zlength Int) (oksuf_values)) = ((n + 1) - i))) (PreH11 : (((@Zlength Int) (suf_leading)) = i)) (PreH12 : (((@Zlength Int) (oksuf_leading)) = i)) (PreH13 : (PrefixResidualState values pre_values okpre_values)) (PreH14 : (SuffixResidualState values (i + 1) suf_values oksuf_values)) (PreH15 : (new_suf_i = ((Znth (i - 1) values (0 : Int)) - (Znth (0 : Int) suf_values (0 : Int))))) (PreH16 : (new_oksuf_i = 1)) (PreH17 : ((new_oksuf_i = 1) -> (((Znth (0 : Int) oksuf_values (0 : Int)) = 1) ∧ ((0 : Int) <= new_suf_i)))) (PreH18 : ((((Znth (0 : Int) oksuf_values (0 : Int)) = 1) ∧ ((0 : Int) <= new_suf_i)) -> (new_oksuf_i = 1))) (PreH19 : (((-1000000000) * ((n - i) + 1)) <= new_suf_i)) (PreH20 : (new_suf_i <= (1000000000 * ((n - i) + 1)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH22 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q)))))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg suf (0 : Int) i suf_leading)
  ** (((suf + (i * sizeof(INT64)))) # Int64 |-> (new_suf_i))
  ** (int64Array.seg suf (i + 1) (n + 2) suf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (charArray.seg oksuf (0 : Int) i oksuf_leading)
  ** (((oksuf + (i * sizeof(CHAR)))) # Char |-> (new_oksuf_i))
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (suf_leading : (List Int)) (oksuf_leading : (List Int)) (new_suf_i : Int) (new_oksuf_i : Int) (i : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH8 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (suf_values)) = ((n + 1) - i))) (PreH10 : (((@Zlength Int) (oksuf_values)) = ((n + 1) - i))) (PreH11 : (((@Zlength Int) (suf_leading)) = i)) (PreH12 : (((@Zlength Int) (oksuf_leading)) = i)) (PreH13 : (PrefixResidualState values pre_values okpre_values)) (PreH14 : (SuffixResidualState values (i + 1) suf_values oksuf_values)) (PreH15 : (new_suf_i = ((Znth (i - 1) values (0 : Int)) - (Znth (0 : Int) suf_values (0 : Int))))) (PreH16 : (new_oksuf_i = 1)) (PreH17 : ((new_oksuf_i = 1) -> (((Znth (0 : Int) oksuf_values (0 : Int)) = 1) ∧ ((0 : Int) <= new_suf_i)))) (PreH18 : ((((Znth (0 : Int) oksuf_values (0 : Int)) = 1) ∧ ((0 : Int) <= new_suf_i)) -> (new_oksuf_i = 1))) (PreH19 : (((-1000000000) * ((n - i) + 1)) <= new_suf_i)) (PreH20 : (new_suf_i <= (1000000000 * ((n - i) + 1)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH22 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q)))))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg suf (0 : Int) i suf_leading)
  ** (((suf + (i * sizeof(INT64)))) # Int64 |-> (new_suf_i))
  ** (int64Array.seg suf (i + 1) (n + 2) suf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (charArray.seg oksuf (0 : Int) i oksuf_leading)
  ** (((oksuf + (i * sizeof(CHAR)))) # Char |-> (new_oksuf_i))
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth n okpre_values (0 : Int)) ≠ (0 : Int))) (PreH2 : (i < 1)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH10 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH11 : (((@Zlength Int) (suf_values)) = ((n + 1) - i))) (PreH12 : (((@Zlength Int) (oksuf_values)) = ((n + 1) - i))) (PreH13 : (PrefixResidualState values pre_values okpre_values)) (PreH14 : (SuffixResidualState values (i + 1) suf_values oksuf_values)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH16 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q)))))) ,
  (int64Array.full pre (n + 1) pre_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.seg_shape suf (0 : Int) (i + 1))
  ** (int64Array.seg suf (i + 1) (n + 2) suf_values)
  ** (charArray.seg_shape oksuf (0 : Int) (i + 1))
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth n pre_values (0 : Int)) = (0 : Int))) (PreH2 : ((Znth n okpre_values (0 : Int)) ≠ (0 : Int))) (PreH3 : (i < 1)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH11 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH12 : (((@Zlength Int) (suf_values)) = ((n + 1) - i))) (PreH13 : (((@Zlength Int) (oksuf_values)) = ((n + 1) - i))) (PreH14 : (PrefixResidualState values pre_values okpre_values)) (PreH15 : (SuffixResidualState values (i + 1) suf_values oksuf_values)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH17 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q)))))) ,
  (int64Array.full pre (n + 1) pre_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.seg_shape suf (0 : Int) (i + 1))
  ** (int64Array.seg suf (i + 1) (n + 2) suf_values)
  ** (charArray.seg_shape oksuf (0 : Int) (i + 1))
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth n okpre_values (0 : Int)) = (0 : Int))) (PreH2 : (i < 1)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH10 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH11 : (((@Zlength Int) (suf_values)) = ((n + 1) - i))) (PreH12 : (((@Zlength Int) (oksuf_values)) = ((n + 1) - i))) (PreH13 : (PrefixResidualState values pre_values okpre_values)) (PreH14 : (SuffixResidualState values (i + 1) suf_values oksuf_values)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH16 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q)))))) ,
  ((( &( "i" ) )) # Int |->_)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg_shape suf (0 : Int) (i + 1))
  ** (int64Array.seg suf (i + 1) (n + 2) suf_values)
  ** (charArray.seg_shape oksuf (0 : Int) (i + 1))
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth n pre_values (0 : Int)) ≠ (0 : Int))) (PreH2 : ((Znth n okpre_values (0 : Int)) ≠ (0 : Int))) (PreH3 : (i < 1)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH11 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH12 : (((@Zlength Int) (suf_values)) = ((n + 1) - i))) (PreH13 : (((@Zlength Int) (oksuf_values)) = ((n + 1) - i))) (PreH14 : (PrefixResidualState values pre_values okpre_values)) (PreH15 : (SuffixResidualState values (i + 1) suf_values oksuf_values)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH17 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q)))))) ,
  ((( &( "i" ) )) # Int |->_)
  ** (int64Array.full pre (n + 1) pre_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.seg_shape suf (0 : Int) (i + 1))
  ** (int64Array.seg suf (i + 1) (n + 2) suf_values)
  ** (charArray.seg_shape oksuf (0 : Int) (i + 1))
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH10 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH11 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH12 : (PrefixResidualState values pre_values okpre_values)) (PreH13 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH14 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH16 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (int64Array.seg suf 1 (n + 2) suf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH10 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH11 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH12 : (PrefixResidualState values pre_values okpre_values)) (PreH13 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH14 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH16 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (int64Array.seg suf 1 (n + 2) suf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_41 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (i - 1) okpre_values (0 : Int)) ≠ (0 : Int))) (PreH2 : (i < n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH10 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH11 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH12 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH13 : (PrefixResidualState values pre_values okpre_values)) (PreH14 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH15 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH17 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  (charArray.full okpre (n + 1) okpre_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (int64Array.seg suf 1 (n + 2) suf_values)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values)
|--
  “ ((i + 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 2)) ”

noncomputable def solver_safety_wit_42 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (i - 1) okpre_values (0 : Int)) ≠ (0 : Int))) (PreH2 : (i < n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH10 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH11 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH12 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH13 : (PrefixResidualState values pre_values okpre_values)) (PreH14 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH15 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH17 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  (charArray.full okpre (n + 1) okpre_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (int64Array.seg suf 1 (n + 2) suf_values)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_43 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth ((i + 2) - 1) oksuf_values (0 : Int)) ≠ (0 : Int))) (PreH2 : ((Znth (i - 1) okpre_values (0 : Int)) ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH11 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH12 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH13 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH14 : (PrefixResidualState values pre_values okpre_values)) (PreH15 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH16 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH18 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** ((( &( "x" ) )) # Int64 |->_)
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (int64Array.seg suf 1 (n + 2) suf_values)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
|--
  “ (((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int)))) ”
) ∨
(
forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth ((i + 2) - 1) oksuf_values (0 : Int)) ≠ (0 : Int))) (PreH2 : ((Znth (i - 1) okpre_values (0 : Int)) ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH11 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH12 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH13 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH14 : (PrefixResidualState values pre_values okpre_values)) (PreH15 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH16 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH18 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** ((( &( "x" ) )) # Int64 |->_)
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (int64Array.seg suf 1 (n + 2) suf_values)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
|--
  “ (((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int)))) ”
)

noncomputable def solver_safety_wit_43_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth ((i + 2) - 1) oksuf_values (0 : Int)) ≠ (0 : Int))) (PreH2 : ((Znth (i - 1) okpre_values (0 : Int)) ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH11 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH12 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH13 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH14 : (PrefixResidualState values pre_values okpre_values)) (PreH15 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH16 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH18 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** ((( &( "x" ) )) # Int64 |->_)
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (int64Array.seg suf 1 (n + 2) suf_values)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
|--
  “ (((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_43_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth ((i + 2) - 1) oksuf_values (0 : Int)) ≠ (0 : Int))) (PreH2 : ((Znth (i - 1) okpre_values (0 : Int)) ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH11 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH12 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH13 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH14 : (PrefixResidualState values pre_values okpre_values)) (PreH15 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH16 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH18 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** ((( &( "x" ) )) # Int64 |->_)
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (int64Array.seg suf 1 (n + 2) suf_values)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
|--
  “ ((-9223372036854775808) <= ((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int)))) ”

noncomputable def solver_safety_wit_44 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth ((i + 2) - 1) oksuf_values (0 : Int)) ≠ (0 : Int))) (PreH2 : ((Znth (i - 1) okpre_values (0 : Int)) ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH11 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH12 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH13 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH14 : (PrefixResidualState values pre_values okpre_values)) (PreH15 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH16 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH18 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** ((( &( "x" ) )) # Int64 |->_)
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (int64Array.seg suf 1 (n + 2) suf_values)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_45 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth ((i + 2) - 1) oksuf_values (0 : Int)) ≠ (0 : Int))) (PreH2 : ((Znth (i - 1) okpre_values (0 : Int)) ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH11 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH12 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH13 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH14 : (PrefixResidualState values pre_values okpre_values)) (PreH15 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH16 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH18 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  ((( &( "x" ) )) # Int64 |->_)
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (int64Array.seg suf 1 (n + 2) suf_values)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_46 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth ((i + 2) - 1) oksuf_values (0 : Int)) ≠ (0 : Int))) (PreH2 : ((Znth (i - 1) okpre_values (0 : Int)) ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH11 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH12 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH13 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH14 : (PrefixResidualState values pre_values okpre_values)) (PreH15 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH16 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH18 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  ((( &( "x" ) )) # Int64 |->_)
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (int64Array.seg suf 1 (n + 2) suf_values)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_47 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth ((i + 2) - 1) oksuf_values (0 : Int)) ≠ (0 : Int))) (PreH2 : ((Znth (i - 1) okpre_values (0 : Int)) ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH11 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH12 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH13 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH14 : (PrefixResidualState values pre_values okpre_values)) (PreH15 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH16 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH18 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** ((( &( "x" ) )) # Int64 |->_)
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (int64Array.seg suf 1 (n + 2) suf_values)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_48 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth ((i + 2) - 1) oksuf_values (0 : Int)) ≠ (0 : Int))) (PreH2 : ((Znth (i - 1) okpre_values (0 : Int)) ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH11 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH12 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH13 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH14 : (PrefixResidualState values pre_values okpre_values)) (PreH15 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH16 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH18 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** ((( &( "x" ) )) # Int64 |-> (((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int)))))
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (int64Array.seg suf 1 (n + 2) suf_values)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_49 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : (((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int))) >= (0 : Int))) (PreH2 : ((Znth ((i + 2) - 1) oksuf_values (0 : Int)) ≠ (0 : Int))) (PreH3 : ((Znth (i - 1) okpre_values (0 : Int)) ≠ (0 : Int))) (PreH4 : (i < n)) (PreH5 : (2 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : (1 <= i)) (PreH10 : (i <= n)) (PreH11 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH12 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH13 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH14 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH15 : (PrefixResidualState values pre_values okpre_values)) (PreH16 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH17 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH19 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** ((( &( "y" ) )) # Int64 |->_)
  ** (int64Array.full pre (n + 1) pre_values)
  ** ((( &( "x" ) )) # Int64 |-> (((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int)))))
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (int64Array.seg suf 1 (n + 2) suf_values)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
|--
  “ (((Znth i ((0 : Int) :: values) (0 : Int)) - ((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int)))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth i ((0 : Int) :: values) (0 : Int)) - ((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int))))) ”
) ∨
(
forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : (((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int))) >= (0 : Int))) (PreH2 : ((Znth ((i + 2) - 1) oksuf_values (0 : Int)) ≠ (0 : Int))) (PreH3 : ((Znth (i - 1) okpre_values (0 : Int)) ≠ (0 : Int))) (PreH4 : (i < n)) (PreH5 : (2 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : (1 <= i)) (PreH10 : (i <= n)) (PreH11 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH12 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH13 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH14 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH15 : (PrefixResidualState values pre_values okpre_values)) (PreH16 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH17 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH19 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** ((( &( "y" ) )) # Int64 |->_)
  ** (int64Array.full pre (n + 1) pre_values)
  ** ((( &( "x" ) )) # Int64 |-> (((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int)))))
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (int64Array.seg suf 1 (n + 2) suf_values)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
|--
  “ (((Znth i ((0 : Int) :: values) (0 : Int)) - ((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int)))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth i ((0 : Int) :: values) (0 : Int)) - ((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int))))) ”
)

noncomputable def solver_safety_wit_49_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : (((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int))) >= (0 : Int))) (PreH2 : ((Znth ((i + 2) - 1) oksuf_values (0 : Int)) ≠ (0 : Int))) (PreH3 : ((Znth (i - 1) okpre_values (0 : Int)) ≠ (0 : Int))) (PreH4 : (i < n)) (PreH5 : (2 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : (1 <= i)) (PreH10 : (i <= n)) (PreH11 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH12 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH13 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH14 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH15 : (PrefixResidualState values pre_values okpre_values)) (PreH16 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH17 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH19 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** ((( &( "y" ) )) # Int64 |->_)
  ** (int64Array.full pre (n + 1) pre_values)
  ** ((( &( "x" ) )) # Int64 |-> (((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int)))))
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (int64Array.seg suf 1 (n + 2) suf_values)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
|--
  “ (((Znth i ((0 : Int) :: values) (0 : Int)) - ((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int)))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_49_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : (((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int))) >= (0 : Int))) (PreH2 : ((Znth ((i + 2) - 1) oksuf_values (0 : Int)) ≠ (0 : Int))) (PreH3 : ((Znth (i - 1) okpre_values (0 : Int)) ≠ (0 : Int))) (PreH4 : (i < n)) (PreH5 : (2 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : (1 <= i)) (PreH10 : (i <= n)) (PreH11 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH12 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH13 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH14 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH15 : (PrefixResidualState values pre_values okpre_values)) (PreH16 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH17 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH19 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** ((( &( "y" ) )) # Int64 |->_)
  ** (int64Array.full pre (n + 1) pre_values)
  ** ((( &( "x" ) )) # Int64 |-> (((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int)))))
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (int64Array.seg suf 1 (n + 2) suf_values)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
|--
  “ ((-9223372036854775808) <= ((Znth i ((0 : Int) :: values) (0 : Int)) - ((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int))))) ”

noncomputable def solver_safety_wit_50 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : (((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int))) >= (0 : Int))) (PreH2 : ((Znth ((i + 2) - 1) oksuf_values (0 : Int)) ≠ (0 : Int))) (PreH3 : ((Znth (i - 1) okpre_values (0 : Int)) ≠ (0 : Int))) (PreH4 : (i < n)) (PreH5 : (2 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : (1 <= i)) (PreH10 : (i <= n)) (PreH11 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH12 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH13 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH14 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH15 : (PrefixResidualState values pre_values okpre_values)) (PreH16 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH17 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH19 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** ((( &( "y" ) )) # Int64 |-> (((Znth i ((0 : Int) :: values) (0 : Int)) - ((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int))))))
  ** (int64Array.full pre (n + 1) pre_values)
  ** ((( &( "x" ) )) # Int64 |-> (((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int)))))
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (int64Array.seg suf 1 (n + 2) suf_values)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_51 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : (((Znth i ((0 : Int) :: values) (0 : Int)) - ((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int)))) >= (0 : Int))) (PreH2 : (((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int))) >= (0 : Int))) (PreH3 : ((Znth ((i + 2) - 1) oksuf_values (0 : Int)) ≠ (0 : Int))) (PreH4 : ((Znth (i - 1) okpre_values (0 : Int)) ≠ (0 : Int))) (PreH5 : (i < n)) (PreH6 : (2 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH13 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH14 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH15 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH16 : (PrefixResidualState values pre_values okpre_values)) (PreH17 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH18 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH20 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** ((( &( "y" ) )) # Int64 |-> (((Znth i ((0 : Int) :: values) (0 : Int)) - ((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int))))))
  ** (int64Array.full pre (n + 1) pre_values)
  ** ((( &( "x" ) )) # Int64 |-> (((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int)))))
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (int64Array.seg suf 1 (n + 2) suf_values)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
|--
  “ ((i + 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 2)) ”

noncomputable def solver_safety_wit_52 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : (((Znth i ((0 : Int) :: values) (0 : Int)) - ((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int)))) >= (0 : Int))) (PreH2 : (((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int))) >= (0 : Int))) (PreH3 : ((Znth ((i + 2) - 1) oksuf_values (0 : Int)) ≠ (0 : Int))) (PreH4 : ((Znth (i - 1) okpre_values (0 : Int)) ≠ (0 : Int))) (PreH5 : (i < n)) (PreH6 : (2 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH13 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH14 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH15 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH16 : (PrefixResidualState values pre_values okpre_values)) (PreH17 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH18 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH20 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** ((( &( "y" ) )) # Int64 |-> (((Znth i ((0 : Int) :: values) (0 : Int)) - ((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int))))))
  ** (int64Array.full pre (n + 1) pre_values)
  ** ((( &( "x" ) )) # Int64 |-> (((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int)))))
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (int64Array.seg suf 1 (n + 2) suf_values)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_53 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : (((Znth i ((0 : Int) :: values) (0 : Int)) - ((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int)))) = (Znth ((i + 2) - 1) suf_values (0 : Int)))) (PreH2 : (((Znth i ((0 : Int) :: values) (0 : Int)) - ((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int)))) >= (0 : Int))) (PreH3 : (((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int))) >= (0 : Int))) (PreH4 : ((Znth ((i + 2) - 1) oksuf_values (0 : Int)) ≠ (0 : Int))) (PreH5 : ((Znth (i - 1) okpre_values (0 : Int)) ≠ (0 : Int))) (PreH6 : (i < n)) (PreH7 : (2 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH14 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH15 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH16 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH17 : (PrefixResidualState values pre_values okpre_values)) (PreH18 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH19 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH21 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  (int64Array.seg suf 1 (n + 2) suf_values)
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** ((( &( "y" ) )) # Int64 |-> (((Znth i ((0 : Int) :: values) (0 : Int)) - ((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int))))))
  ** (int64Array.full pre (n + 1) pre_values)
  ** ((( &( "x" ) )) # Int64 |-> (((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int)))))
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_54 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : (((Znth i ((0 : Int) :: values) (0 : Int)) - ((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int)))) ≠ (Znth ((i + 2) - 1) suf_values (0 : Int)))) (PreH2 : (((Znth i ((0 : Int) :: values) (0 : Int)) - ((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int)))) >= (0 : Int))) (PreH3 : (((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int))) >= (0 : Int))) (PreH4 : ((Znth ((i + 2) - 1) oksuf_values (0 : Int)) ≠ (0 : Int))) (PreH5 : ((Znth (i - 1) okpre_values (0 : Int)) ≠ (0 : Int))) (PreH6 : (i < n)) (PreH7 : (2 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH14 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH15 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH16 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH17 : (PrefixResidualState values pre_values okpre_values)) (PreH18 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH19 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH21 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  (int64Array.seg suf 1 (n + 2) suf_values)
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_55 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : (((Znth i ((0 : Int) :: values) (0 : Int)) - ((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int)))) ≠ (Znth ((i + 2) - 1) suf_values (0 : Int)))) (PreH2 : (((Znth i ((0 : Int) :: values) (0 : Int)) - ((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int)))) >= (0 : Int))) (PreH3 : (((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int))) >= (0 : Int))) (PreH4 : ((Znth ((i + 2) - 1) oksuf_values (0 : Int)) ≠ (0 : Int))) (PreH5 : ((Znth (i - 1) okpre_values (0 : Int)) ≠ (0 : Int))) (PreH6 : (i < n)) (PreH7 : (2 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH14 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH15 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH16 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH17 : (PrefixResidualState values pre_values okpre_values)) (PreH18 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH19 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH21 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  (int64Array.seg suf 1 (n + 2) suf_values)
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_56 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (i - 1) okpre_values (0 : Int)) = (0 : Int))) (PreH2 : (i < n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH10 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH11 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH12 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH13 : (PrefixResidualState values pre_values okpre_values)) (PreH14 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH15 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH17 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  (charArray.full okpre (n + 1) okpre_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (int64Array.seg suf 1 (n + 2) suf_values)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_57 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (i - 1) okpre_values (0 : Int)) = (0 : Int))) (PreH2 : (i < n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH10 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH11 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH12 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH13 : (PrefixResidualState values pre_values okpre_values)) (PreH14 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH15 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH17 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  (charArray.full okpre (n + 1) okpre_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (int64Array.seg suf 1 (n + 2) suf_values)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_58 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth ((i + 2) - 1) oksuf_values (0 : Int)) = (0 : Int))) (PreH2 : ((Znth (i - 1) okpre_values (0 : Int)) ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH11 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH12 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH13 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH14 : (PrefixResidualState values pre_values okpre_values)) (PreH15 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH16 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH18 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  (charArray.seg oksuf 1 (n + 2) oksuf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (int64Array.seg suf 1 (n + 2) suf_values)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_59 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth ((i + 2) - 1) oksuf_values (0 : Int)) = (0 : Int))) (PreH2 : ((Znth (i - 1) okpre_values (0 : Int)) ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH11 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH12 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH13 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH14 : (PrefixResidualState values pre_values okpre_values)) (PreH15 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH16 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH18 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  (charArray.seg oksuf 1 (n + 2) oksuf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (int64Array.seg suf 1 (n + 2) suf_values)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_60 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : (((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int))) < (0 : Int))) (PreH2 : ((Znth ((i + 2) - 1) oksuf_values (0 : Int)) ≠ (0 : Int))) (PreH3 : ((Znth (i - 1) okpre_values (0 : Int)) ≠ (0 : Int))) (PreH4 : (i < n)) (PreH5 : (2 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : (1 <= i)) (PreH10 : (i <= n)) (PreH11 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH12 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH13 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH14 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH15 : (PrefixResidualState values pre_values okpre_values)) (PreH16 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH17 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH19 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (int64Array.seg suf 1 (n + 2) suf_values)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_61 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : (((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int))) < (0 : Int))) (PreH2 : ((Znth ((i + 2) - 1) oksuf_values (0 : Int)) ≠ (0 : Int))) (PreH3 : ((Znth (i - 1) okpre_values (0 : Int)) ≠ (0 : Int))) (PreH4 : (i < n)) (PreH5 : (2 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : (1 <= i)) (PreH10 : (i <= n)) (PreH11 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH12 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH13 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH14 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH15 : (PrefixResidualState values pre_values okpre_values)) (PreH16 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH17 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH19 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (int64Array.seg suf 1 (n + 2) suf_values)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_62 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : (((Znth i ((0 : Int) :: values) (0 : Int)) - ((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int)))) < (0 : Int))) (PreH2 : (((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int))) >= (0 : Int))) (PreH3 : ((Znth ((i + 2) - 1) oksuf_values (0 : Int)) ≠ (0 : Int))) (PreH4 : ((Znth (i - 1) okpre_values (0 : Int)) ≠ (0 : Int))) (PreH5 : (i < n)) (PreH6 : (2 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH13 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH14 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH15 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH16 : (PrefixResidualState values pre_values okpre_values)) (PreH17 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH18 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH20 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (int64Array.seg suf 1 (n + 2) suf_values)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_63 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : (((Znth i ((0 : Int) :: values) (0 : Int)) - ((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int)))) < (0 : Int))) (PreH2 : (((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int))) >= (0 : Int))) (PreH3 : ((Znth ((i + 2) - 1) oksuf_values (0 : Int)) ≠ (0 : Int))) (PreH4 : ((Znth (i - 1) okpre_values (0 : Int)) ≠ (0 : Int))) (PreH5 : (i < n)) (PreH6 : (2 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH13 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH14 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH15 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH16 : (PrefixResidualState values pre_values okpre_values)) (PreH17 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH18 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH20 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (int64Array.seg suf 1 (n + 2) suf_values)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_64 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH10 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH11 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH12 : (PrefixResidualState values pre_values okpre_values)) (PreH13 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH14 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH16 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "okpre" ) )) # Ptr |-> (okpre))
  ** ((( &( "oksuf" ) )) # Ptr |-> (oksuf))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (int64Array.seg suf 1 (n + 2) suf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH4 : (n = ((@Zlength Int) (values)))) ,
  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full_shape pre (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.full_shape okpre (n + 1))
  ** (charArray.full_shape oksuf (n + 2))
|--
  EX old_pre0 : Int, EX old_okpre0 : Int,
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ”
  &&  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (((pre + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (old_pre0))
  ** (int64Array.missing_i_shape pre (0 : Int) (0 : Int) (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (((okpre + ((0 : Int) * sizeof(CHAR)))) # Char |-> (old_okpre0))
  ** (charArray.missing_i_shape okpre (0 : Int) (0 : Int) (n + 1))
  ** (charArray.full_shape oksuf (n + 2))

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) ,
  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (((pre + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((0 : Int)))
  ** (int64Array.missing_i_shape pre (0 : Int) (0 : Int) (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (((okpre + ((0 : Int) * sizeof(CHAR)))) # Char |-> (1))
  ** (charArray.missing_i_shape okpre (0 : Int) (0 : Int) (n + 1))
  ** (charArray.full_shape oksuf (n + 2))
|--
  EX pre_values : (List Int), EX okpre_values : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (n + 1)) ” &&
  “ (((@Zlength Int) (pre_values)) = 1) ” &&
  “ (((@Zlength Int) (okpre_values)) = 1) ” &&
  “ (PrefixResidualState values pre_values okpre_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 1)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k)))) ”
  &&  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.seg pre (0 : Int) 1 pre_values)
  ** (int64Array.seg_shape pre 1 (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.seg okpre (0 : Int) 1 okpre_values)
  ** (charArray.seg_shape okpre 1 (n + 1))
  ** (charArray.full_shape oksuf (n + 2))
) ∨
(
forall (values : (List Int)) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) ,
forall (PreH1 : ((0 : Int) <= 9223372036854775807)) (PreH2 : ((0 : Int) >= (-9223372036854775808))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) ,
  (((pre + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((0 : Int)))
  ** (int64Array.missing_i_shape pre (0 : Int) (0 : Int) (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (((okpre + ((0 : Int) * sizeof(CHAR)))) # Char |-> (1))
  ** (charArray.missing_i_shape okpre (0 : Int) (0 : Int) (n + 1))
  ** (charArray.full_shape oksuf (n + 2))
|--
  EX pre_values : (List Int), EX okpre_values : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (n + 1)) ” &&
  “ (((@Zlength Int) (pre_values)) = 1) ” &&
  “ (((@Zlength Int) (okpre_values)) = 1) ” &&
  “ (PrefixResidualState values pre_values okpre_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 1)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k)))) ”
  &&  (int64Array.seg pre (0 : Int) 1 pre_values)
  ** (int64Array.seg_shape pre 1 (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.seg okpre (0 : Int) 1 okpre_values)
  ** (charArray.seg_shape okpre 1 (n + 1))
  ** (charArray.full_shape oksuf (n + 2))
)

noncomputable def solver_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1))) (PreH8 : (((@Zlength Int) (pre_values)) = i)) (PreH9 : (((@Zlength Int) (okpre_values)) = i)) (PreH10 : (PrefixResidualState values pre_values okpre_values)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) ,
  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.seg pre (0 : Int) i pre_values)
  ** (int64Array.seg_shape pre i (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.seg okpre (0 : Int) i okpre_values)
  ** (charArray.seg_shape okpre i (n + 1))
  ** (charArray.full_shape oksuf (n + 2))
|--
  EX pre_values_2 : (List Int), EX okpre_values_2 : (List Int), EX old_pre_i : Int, EX old_okpre_i : Int,
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (pre_values_2)) = i) ” &&
  “ (((@Zlength Int) (okpre_values_2)) = i) ” &&
  “ (PrefixResidualState values pre_values_2 okpre_values_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((-1000000000) * k) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= (1000000000 * k)))) ”
  &&  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.seg pre (0 : Int) i pre_values_2)
  ** (((pre + (i * sizeof(INT64)))) # Int64 |-> (old_pre_i))
  ** (int64Array.missing_i_shape pre i i (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.seg okpre (0 : Int) i okpre_values_2)
  ** (((okpre + (i * sizeof(CHAR)))) # Char |-> (old_okpre_i))
  ** (charArray.missing_i_shape okpre i i (n + 1))
  ** (charArray.full_shape oksuf (n + 2))
) ∨
(
forall (values : (List Int)) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1))) (PreH8 : (((@Zlength Int) (pre_values)) = i)) (PreH9 : (((@Zlength Int) (okpre_values)) = i)) (PreH10 : (PrefixResidualState values pre_values okpre_values)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) ,
  (int64Array.seg_shape pre (i + 1) (n + 1))
  ** (charArray.seg_shape okpre (i + 1) (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.full_shape oksuf (n + 2))
|--
  (int64Array.missing_i_shape pre i i (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.missing_i_shape okpre i i (n + 1))
  ** (charArray.full_shape oksuf (n + 2))
)

noncomputable def solver_entail_wit_3_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1))) (PreH8 : (((@Zlength Int) (pre_values)) = i)) (PreH9 : (((@Zlength Int) (okpre_values)) = i)) (PreH10 : (PrefixResidualState values pre_values okpre_values)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) ,
  (int64Array.seg_shape pre (i + 1) (n + 1))
  ** (charArray.seg_shape okpre (i + 1) (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.full_shape oksuf (n + 2))
|--
  (int64Array.missing_i_shape pre i i (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.missing_i_shape okpre i i (n + 1))
  ** (charArray.full_shape oksuf (n + 2))

noncomputable def solver_entail_wit_4_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (old_pre_i : Int) (old_okpre_i : Int) (i : Int) ,
forall (PreH1 : ((Znth ((i - 1) - (0 : Int)) (okpre_values ++ (old_okpre_i :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (pre_values)) = i)) (PreH9 : (((@Zlength Int) (okpre_values)) = i)) (PreH10 : (PrefixResidualState values pre_values okpre_values)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) ,
  (charArray.full okpre (i + 1) ((@replace_Znth Int) (i) ((0 : Int)) ((okpre_values ++ (old_okpre_i :: (@List.nil Int))))))
  ** (int64Array.full pre (i + 1) ((@replace_Znth Int) (i) (((Znth i ((0 : Int) :: values) (0 : Int)) - (Znth ((i - 1) - (0 : Int)) (pre_values ++ (old_pre_i :: (@List.nil Int))) (0 : Int)))) ((pre_values ++ (old_pre_i :: (@List.nil Int))))))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.missing_i_shape pre i i (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.missing_i_shape okpre i i (n + 1))
  ** (charArray.full_shape oksuf (n + 2))
|--
  EX pre_values_2 : (List Int), EX okpre_values_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= (n + 1)) ” &&
  “ (((@Zlength Int) (pre_values_2)) = (i + 1)) ” &&
  “ (((@Zlength Int) (okpre_values_2)) = (i + 1)) ” &&
  “ (PrefixResidualState values pre_values_2 okpre_values_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((((-1000000000) * k) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= (1000000000 * k)))) ”
  &&  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.seg pre (0 : Int) (i + 1) pre_values_2)
  ** (int64Array.seg_shape pre (i + 1) (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.seg okpre (0 : Int) (i + 1) okpre_values_2)
  ** (charArray.seg_shape okpre (i + 1) (n + 1))
  ** (charArray.full_shape oksuf (n + 2))
) ∨
(
forall (values : (List Int)) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (old_pre_i : Int) (old_okpre_i : Int) (i : Int) ,
forall (PreH1 : ((Znth ((i - 1) - (0 : Int)) (okpre_values ++ (old_okpre_i :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (pre_values)) = i)) (PreH9 : (((@Zlength Int) (okpre_values)) = i)) (PreH10 : (PrefixResidualState values pre_values okpre_values)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) ,
  (charArray.full okpre (i + 1) ((@replace_Znth Int) (i) ((0 : Int)) ((okpre_values ++ (old_okpre_i :: (@List.nil Int))))))
  ** (int64Array.full pre (i + 1) ((@replace_Znth Int) (i) (((Znth i ((0 : Int) :: values) (0 : Int)) - (Znth ((i - 1) - (0 : Int)) (pre_values ++ (old_pre_i :: (@List.nil Int))) (0 : Int)))) ((pre_values ++ (old_pre_i :: (@List.nil Int))))))
  ** (int64Array.missing_i_shape pre i i (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.missing_i_shape okpre i i (n + 1))
  ** (charArray.full_shape oksuf (n + 2))
|--
  EX pre_values_2 : (List Int), EX okpre_values_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= (n + 1)) ” &&
  “ (((@Zlength Int) (pre_values_2)) = (i + 1)) ” &&
  “ (((@Zlength Int) (okpre_values_2)) = (i + 1)) ” &&
  “ (PrefixResidualState values pre_values_2 okpre_values_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((((-1000000000) * k) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= (1000000000 * k)))) ”
  &&  (int64Array.seg pre (0 : Int) (i + 1) pre_values_2)
  ** (int64Array.seg_shape pre (i + 1) (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.seg okpre (0 : Int) (i + 1) okpre_values_2)
  ** (charArray.seg_shape okpre (i + 1) (n + 1))
  ** (charArray.full_shape oksuf (n + 2))
)

noncomputable def solver_entail_wit_4_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (old_pre_i : Int) (old_okpre_i : Int) (i : Int) ,
forall (PreH1 : ((Znth i ((@replace_Znth Int) (i) (((Znth i ((0 : Int) :: values) (0 : Int)) - (Znth ((i - 1) - (0 : Int)) (pre_values ++ (old_pre_i :: (@List.nil Int))) (0 : Int)))) ((pre_values ++ (old_pre_i :: (@List.nil Int))))) (0 : Int)) >= (0 : Int))) (PreH2 : ((Znth ((i - 1) - (0 : Int)) (okpre_values ++ (old_okpre_i :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (pre_values)) = i)) (PreH10 : (((@Zlength Int) (okpre_values)) = i)) (PreH11 : (PrefixResidualState values pre_values okpre_values)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) ,
  (charArray.full okpre (i + 1) ((@replace_Znth Int) (i) (1) ((okpre_values ++ (old_okpre_i :: (@List.nil Int))))))
  ** (int64Array.full pre (i + 1) ((@replace_Znth Int) (i) (((Znth i ((0 : Int) :: values) (0 : Int)) - (Znth ((i - 1) - (0 : Int)) (pre_values ++ (old_pre_i :: (@List.nil Int))) (0 : Int)))) ((pre_values ++ (old_pre_i :: (@List.nil Int))))))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.missing_i_shape pre i i (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.missing_i_shape okpre i i (n + 1))
  ** (charArray.full_shape oksuf (n + 2))
|--
  EX pre_values_2 : (List Int), EX okpre_values_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= (n + 1)) ” &&
  “ (((@Zlength Int) (pre_values_2)) = (i + 1)) ” &&
  “ (((@Zlength Int) (okpre_values_2)) = (i + 1)) ” &&
  “ (PrefixResidualState values pre_values_2 okpre_values_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((((-1000000000) * k) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= (1000000000 * k)))) ”
  &&  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.seg pre (0 : Int) (i + 1) pre_values_2)
  ** (int64Array.seg_shape pre (i + 1) (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.seg okpre (0 : Int) (i + 1) okpre_values_2)
  ** (charArray.seg_shape okpre (i + 1) (n + 1))
  ** (charArray.full_shape oksuf (n + 2))
) ∨
(
forall (values : (List Int)) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (old_pre_i : Int) (old_okpre_i : Int) (i : Int) ,
forall (PreH1 : ((Znth i ((@replace_Znth Int) (i) (((Znth i ((0 : Int) :: values) (0 : Int)) - (Znth ((i - 1) - (0 : Int)) (pre_values ++ (old_pre_i :: (@List.nil Int))) (0 : Int)))) ((pre_values ++ (old_pre_i :: (@List.nil Int))))) (0 : Int)) >= (0 : Int))) (PreH2 : ((Znth ((i - 1) - (0 : Int)) (okpre_values ++ (old_okpre_i :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (pre_values)) = i)) (PreH10 : (((@Zlength Int) (okpre_values)) = i)) (PreH11 : (PrefixResidualState values pre_values okpre_values)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) ,
  (charArray.full okpre (i + 1) ((@replace_Znth Int) (i) (1) ((okpre_values ++ (old_okpre_i :: (@List.nil Int))))))
  ** (int64Array.full pre (i + 1) ((@replace_Znth Int) (i) (((Znth i ((0 : Int) :: values) (0 : Int)) - (Znth ((i - 1) - (0 : Int)) (pre_values ++ (old_pre_i :: (@List.nil Int))) (0 : Int)))) ((pre_values ++ (old_pre_i :: (@List.nil Int))))))
  ** (int64Array.missing_i_shape pre i i (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.missing_i_shape okpre i i (n + 1))
  ** (charArray.full_shape oksuf (n + 2))
|--
  EX pre_values_2 : (List Int), EX okpre_values_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= (n + 1)) ” &&
  “ (((@Zlength Int) (pre_values_2)) = (i + 1)) ” &&
  “ (((@Zlength Int) (okpre_values_2)) = (i + 1)) ” &&
  “ (PrefixResidualState values pre_values_2 okpre_values_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((((-1000000000) * k) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= (1000000000 * k)))) ”
  &&  (int64Array.seg pre (0 : Int) (i + 1) pre_values_2)
  ** (int64Array.seg_shape pre (i + 1) (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.seg okpre (0 : Int) (i + 1) okpre_values_2)
  ** (charArray.seg_shape okpre (i + 1) (n + 1))
  ** (charArray.full_shape oksuf (n + 2))
)

noncomputable def solver_entail_wit_4_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (old_pre_i : Int) (old_okpre_i : Int) (i : Int) ,
forall (PreH1 : ((Znth i ((@replace_Znth Int) (i) (((Znth i ((0 : Int) :: values) (0 : Int)) - (Znth ((i - 1) - (0 : Int)) (pre_values ++ (old_pre_i :: (@List.nil Int))) (0 : Int)))) ((pre_values ++ (old_pre_i :: (@List.nil Int))))) (0 : Int)) < (0 : Int))) (PreH2 : ((Znth ((i - 1) - (0 : Int)) (okpre_values ++ (old_okpre_i :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (pre_values)) = i)) (PreH10 : (((@Zlength Int) (okpre_values)) = i)) (PreH11 : (PrefixResidualState values pre_values okpre_values)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) ,
  (charArray.full okpre (i + 1) ((@replace_Znth Int) (i) ((0 : Int)) ((okpre_values ++ (old_okpre_i :: (@List.nil Int))))))
  ** (int64Array.full pre (i + 1) ((@replace_Znth Int) (i) (((Znth i ((0 : Int) :: values) (0 : Int)) - (Znth ((i - 1) - (0 : Int)) (pre_values ++ (old_pre_i :: (@List.nil Int))) (0 : Int)))) ((pre_values ++ (old_pre_i :: (@List.nil Int))))))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.missing_i_shape pre i i (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.missing_i_shape okpre i i (n + 1))
  ** (charArray.full_shape oksuf (n + 2))
|--
  EX pre_values_2 : (List Int), EX okpre_values_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= (n + 1)) ” &&
  “ (((@Zlength Int) (pre_values_2)) = (i + 1)) ” &&
  “ (((@Zlength Int) (okpre_values_2)) = (i + 1)) ” &&
  “ (PrefixResidualState values pre_values_2 okpre_values_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((((-1000000000) * k) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= (1000000000 * k)))) ”
  &&  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.seg pre (0 : Int) (i + 1) pre_values_2)
  ** (int64Array.seg_shape pre (i + 1) (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.seg okpre (0 : Int) (i + 1) okpre_values_2)
  ** (charArray.seg_shape okpre (i + 1) (n + 1))
  ** (charArray.full_shape oksuf (n + 2))
) ∨
(
forall (values : (List Int)) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (old_pre_i : Int) (old_okpre_i : Int) (i : Int) ,
forall (PreH1 : ((Znth i ((@replace_Znth Int) (i) (((Znth i ((0 : Int) :: values) (0 : Int)) - (Znth ((i - 1) - (0 : Int)) (pre_values ++ (old_pre_i :: (@List.nil Int))) (0 : Int)))) ((pre_values ++ (old_pre_i :: (@List.nil Int))))) (0 : Int)) < (0 : Int))) (PreH2 : ((Znth ((i - 1) - (0 : Int)) (okpre_values ++ (old_okpre_i :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (pre_values)) = i)) (PreH10 : (((@Zlength Int) (okpre_values)) = i)) (PreH11 : (PrefixResidualState values pre_values okpre_values)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) ,
  (charArray.full okpre (i + 1) ((@replace_Znth Int) (i) ((0 : Int)) ((okpre_values ++ (old_okpre_i :: (@List.nil Int))))))
  ** (int64Array.full pre (i + 1) ((@replace_Znth Int) (i) (((Znth i ((0 : Int) :: values) (0 : Int)) - (Znth ((i - 1) - (0 : Int)) (pre_values ++ (old_pre_i :: (@List.nil Int))) (0 : Int)))) ((pre_values ++ (old_pre_i :: (@List.nil Int))))))
  ** (int64Array.missing_i_shape pre i i (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.missing_i_shape okpre i i (n + 1))
  ** (charArray.full_shape oksuf (n + 2))
|--
  EX pre_values_2 : (List Int), EX okpre_values_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= (n + 1)) ” &&
  “ (((@Zlength Int) (pre_values_2)) = (i + 1)) ” &&
  “ (((@Zlength Int) (okpre_values_2)) = (i + 1)) ” &&
  “ (PrefixResidualState values pre_values_2 okpre_values_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((((-1000000000) * k) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= (1000000000 * k)))) ”
  &&  (int64Array.seg pre (0 : Int) (i + 1) pre_values_2)
  ** (int64Array.seg_shape pre (i + 1) (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.seg okpre (0 : Int) (i + 1) okpre_values_2)
  ** (charArray.seg_shape okpre (i + 1) (n + 1))
  ** (charArray.full_shape oksuf (n + 2))
)

noncomputable def solver_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1))) (PreH8 : (((@Zlength Int) (pre_values)) = i)) (PreH9 : (((@Zlength Int) (okpre_values)) = i)) (PreH10 : (PrefixResidualState values pre_values okpre_values)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) ,
  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.seg pre (0 : Int) i pre_values)
  ** (int64Array.seg_shape pre i (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.seg okpre (0 : Int) i okpre_values)
  ** (charArray.seg_shape okpre i (n + 1))
  ** (charArray.full_shape oksuf (n + 2))
|--
  EX pre_values_2 : (List Int), EX okpre_values_2 : (List Int), EX old_suf_terminal : Int, EX old_oksuf_terminal : Int,
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (pre_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (okpre_values_2)) = (n + 1)) ” &&
  “ (PrefixResidualState values pre_values_2 okpre_values_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= (1000000000 * k)))) ”
  &&  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values_2)
  ** (((suf + ((n + 1) * sizeof(INT64)))) # Int64 |-> (old_suf_terminal))
  ** (int64Array.missing_i_shape suf (n + 1) (0 : Int) (n + 2))
  ** (charArray.full okpre (n + 1) okpre_values_2)
  ** (((oksuf + ((n + 1) * sizeof(CHAR)))) # Char |-> (old_oksuf_terminal))
  ** (charArray.missing_i_shape oksuf (n + 1) (0 : Int) (n + 2))
) ∨
(
forall (values : (List Int)) (n : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1))) (PreH8 : (((@Zlength Int) (pre_values)) = i)) (PreH9 : (((@Zlength Int) (okpre_values)) = i)) (PreH10 : (PrefixResidualState values pre_values okpre_values)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= ((@Zlength Int) (values)))) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1))) (PreH8 : (((@Zlength Int) (pre_values)) = i)) (PreH9 : (((@Zlength Int) (okpre_values)) = i)) (PreH10 : (PrefixResidualState values pre_values okpre_values)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k <= ((@Zlength Int) (values)))) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))

noncomputable def solver_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH6 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH7 : (PrefixResidualState values pre_values okpre_values)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) ,
  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (((suf + ((n + 1) * sizeof(INT64)))) # Int64 |-> ((0 : Int)))
  ** (int64Array.missing_i_shape suf (n + 1) (0 : Int) (n + 2))
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (((oksuf + ((n + 1) * sizeof(CHAR)))) # Char |-> (1))
  ** (charArray.missing_i_shape oksuf (n + 1) (0 : Int) (n + 2))
|--
  EX pre_values_2 : (List Int), EX okpre_values_2 : (List Int), EX suf_values : (List Int), EX oksuf_values : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= n) ” &&
  “ (((@Zlength Int) (pre_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (okpre_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (suf_values)) = ((n + 1) - n)) ” &&
  “ (((@Zlength Int) (oksuf_values)) = ((n + 1) - n)) ” &&
  “ (PrefixResidualState values pre_values_2 okpre_values_2) ” &&
  “ (SuffixResidualState values (n + 1) suf_values oksuf_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= (1000000000 * k)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - n) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - n) - q))))) ”
  &&  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values_2)
  ** (int64Array.seg_shape suf (0 : Int) (n + 1))
  ** (int64Array.seg suf (n + 1) (n + 2) suf_values)
  ** (charArray.full okpre (n + 1) okpre_values_2)
  ** (charArray.seg_shape oksuf (0 : Int) (n + 1))
  ** (charArray.seg oksuf (n + 1) (n + 2) oksuf_values)
) ∨
(
forall (values : (List Int)) (n : Int) (suf : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) ,
forall (PreH1 : ((0 : Int) <= 9223372036854775807)) (PreH2 : ((0 : Int) >= (-9223372036854775808))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH8 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH9 : (PrefixResidualState values pre_values okpre_values)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) ,
  (((suf + ((n + 1) * sizeof(INT64)))) # Int64 |-> ((0 : Int)))
  ** (int64Array.missing_i_shape suf (n + 1) (0 : Int) (n + 2))
  ** (((oksuf + ((n + 1) * sizeof(CHAR)))) # Char |-> (1))
  ** (charArray.missing_i_shape oksuf (n + 1) (0 : Int) (n + 2))
|--
  EX suf_values : (List Int), EX oksuf_values : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= n) ” &&
  “ (((@Zlength Int) (pre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (okpre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (suf_values)) = ((n + 1) - n)) ” &&
  “ (((@Zlength Int) (oksuf_values)) = ((n + 1) - n)) ” &&
  “ (PrefixResidualState values pre_values okpre_values) ” &&
  “ (SuffixResidualState values (n + 1) suf_values oksuf_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - n) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - n) - q))))) ”
  &&  (int64Array.seg_shape suf (0 : Int) (n + 1))
  ** (int64Array.seg suf (n + 1) (n + 2) suf_values)
  ** (charArray.seg_shape oksuf (0 : Int) (n + 1))
  ** (charArray.seg oksuf (n + 1) (n + 2) oksuf_values)
)

noncomputable def solver_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= 1)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH10 : (((@Zlength Int) (suf_values)) = ((n + 1) - i))) (PreH11 : (((@Zlength Int) (oksuf_values)) = ((n + 1) - i))) (PreH12 : (PrefixResidualState values pre_values okpre_values)) (PreH13 : (SuffixResidualState values (i + 1) suf_values oksuf_values)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH15 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q)))))) ,
  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg_shape suf (0 : Int) (i + 1))
  ** (int64Array.seg suf (i + 1) (n + 2) suf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (charArray.seg_shape oksuf (0 : Int) (i + 1))
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values)
|--
  EX pre_values_2 : (List Int), EX okpre_values_2 : (List Int), EX suf_values_2 : (List Int), EX oksuf_values_2 : (List Int), EX suf_prefix : (List Int), EX oksuf_prefix : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (pre_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (okpre_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (suf_values_2)) = ((n + 1) - i)) ” &&
  “ (((@Zlength Int) (oksuf_values_2)) = ((n + 1) - i)) ” &&
  “ (((@Zlength Int) (suf_prefix)) = (i + 1)) ” &&
  “ (((@Zlength Int) (oksuf_prefix)) = (i + 1)) ” &&
  “ (PrefixResidualState values pre_values_2 okpre_values_2) ” &&
  “ (SuffixResidualState values (i + 1) suf_values_2 oksuf_values_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= (1000000000 * k)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values_2)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values_2 (0 : Int))) ∧ ((Znth q suf_values_2 (0 : Int)) <= (1000000000 * ((n - i) - q))))) ”
  &&  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values_2)
  ** (int64Array.seg suf (0 : Int) (i + 1) suf_prefix)
  ** (int64Array.seg suf (i + 1) (n + 2) suf_values_2)
  ** (charArray.full okpre (n + 1) okpre_values_2)
  ** (charArray.seg oksuf (0 : Int) (i + 1) oksuf_prefix)
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values_2)
) ∨
(
forall (values : (List Int)) (n : Int) (suf : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= 1)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH10 : (((@Zlength Int) (suf_values)) = ((n + 1) - i))) (PreH11 : (((@Zlength Int) (oksuf_values)) = ((n + 1) - i))) (PreH12 : (PrefixResidualState values pre_values okpre_values)) (PreH13 : (SuffixResidualState values (i + 1) suf_values oksuf_values)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH15 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q)))))) ,
  (int64Array.seg_shape suf (0 : Int) (i + 1))
  ** (charArray.seg_shape oksuf (0 : Int) (i + 1))
|--
  EX suf_prefix : (List Int), EX oksuf_prefix : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (pre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (okpre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (suf_values)) = ((n + 1) - i)) ” &&
  “ (((@Zlength Int) (oksuf_values)) = ((n + 1) - i)) ” &&
  “ (((@Zlength Int) (suf_prefix)) = (i + 1)) ” &&
  “ (((@Zlength Int) (oksuf_prefix)) = (i + 1)) ” &&
  “ (PrefixResidualState values pre_values okpre_values) ” &&
  “ (SuffixResidualState values (i + 1) suf_values oksuf_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q))))) ”
  &&  (int64Array.seg suf (0 : Int) (i + 1) suf_prefix)
  ** (charArray.seg oksuf (0 : Int) (i + 1) oksuf_prefix)
)

noncomputable def solver_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (suf_prefix : (List Int)) (oksuf_prefix : (List Int)) (i : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH8 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (suf_values)) = ((n + 1) - i))) (PreH10 : (((@Zlength Int) (oksuf_values)) = ((n + 1) - i))) (PreH11 : (((@Zlength Int) (suf_prefix)) = (i + 1))) (PreH12 : (((@Zlength Int) (oksuf_prefix)) = (i + 1))) (PreH13 : (PrefixResidualState values pre_values okpre_values)) (PreH14 : (SuffixResidualState values (i + 1) suf_values oksuf_values)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH16 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q)))))) ,
  (int64Array.full suf (i + 1) ((@replace_Znth Int) (i) (((Znth i ((0 : Int) :: values) (0 : Int)) - (Znth ((i + 1) - (i + 1)) suf_values (0 : Int)))) (suf_prefix)))
  ** (int64Array.seg suf (i + 1) (n + 2) suf_values)
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (charArray.seg oksuf (0 : Int) (i + 1) oksuf_prefix)
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values)
|--
  EX pre_values_2 : (List Int), EX okpre_values_2 : (List Int), EX suf_values_2 : (List Int), EX oksuf_values_2 : (List Int), EX suf_leading : (List Int), EX oksuf_prefix_2 : (List Int), EX new_suf_i : Int,
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (pre_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (okpre_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (suf_values_2)) = ((n + 1) - i)) ” &&
  “ (((@Zlength Int) (oksuf_values_2)) = ((n + 1) - i)) ” &&
  “ (((@Zlength Int) (suf_leading)) = i) ” &&
  “ (((@Zlength Int) (oksuf_prefix_2)) = (i + 1)) ” &&
  “ (PrefixResidualState values pre_values_2 okpre_values_2) ” &&
  “ (SuffixResidualState values (i + 1) suf_values_2 oksuf_values_2) ” &&
  “ (new_suf_i = ((Znth (i - 1) values (0 : Int)) - (Znth (0 : Int) suf_values_2 (0 : Int)))) ” &&
  “ (((-1000000000) * ((n - i) + 1)) <= new_suf_i) ” &&
  “ (new_suf_i <= (1000000000 * ((n - i) + 1))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= (1000000000 * k)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values_2)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values_2 (0 : Int))) ∧ ((Znth q suf_values_2 (0 : Int)) <= (1000000000 * ((n - i) - q))))) ”
  &&  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values_2)
  ** (int64Array.seg suf (0 : Int) i suf_leading)
  ** (((suf + (i * sizeof(INT64)))) # Int64 |-> (new_suf_i))
  ** (int64Array.seg suf (i + 1) (n + 2) suf_values_2)
  ** (charArray.full okpre (n + 1) okpre_values_2)
  ** (charArray.seg oksuf (0 : Int) (i + 1) oksuf_prefix_2)
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values_2)
) ∨
(
forall (values : (List Int)) (n : Int) (suf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (suf_prefix : (List Int)) (oksuf_prefix : (List Int)) (i : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH8 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (suf_values)) = ((n + 1) - i))) (PreH10 : (((@Zlength Int) (oksuf_values)) = ((n + 1) - i))) (PreH11 : (((@Zlength Int) (suf_prefix)) = (i + 1))) (PreH12 : (((@Zlength Int) (oksuf_prefix)) = (i + 1))) (PreH13 : (PrefixResidualState values pre_values okpre_values)) (PreH14 : (SuffixResidualState values (i + 1) suf_values oksuf_values)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH16 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q)))))) ,
  (int64Array.missing_i suf i (0 : Int) (i + 1) ((@replace_Znth Int) (i) (((Znth i ((0 : Int) :: values) (0 : Int)) - (Znth ((i + 1) - (i + 1)) suf_values (0 : Int)))) (suf_prefix)))
|--
  EX suf_leading : (List Int),
  “ (((Znth (i - 1) values (0 : Int)) - (Znth (0 : Int) suf_values (0 : Int))) = (Znth i ((@replace_Znth Int) (i) (((Znth i ((0 : Int) :: values) (0 : Int)) - (Znth ((i + 1) - (i + 1)) suf_values (0 : Int)))) (suf_prefix)) (0 : Int))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (pre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (okpre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (suf_values)) = ((n + 1) - i)) ” &&
  “ (((@Zlength Int) (oksuf_values)) = ((n + 1) - i)) ” &&
  “ (((@Zlength Int) (suf_leading)) = i) ” &&
  “ (((@Zlength Int) (oksuf_prefix)) = (i + 1)) ” &&
  “ (PrefixResidualState values pre_values okpre_values) ” &&
  “ (SuffixResidualState values (i + 1) suf_values oksuf_values) ” &&
  “ (((-1000000000) * ((n - i) + 1)) <= ((Znth (i - 1) values (0 : Int)) - (Znth (0 : Int) suf_values (0 : Int)))) ” &&
  “ (((Znth (i - 1) values (0 : Int)) - (Znth (0 : Int) suf_values (0 : Int))) <= (1000000000 * ((n - i) + 1))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q))))) ”
  &&  (int64Array.seg suf (0 : Int) i suf_leading)
)

noncomputable def solver_entail_wit_9_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (suf_leading : (List Int)) (oksuf_prefix : (List Int)) (new_suf_i : Int) (i : Int) ,
forall (PreH1 : ((Znth ((i + 1) - (i + 1)) oksuf_values (0 : Int)) = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH10 : (((@Zlength Int) (suf_values)) = ((n + 1) - i))) (PreH11 : (((@Zlength Int) (oksuf_values)) = ((n + 1) - i))) (PreH12 : (((@Zlength Int) (suf_leading)) = i)) (PreH13 : (((@Zlength Int) (oksuf_prefix)) = (i + 1))) (PreH14 : (PrefixResidualState values pre_values okpre_values)) (PreH15 : (SuffixResidualState values (i + 1) suf_values oksuf_values)) (PreH16 : (new_suf_i = ((Znth (i - 1) values (0 : Int)) - (Znth (0 : Int) suf_values (0 : Int))))) (PreH17 : (((-1000000000) * ((n - i) + 1)) <= new_suf_i)) (PreH18 : (new_suf_i <= (1000000000 * ((n - i) + 1)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH20 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q)))))) ,
  (charArray.full oksuf (i + 1) ((@replace_Znth Int) (i) ((0 : Int)) (oksuf_prefix)))
  ** (int64Array.seg suf (0 : Int) (i + 1) (suf_leading ++ (new_suf_i :: (@List.nil Int))))
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values)
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg suf (i + 1) (n + 2) suf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
|--
  (EX pre_values_2 : (List Int), EX okpre_values_2 : (List Int), EX suf_values_2 : (List Int), EX oksuf_values_2 : (List Int), EX suf_leading_2 : (List Int), EX oksuf_leading : (List Int), EX new_suf_i_2 : Int, EX new_oksuf_i : Int,
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (pre_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (okpre_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (suf_values_2)) = ((n + 1) - i)) ” &&
  “ (((@Zlength Int) (oksuf_values_2)) = ((n + 1) - i)) ” &&
  “ (((@Zlength Int) (suf_leading_2)) = i) ” &&
  “ (((@Zlength Int) (oksuf_leading)) = i) ” &&
  “ (PrefixResidualState values pre_values_2 okpre_values_2) ” &&
  “ (SuffixResidualState values (i + 1) suf_values_2 oksuf_values_2) ” &&
  “ (new_suf_i_2 = ((Znth (i - 1) values (0 : Int)) - (Znth (0 : Int) suf_values_2 (0 : Int)))) ” &&
  “ (new_oksuf_i = (0 : Int)) ” &&
  “ ((new_oksuf_i = 1) -> (((Znth (0 : Int) oksuf_values_2 (0 : Int)) = 1) ∧ ((0 : Int) <= new_suf_i_2))) ” &&
  “ ((((Znth (0 : Int) oksuf_values_2 (0 : Int)) = 1) ∧ ((0 : Int) <= new_suf_i_2)) -> (new_oksuf_i = 1)) ” &&
  “ (((-1000000000) * ((n - i) + 1)) <= new_suf_i_2) ” &&
  “ (new_suf_i_2 <= (1000000000 * ((n - i) + 1))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= (1000000000 * k)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values_2)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values_2 (0 : Int))) ∧ ((Znth q suf_values_2 (0 : Int)) <= (1000000000 * ((n - i) - q))))) ”
  &&  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values_2)
  ** (int64Array.seg suf (0 : Int) i suf_leading_2)
  ** (((suf + (i * sizeof(INT64)))) # Int64 |-> (new_suf_i_2))
  ** (int64Array.seg suf (i + 1) (n + 2) suf_values_2)
  ** (charArray.full okpre (n + 1) okpre_values_2)
  ** (charArray.seg oksuf (0 : Int) i oksuf_leading)
  ** (((oksuf + (i * sizeof(CHAR)))) # Char |-> (new_oksuf_i))
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values_2))
  ||
  (EX pre_values_2 : (List Int), EX okpre_values_2 : (List Int), EX suf_values_2 : (List Int), EX oksuf_values_2 : (List Int), EX suf_leading_2 : (List Int), EX oksuf_leading : (List Int), EX new_suf_i_2 : Int, EX new_oksuf_i : Int,
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (pre_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (okpre_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (suf_values_2)) = ((n + 1) - i)) ” &&
  “ (((@Zlength Int) (oksuf_values_2)) = ((n + 1) - i)) ” &&
  “ (((@Zlength Int) (suf_leading_2)) = i) ” &&
  “ (((@Zlength Int) (oksuf_leading)) = i) ” &&
  “ (PrefixResidualState values pre_values_2 okpre_values_2) ” &&
  “ (SuffixResidualState values (i + 1) suf_values_2 oksuf_values_2) ” &&
  “ (new_suf_i_2 = ((Znth (i - 1) values (0 : Int)) - (Znth (0 : Int) suf_values_2 (0 : Int)))) ” &&
  “ (new_oksuf_i = 1) ” &&
  “ ((new_oksuf_i = 1) -> (((Znth (0 : Int) oksuf_values_2 (0 : Int)) = 1) ∧ ((0 : Int) <= new_suf_i_2))) ” &&
  “ ((((Znth (0 : Int) oksuf_values_2 (0 : Int)) = 1) ∧ ((0 : Int) <= new_suf_i_2)) -> (new_oksuf_i = 1)) ” &&
  “ (((-1000000000) * ((n - i) + 1)) <= new_suf_i_2) ” &&
  “ (new_suf_i_2 <= (1000000000 * ((n - i) + 1))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= (1000000000 * k)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values_2)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values_2 (0 : Int))) ∧ ((Znth q suf_values_2 (0 : Int)) <= (1000000000 * ((n - i) - q))))) ”
  &&  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values_2)
  ** (int64Array.seg suf (0 : Int) i suf_leading_2)
  ** (((suf + (i * sizeof(INT64)))) # Int64 |-> (new_suf_i_2))
  ** (int64Array.seg suf (i + 1) (n + 2) suf_values_2)
  ** (charArray.full okpre (n + 1) okpre_values_2)
  ** (charArray.seg oksuf (0 : Int) i oksuf_leading)
  ** (((oksuf + (i * sizeof(CHAR)))) # Char |-> (new_oksuf_i))
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values_2))

noncomputable def solver_entail_wit_9_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (suf_leading : (List Int)) (oksuf_prefix : (List Int)) (new_suf_i : Int) (i : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) (suf_leading ++ (new_suf_i :: (@List.nil Int))) (0 : Int)) >= (0 : Int))) (PreH2 : ((Znth ((i + 1) - (i + 1)) oksuf_values (0 : Int)) ≠ (0 : Int))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH10 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH11 : (((@Zlength Int) (suf_values)) = ((n + 1) - i))) (PreH12 : (((@Zlength Int) (oksuf_values)) = ((n + 1) - i))) (PreH13 : (((@Zlength Int) (suf_leading)) = i)) (PreH14 : (((@Zlength Int) (oksuf_prefix)) = (i + 1))) (PreH15 : (PrefixResidualState values pre_values okpre_values)) (PreH16 : (SuffixResidualState values (i + 1) suf_values oksuf_values)) (PreH17 : (new_suf_i = ((Znth (i - 1) values (0 : Int)) - (Znth (0 : Int) suf_values (0 : Int))))) (PreH18 : (((-1000000000) * ((n - i) + 1)) <= new_suf_i)) (PreH19 : (new_suf_i <= (1000000000 * ((n - i) + 1)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH21 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q)))))) ,
  (charArray.full oksuf (i + 1) ((@replace_Znth Int) (i) (1) (oksuf_prefix)))
  ** (int64Array.seg suf (0 : Int) (i + 1) (suf_leading ++ (new_suf_i :: (@List.nil Int))))
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values)
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg suf (i + 1) (n + 2) suf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
|--
  (EX pre_values_2 : (List Int), EX okpre_values_2 : (List Int), EX suf_values_2 : (List Int), EX oksuf_values_2 : (List Int), EX suf_leading_2 : (List Int), EX oksuf_leading : (List Int), EX new_suf_i_2 : Int, EX new_oksuf_i : Int,
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (pre_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (okpre_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (suf_values_2)) = ((n + 1) - i)) ” &&
  “ (((@Zlength Int) (oksuf_values_2)) = ((n + 1) - i)) ” &&
  “ (((@Zlength Int) (suf_leading_2)) = i) ” &&
  “ (((@Zlength Int) (oksuf_leading)) = i) ” &&
  “ (PrefixResidualState values pre_values_2 okpre_values_2) ” &&
  “ (SuffixResidualState values (i + 1) suf_values_2 oksuf_values_2) ” &&
  “ (new_suf_i_2 = ((Znth (i - 1) values (0 : Int)) - (Znth (0 : Int) suf_values_2 (0 : Int)))) ” &&
  “ (new_oksuf_i = (0 : Int)) ” &&
  “ ((new_oksuf_i = 1) -> (((Znth (0 : Int) oksuf_values_2 (0 : Int)) = 1) ∧ ((0 : Int) <= new_suf_i_2))) ” &&
  “ ((((Znth (0 : Int) oksuf_values_2 (0 : Int)) = 1) ∧ ((0 : Int) <= new_suf_i_2)) -> (new_oksuf_i = 1)) ” &&
  “ (((-1000000000) * ((n - i) + 1)) <= new_suf_i_2) ” &&
  “ (new_suf_i_2 <= (1000000000 * ((n - i) + 1))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= (1000000000 * k)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values_2)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values_2 (0 : Int))) ∧ ((Znth q suf_values_2 (0 : Int)) <= (1000000000 * ((n - i) - q))))) ”
  &&  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values_2)
  ** (int64Array.seg suf (0 : Int) i suf_leading_2)
  ** (((suf + (i * sizeof(INT64)))) # Int64 |-> (new_suf_i_2))
  ** (int64Array.seg suf (i + 1) (n + 2) suf_values_2)
  ** (charArray.full okpre (n + 1) okpre_values_2)
  ** (charArray.seg oksuf (0 : Int) i oksuf_leading)
  ** (((oksuf + (i * sizeof(CHAR)))) # Char |-> (new_oksuf_i))
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values_2))
  ||
  (EX pre_values_2 : (List Int), EX okpre_values_2 : (List Int), EX suf_values_2 : (List Int), EX oksuf_values_2 : (List Int), EX suf_leading_2 : (List Int), EX oksuf_leading : (List Int), EX new_suf_i_2 : Int, EX new_oksuf_i : Int,
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (pre_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (okpre_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (suf_values_2)) = ((n + 1) - i)) ” &&
  “ (((@Zlength Int) (oksuf_values_2)) = ((n + 1) - i)) ” &&
  “ (((@Zlength Int) (suf_leading_2)) = i) ” &&
  “ (((@Zlength Int) (oksuf_leading)) = i) ” &&
  “ (PrefixResidualState values pre_values_2 okpre_values_2) ” &&
  “ (SuffixResidualState values (i + 1) suf_values_2 oksuf_values_2) ” &&
  “ (new_suf_i_2 = ((Znth (i - 1) values (0 : Int)) - (Znth (0 : Int) suf_values_2 (0 : Int)))) ” &&
  “ (new_oksuf_i = 1) ” &&
  “ ((new_oksuf_i = 1) -> (((Znth (0 : Int) oksuf_values_2 (0 : Int)) = 1) ∧ ((0 : Int) <= new_suf_i_2))) ” &&
  “ ((((Znth (0 : Int) oksuf_values_2 (0 : Int)) = 1) ∧ ((0 : Int) <= new_suf_i_2)) -> (new_oksuf_i = 1)) ” &&
  “ (((-1000000000) * ((n - i) + 1)) <= new_suf_i_2) ” &&
  “ (new_suf_i_2 <= (1000000000 * ((n - i) + 1))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= (1000000000 * k)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values_2)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values_2 (0 : Int))) ∧ ((Znth q suf_values_2 (0 : Int)) <= (1000000000 * ((n - i) - q))))) ”
  &&  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values_2)
  ** (int64Array.seg suf (0 : Int) i suf_leading_2)
  ** (((suf + (i * sizeof(INT64)))) # Int64 |-> (new_suf_i_2))
  ** (int64Array.seg suf (i + 1) (n + 2) suf_values_2)
  ** (charArray.full okpre (n + 1) okpre_values_2)
  ** (charArray.seg oksuf (0 : Int) i oksuf_leading)
  ** (((oksuf + (i * sizeof(CHAR)))) # Char |-> (new_oksuf_i))
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values_2))

noncomputable def solver_entail_wit_9_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (suf_leading : (List Int)) (oksuf_prefix : (List Int)) (new_suf_i : Int) (i : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) (suf_leading ++ (new_suf_i :: (@List.nil Int))) (0 : Int)) < (0 : Int))) (PreH2 : ((Znth ((i + 1) - (i + 1)) oksuf_values (0 : Int)) ≠ (0 : Int))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH10 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH11 : (((@Zlength Int) (suf_values)) = ((n + 1) - i))) (PreH12 : (((@Zlength Int) (oksuf_values)) = ((n + 1) - i))) (PreH13 : (((@Zlength Int) (suf_leading)) = i)) (PreH14 : (((@Zlength Int) (oksuf_prefix)) = (i + 1))) (PreH15 : (PrefixResidualState values pre_values okpre_values)) (PreH16 : (SuffixResidualState values (i + 1) suf_values oksuf_values)) (PreH17 : (new_suf_i = ((Znth (i - 1) values (0 : Int)) - (Znth (0 : Int) suf_values (0 : Int))))) (PreH18 : (((-1000000000) * ((n - i) + 1)) <= new_suf_i)) (PreH19 : (new_suf_i <= (1000000000 * ((n - i) + 1)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH21 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q)))))) ,
  (charArray.full oksuf (i + 1) ((@replace_Znth Int) (i) ((0 : Int)) (oksuf_prefix)))
  ** (int64Array.seg suf (0 : Int) (i + 1) (suf_leading ++ (new_suf_i :: (@List.nil Int))))
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values)
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg suf (i + 1) (n + 2) suf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
|--
  (EX pre_values_2 : (List Int), EX okpre_values_2 : (List Int), EX suf_values_2 : (List Int), EX oksuf_values_2 : (List Int), EX suf_leading_2 : (List Int), EX oksuf_leading : (List Int), EX new_suf_i_2 : Int, EX new_oksuf_i : Int,
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (pre_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (okpre_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (suf_values_2)) = ((n + 1) - i)) ” &&
  “ (((@Zlength Int) (oksuf_values_2)) = ((n + 1) - i)) ” &&
  “ (((@Zlength Int) (suf_leading_2)) = i) ” &&
  “ (((@Zlength Int) (oksuf_leading)) = i) ” &&
  “ (PrefixResidualState values pre_values_2 okpre_values_2) ” &&
  “ (SuffixResidualState values (i + 1) suf_values_2 oksuf_values_2) ” &&
  “ (new_suf_i_2 = ((Znth (i - 1) values (0 : Int)) - (Znth (0 : Int) suf_values_2 (0 : Int)))) ” &&
  “ (new_oksuf_i = (0 : Int)) ” &&
  “ ((new_oksuf_i = 1) -> (((Znth (0 : Int) oksuf_values_2 (0 : Int)) = 1) ∧ ((0 : Int) <= new_suf_i_2))) ” &&
  “ ((((Znth (0 : Int) oksuf_values_2 (0 : Int)) = 1) ∧ ((0 : Int) <= new_suf_i_2)) -> (new_oksuf_i = 1)) ” &&
  “ (((-1000000000) * ((n - i) + 1)) <= new_suf_i_2) ” &&
  “ (new_suf_i_2 <= (1000000000 * ((n - i) + 1))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= (1000000000 * k)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values_2)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values_2 (0 : Int))) ∧ ((Znth q suf_values_2 (0 : Int)) <= (1000000000 * ((n - i) - q))))) ”
  &&  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values_2)
  ** (int64Array.seg suf (0 : Int) i suf_leading_2)
  ** (((suf + (i * sizeof(INT64)))) # Int64 |-> (new_suf_i_2))
  ** (int64Array.seg suf (i + 1) (n + 2) suf_values_2)
  ** (charArray.full okpre (n + 1) okpre_values_2)
  ** (charArray.seg oksuf (0 : Int) i oksuf_leading)
  ** (((oksuf + (i * sizeof(CHAR)))) # Char |-> (new_oksuf_i))
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values_2))
  ||
  (EX pre_values_2 : (List Int), EX okpre_values_2 : (List Int), EX suf_values_2 : (List Int), EX oksuf_values_2 : (List Int), EX suf_leading_2 : (List Int), EX oksuf_leading : (List Int), EX new_suf_i_2 : Int, EX new_oksuf_i : Int,
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (pre_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (okpre_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (suf_values_2)) = ((n + 1) - i)) ” &&
  “ (((@Zlength Int) (oksuf_values_2)) = ((n + 1) - i)) ” &&
  “ (((@Zlength Int) (suf_leading_2)) = i) ” &&
  “ (((@Zlength Int) (oksuf_leading)) = i) ” &&
  “ (PrefixResidualState values pre_values_2 okpre_values_2) ” &&
  “ (SuffixResidualState values (i + 1) suf_values_2 oksuf_values_2) ” &&
  “ (new_suf_i_2 = ((Znth (i - 1) values (0 : Int)) - (Znth (0 : Int) suf_values_2 (0 : Int)))) ” &&
  “ (new_oksuf_i = 1) ” &&
  “ ((new_oksuf_i = 1) -> (((Znth (0 : Int) oksuf_values_2 (0 : Int)) = 1) ∧ ((0 : Int) <= new_suf_i_2))) ” &&
  “ ((((Znth (0 : Int) oksuf_values_2 (0 : Int)) = 1) ∧ ((0 : Int) <= new_suf_i_2)) -> (new_oksuf_i = 1)) ” &&
  “ (((-1000000000) * ((n - i) + 1)) <= new_suf_i_2) ” &&
  “ (new_suf_i_2 <= (1000000000 * ((n - i) + 1))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= (1000000000 * k)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values_2)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values_2 (0 : Int))) ∧ ((Znth q suf_values_2 (0 : Int)) <= (1000000000 * ((n - i) - q))))) ”
  &&  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values_2)
  ** (int64Array.seg suf (0 : Int) i suf_leading_2)
  ** (((suf + (i * sizeof(INT64)))) # Int64 |-> (new_suf_i_2))
  ** (int64Array.seg suf (i + 1) (n + 2) suf_values_2)
  ** (charArray.full okpre (n + 1) okpre_values_2)
  ** (charArray.seg oksuf (0 : Int) i oksuf_leading)
  ** (((oksuf + (i * sizeof(CHAR)))) # Char |-> (new_oksuf_i))
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values_2))

noncomputable def solver_entail_wit_10_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (suf_leading : (List Int)) (oksuf_leading : (List Int)) (new_suf_i : Int) (new_oksuf_i : Int) (i : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH8 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (suf_values)) = ((n + 1) - i))) (PreH10 : (((@Zlength Int) (oksuf_values)) = ((n + 1) - i))) (PreH11 : (((@Zlength Int) (suf_leading)) = i)) (PreH12 : (((@Zlength Int) (oksuf_leading)) = i)) (PreH13 : (PrefixResidualState values pre_values okpre_values)) (PreH14 : (SuffixResidualState values (i + 1) suf_values oksuf_values)) (PreH15 : (new_suf_i = ((Znth (i - 1) values (0 : Int)) - (Znth (0 : Int) suf_values (0 : Int))))) (PreH16 : (new_oksuf_i = (0 : Int))) (PreH17 : ((new_oksuf_i = 1) -> (((Znth (0 : Int) oksuf_values (0 : Int)) = 1) ∧ ((0 : Int) <= new_suf_i)))) (PreH18 : ((((Znth (0 : Int) oksuf_values (0 : Int)) = 1) ∧ ((0 : Int) <= new_suf_i)) -> (new_oksuf_i = 1))) (PreH19 : (((-1000000000) * ((n - i) + 1)) <= new_suf_i)) (PreH20 : (new_suf_i <= (1000000000 * ((n - i) + 1)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH22 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q)))))) ,
  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg suf (0 : Int) i suf_leading)
  ** (((suf + (i * sizeof(INT64)))) # Int64 |-> (new_suf_i))
  ** (int64Array.seg suf (i + 1) (n + 2) suf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (charArray.seg oksuf (0 : Int) i oksuf_leading)
  ** (((oksuf + (i * sizeof(CHAR)))) # Char |-> (new_oksuf_i))
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values)
|--
  EX pre_values_2 : (List Int), EX okpre_values_2 : (List Int), EX suf_values_2 : (List Int), EX oksuf_values_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i - 1)) ” &&
  “ ((i - 1) <= n) ” &&
  “ (((@Zlength Int) (pre_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (okpre_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (suf_values_2)) = ((n + 1) - (i - 1))) ” &&
  “ (((@Zlength Int) (oksuf_values_2)) = ((n + 1) - (i - 1))) ” &&
  “ (PrefixResidualState values pre_values_2 okpre_values_2) ” &&
  “ (SuffixResidualState values ((i - 1) + 1) suf_values_2 oksuf_values_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= (1000000000 * k)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values_2)))) -> ((((-1000000000) * ((n - (i - 1)) - q)) <= (Znth q suf_values_2 (0 : Int))) ∧ ((Znth q suf_values_2 (0 : Int)) <= (1000000000 * ((n - (i - 1)) - q))))) ”
  &&  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values_2)
  ** (int64Array.seg_shape suf (0 : Int) ((i - 1) + 1))
  ** (int64Array.seg suf ((i - 1) + 1) (n + 2) suf_values_2)
  ** (charArray.full okpre (n + 1) okpre_values_2)
  ** (charArray.seg_shape oksuf (0 : Int) ((i - 1) + 1))
  ** (charArray.seg oksuf ((i - 1) + 1) (n + 2) oksuf_values_2)
) ∨
(
forall (values : (List Int)) (n : Int) (suf : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (suf_leading : (List Int)) (oksuf_leading : (List Int)) (new_suf_i : Int) (new_oksuf_i : Int) (i : Int) ,
forall (PreH1 : (new_suf_i <= 9223372036854775807)) (PreH2 : (new_suf_i >= (-9223372036854775808))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH10 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH11 : (((@Zlength Int) (suf_values)) = ((n + 1) - i))) (PreH12 : (((@Zlength Int) (oksuf_values)) = ((n + 1) - i))) (PreH13 : (((@Zlength Int) (suf_leading)) = i)) (PreH14 : (((@Zlength Int) (oksuf_leading)) = i)) (PreH15 : (PrefixResidualState values pre_values okpre_values)) (PreH16 : (SuffixResidualState values (i + 1) suf_values oksuf_values)) (PreH17 : (new_suf_i = ((Znth (i - 1) values (0 : Int)) - (Znth (0 : Int) suf_values (0 : Int))))) (PreH18 : (new_oksuf_i = (0 : Int))) (PreH19 : ((new_oksuf_i = 1) -> (((Znth (0 : Int) oksuf_values (0 : Int)) = 1) ∧ ((0 : Int) <= new_suf_i)))) (PreH20 : ((((Znth (0 : Int) oksuf_values (0 : Int)) = 1) ∧ ((0 : Int) <= new_suf_i)) -> (new_oksuf_i = 1))) (PreH21 : (((-1000000000) * ((n - i) + 1)) <= new_suf_i)) (PreH22 : (new_suf_i <= (1000000000 * ((n - i) + 1)))) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q)))))) ,
  (int64Array.seg suf (0 : Int) i suf_leading)
  ** (((suf + (i * sizeof(INT64)))) # Int64 |-> (new_suf_i))
  ** (int64Array.seg suf (i + 1) (n + 2) suf_values)
  ** (charArray.seg oksuf (0 : Int) i oksuf_leading)
  ** (((oksuf + (i * sizeof(CHAR)))) # Char |-> (new_oksuf_i))
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values)
|--
  EX suf_values_2 : (List Int), EX oksuf_values_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i - 1)) ” &&
  “ ((i - 1) <= n) ” &&
  “ (((@Zlength Int) (pre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (okpre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (suf_values_2)) = ((n + 1) - (i - 1))) ” &&
  “ (((@Zlength Int) (oksuf_values_2)) = ((n + 1) - (i - 1))) ” &&
  “ (PrefixResidualState values pre_values okpre_values) ” &&
  “ (SuffixResidualState values ((i - 1) + 1) suf_values_2 oksuf_values_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values_2)))) -> ((((-1000000000) * ((n - (i - 1)) - q)) <= (Znth q suf_values_2 (0 : Int))) ∧ ((Znth q suf_values_2 (0 : Int)) <= (1000000000 * ((n - (i - 1)) - q))))) ”
  &&  (int64Array.seg_shape suf (0 : Int) ((i - 1) + 1))
  ** (int64Array.seg suf ((i - 1) + 1) (n + 2) suf_values_2)
  ** (charArray.seg_shape oksuf (0 : Int) ((i - 1) + 1))
  ** (charArray.seg oksuf ((i - 1) + 1) (n + 2) oksuf_values_2)
)

noncomputable def solver_entail_wit_10_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (suf_leading : (List Int)) (oksuf_leading : (List Int)) (new_suf_i : Int) (new_oksuf_i : Int) (i : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH8 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (suf_values)) = ((n + 1) - i))) (PreH10 : (((@Zlength Int) (oksuf_values)) = ((n + 1) - i))) (PreH11 : (((@Zlength Int) (suf_leading)) = i)) (PreH12 : (((@Zlength Int) (oksuf_leading)) = i)) (PreH13 : (PrefixResidualState values pre_values okpre_values)) (PreH14 : (SuffixResidualState values (i + 1) suf_values oksuf_values)) (PreH15 : (new_suf_i = ((Znth (i - 1) values (0 : Int)) - (Znth (0 : Int) suf_values (0 : Int))))) (PreH16 : (new_oksuf_i = 1)) (PreH17 : ((new_oksuf_i = 1) -> (((Znth (0 : Int) oksuf_values (0 : Int)) = 1) ∧ ((0 : Int) <= new_suf_i)))) (PreH18 : ((((Znth (0 : Int) oksuf_values (0 : Int)) = 1) ∧ ((0 : Int) <= new_suf_i)) -> (new_oksuf_i = 1))) (PreH19 : (((-1000000000) * ((n - i) + 1)) <= new_suf_i)) (PreH20 : (new_suf_i <= (1000000000 * ((n - i) + 1)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH22 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q)))))) ,
  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg suf (0 : Int) i suf_leading)
  ** (((suf + (i * sizeof(INT64)))) # Int64 |-> (new_suf_i))
  ** (int64Array.seg suf (i + 1) (n + 2) suf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (charArray.seg oksuf (0 : Int) i oksuf_leading)
  ** (((oksuf + (i * sizeof(CHAR)))) # Char |-> (new_oksuf_i))
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values)
|--
  EX pre_values_2 : (List Int), EX okpre_values_2 : (List Int), EX suf_values_2 : (List Int), EX oksuf_values_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i - 1)) ” &&
  “ ((i - 1) <= n) ” &&
  “ (((@Zlength Int) (pre_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (okpre_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (suf_values_2)) = ((n + 1) - (i - 1))) ” &&
  “ (((@Zlength Int) (oksuf_values_2)) = ((n + 1) - (i - 1))) ” &&
  “ (PrefixResidualState values pre_values_2 okpre_values_2) ” &&
  “ (SuffixResidualState values ((i - 1) + 1) suf_values_2 oksuf_values_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= (1000000000 * k)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values_2)))) -> ((((-1000000000) * ((n - (i - 1)) - q)) <= (Znth q suf_values_2 (0 : Int))) ∧ ((Znth q suf_values_2 (0 : Int)) <= (1000000000 * ((n - (i - 1)) - q))))) ”
  &&  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values_2)
  ** (int64Array.seg_shape suf (0 : Int) ((i - 1) + 1))
  ** (int64Array.seg suf ((i - 1) + 1) (n + 2) suf_values_2)
  ** (charArray.full okpre (n + 1) okpre_values_2)
  ** (charArray.seg_shape oksuf (0 : Int) ((i - 1) + 1))
  ** (charArray.seg oksuf ((i - 1) + 1) (n + 2) oksuf_values_2)
) ∨
(
forall (values : (List Int)) (n : Int) (suf : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (suf_leading : (List Int)) (oksuf_leading : (List Int)) (new_suf_i : Int) (new_oksuf_i : Int) (i : Int) ,
forall (PreH1 : (new_suf_i <= 9223372036854775807)) (PreH2 : (new_suf_i >= (-9223372036854775808))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH10 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH11 : (((@Zlength Int) (suf_values)) = ((n + 1) - i))) (PreH12 : (((@Zlength Int) (oksuf_values)) = ((n + 1) - i))) (PreH13 : (((@Zlength Int) (suf_leading)) = i)) (PreH14 : (((@Zlength Int) (oksuf_leading)) = i)) (PreH15 : (PrefixResidualState values pre_values okpre_values)) (PreH16 : (SuffixResidualState values (i + 1) suf_values oksuf_values)) (PreH17 : (new_suf_i = ((Znth (i - 1) values (0 : Int)) - (Znth (0 : Int) suf_values (0 : Int))))) (PreH18 : (new_oksuf_i = 1)) (PreH19 : ((new_oksuf_i = 1) -> (((Znth (0 : Int) oksuf_values (0 : Int)) = 1) ∧ ((0 : Int) <= new_suf_i)))) (PreH20 : ((((Znth (0 : Int) oksuf_values (0 : Int)) = 1) ∧ ((0 : Int) <= new_suf_i)) -> (new_oksuf_i = 1))) (PreH21 : (((-1000000000) * ((n - i) + 1)) <= new_suf_i)) (PreH22 : (new_suf_i <= (1000000000 * ((n - i) + 1)))) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q)))))) ,
  (int64Array.seg suf (0 : Int) i suf_leading)
  ** (((suf + (i * sizeof(INT64)))) # Int64 |-> (new_suf_i))
  ** (int64Array.seg suf (i + 1) (n + 2) suf_values)
  ** (charArray.seg oksuf (0 : Int) i oksuf_leading)
  ** (((oksuf + (i * sizeof(CHAR)))) # Char |-> (new_oksuf_i))
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values)
|--
  EX suf_values_2 : (List Int), EX oksuf_values_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i - 1)) ” &&
  “ ((i - 1) <= n) ” &&
  “ (((@Zlength Int) (pre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (okpre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (suf_values_2)) = ((n + 1) - (i - 1))) ” &&
  “ (((@Zlength Int) (oksuf_values_2)) = ((n + 1) - (i - 1))) ” &&
  “ (PrefixResidualState values pre_values okpre_values) ” &&
  “ (SuffixResidualState values ((i - 1) + 1) suf_values_2 oksuf_values_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values_2)))) -> ((((-1000000000) * ((n - (i - 1)) - q)) <= (Znth q suf_values_2 (0 : Int))) ∧ ((Znth q suf_values_2 (0 : Int)) <= (1000000000 * ((n - (i - 1)) - q))))) ”
  &&  (int64Array.seg_shape suf (0 : Int) ((i - 1) + 1))
  ** (int64Array.seg suf ((i - 1) + 1) (n + 2) suf_values_2)
  ** (charArray.seg_shape oksuf (0 : Int) ((i - 1) + 1))
  ** (charArray.seg oksuf ((i - 1) + 1) (n + 2) oksuf_values_2)
)

noncomputable def solver_entail_wit_11_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth n okpre_values (0 : Int)) = (0 : Int))) (PreH2 : (i < 1)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH10 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH11 : (((@Zlength Int) (suf_values)) = ((n + 1) - i))) (PreH12 : (((@Zlength Int) (oksuf_values)) = ((n + 1) - i))) (PreH13 : (PrefixResidualState values pre_values okpre_values)) (PreH14 : (SuffixResidualState values (i + 1) suf_values oksuf_values)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH16 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q)))))) ,
  (charArray.full okpre (n + 1) okpre_values)
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg_shape suf (0 : Int) (i + 1))
  ** (int64Array.seg suf (i + 1) (n + 2) suf_values)
  ** (charArray.seg_shape oksuf (0 : Int) (i + 1))
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values)
|--
  EX pre_values_2 : (List Int), EX okpre_values_2 : (List Int), EX suf_values_2 : (List Int), EX oksuf_values_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= n) ” &&
  “ (((@Zlength Int) (pre_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (okpre_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (suf_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (oksuf_values_2)) = (n + 1)) ” &&
  “ (PrefixResidualState values pre_values_2 okpre_values_2) ” &&
  “ (SuffixResidualState values 1 suf_values_2 oksuf_values_2) ” &&
  “ (CheckedSwapPrefix values pre_values_2 suf_values_2 okpre_values_2 oksuf_values_2 1) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= (1000000000 * k)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values_2 (0 : Int))) ∧ ((Znth q suf_values_2 (0 : Int)) <= (1000000000 * (n - q))))) ”
  &&  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values_2)
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (int64Array.seg suf 1 (n + 2) suf_values_2)
  ** (charArray.full okpre (n + 1) okpre_values_2)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values_2)
) ∨
(
forall (values : (List Int)) (n : Int) (suf : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth n okpre_values (0 : Int)) = (0 : Int))) (PreH2 : (i < 1)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH10 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH11 : (((@Zlength Int) (suf_values)) = ((n + 1) - i))) (PreH12 : (((@Zlength Int) (oksuf_values)) = ((n + 1) - i))) (PreH13 : (PrefixResidualState values pre_values okpre_values)) (PreH14 : (SuffixResidualState values (i + 1) suf_values oksuf_values)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH16 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q)))))) ,
  (int64Array.seg suf (i + 1) (n + 2) suf_values)
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values)
|--
  EX suf_values_2 : (List Int), EX oksuf_values_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= n) ” &&
  “ (((@Zlength Int) (pre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (okpre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (suf_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (oksuf_values_2)) = (n + 1)) ” &&
  “ (PrefixResidualState values pre_values okpre_values) ” &&
  “ (SuffixResidualState values 1 suf_values_2 oksuf_values_2) ” &&
  “ (CheckedSwapPrefix values pre_values suf_values_2 okpre_values oksuf_values_2 1) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values_2 (0 : Int))) ∧ ((Znth q suf_values_2 (0 : Int)) <= (1000000000 * (n - q))))) ”
  &&  (int64Array.seg suf 1 (n + 2) suf_values_2)
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values_2)
)

noncomputable def solver_entail_wit_11_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth n pre_values (0 : Int)) ≠ (0 : Int))) (PreH2 : ((Znth n okpre_values (0 : Int)) ≠ (0 : Int))) (PreH3 : (i < 1)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH11 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH12 : (((@Zlength Int) (suf_values)) = ((n + 1) - i))) (PreH13 : (((@Zlength Int) (oksuf_values)) = ((n + 1) - i))) (PreH14 : (PrefixResidualState values pre_values okpre_values)) (PreH15 : (SuffixResidualState values (i + 1) suf_values oksuf_values)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH17 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q)))))) ,
  (int64Array.full pre (n + 1) pre_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.seg_shape suf (0 : Int) (i + 1))
  ** (int64Array.seg suf (i + 1) (n + 2) suf_values)
  ** (charArray.seg_shape oksuf (0 : Int) (i + 1))
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values)
|--
  EX pre_values_2 : (List Int), EX okpre_values_2 : (List Int), EX suf_values_2 : (List Int), EX oksuf_values_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= n) ” &&
  “ (((@Zlength Int) (pre_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (okpre_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (suf_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (oksuf_values_2)) = (n + 1)) ” &&
  “ (PrefixResidualState values pre_values_2 okpre_values_2) ” &&
  “ (SuffixResidualState values 1 suf_values_2 oksuf_values_2) ” &&
  “ (CheckedSwapPrefix values pre_values_2 suf_values_2 okpre_values_2 oksuf_values_2 1) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= (1000000000 * k)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values_2 (0 : Int))) ∧ ((Znth q suf_values_2 (0 : Int)) <= (1000000000 * (n - q))))) ”
  &&  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values_2)
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (int64Array.seg suf 1 (n + 2) suf_values_2)
  ** (charArray.full okpre (n + 1) okpre_values_2)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values_2)
) ∨
(
forall (values : (List Int)) (n : Int) (suf : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth n pre_values (0 : Int)) ≠ (0 : Int))) (PreH2 : ((Znth n okpre_values (0 : Int)) ≠ (0 : Int))) (PreH3 : (i < 1)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH11 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH12 : (((@Zlength Int) (suf_values)) = ((n + 1) - i))) (PreH13 : (((@Zlength Int) (oksuf_values)) = ((n + 1) - i))) (PreH14 : (PrefixResidualState values pre_values okpre_values)) (PreH15 : (SuffixResidualState values (i + 1) suf_values oksuf_values)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH17 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q)))))) ,
  (int64Array.seg suf (i + 1) (n + 2) suf_values)
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values)
|--
  EX suf_values_2 : (List Int), EX oksuf_values_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= n) ” &&
  “ (((@Zlength Int) (pre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (okpre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (suf_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (oksuf_values_2)) = (n + 1)) ” &&
  “ (PrefixResidualState values pre_values okpre_values) ” &&
  “ (SuffixResidualState values 1 suf_values_2 oksuf_values_2) ” &&
  “ (CheckedSwapPrefix values pre_values suf_values_2 okpre_values oksuf_values_2 1) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values_2 (0 : Int))) ∧ ((Znth q suf_values_2 (0 : Int)) <= (1000000000 * (n - q))))) ”
  &&  (int64Array.seg suf 1 (n + 2) suf_values_2)
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values_2)
)

noncomputable def solver_entail_wit_12_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : (((Znth i ((0 : Int) :: values) (0 : Int)) - ((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int)))) ≠ (Znth ((i + 2) - 1) suf_values (0 : Int)))) (PreH2 : (((Znth i ((0 : Int) :: values) (0 : Int)) - ((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int)))) >= (0 : Int))) (PreH3 : (((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int))) >= (0 : Int))) (PreH4 : ((Znth ((i + 2) - 1) oksuf_values (0 : Int)) ≠ (0 : Int))) (PreH5 : ((Znth (i - 1) okpre_values (0 : Int)) ≠ (0 : Int))) (PreH6 : (i < n)) (PreH7 : (2 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH14 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH15 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH16 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH17 : (PrefixResidualState values pre_values okpre_values)) (PreH18 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH19 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH21 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  (int64Array.seg suf 1 (n + 2) suf_values)
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
|--
  EX pre_values_2 : (List Int), EX okpre_values_2 : (List Int), EX suf_values_2 : (List Int), EX oksuf_values_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (pre_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (okpre_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (suf_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (oksuf_values_2)) = (n + 1)) ” &&
  “ (PrefixResidualState values pre_values_2 okpre_values_2) ” &&
  “ (SuffixResidualState values 1 suf_values_2 oksuf_values_2) ” &&
  “ (CheckedSwapPrefix values pre_values_2 suf_values_2 okpre_values_2 oksuf_values_2 (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= (1000000000 * k)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values_2 (0 : Int))) ∧ ((Znth q suf_values_2 (0 : Int)) <= (1000000000 * (n - q))))) ”
  &&  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values_2)
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (int64Array.seg suf 1 (n + 2) suf_values_2)
  ** (charArray.full okpre (n + 1) okpre_values_2)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values_2)
) ∨
(
forall (values : (List Int)) (n : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : (((Znth i ((0 : Int) :: values) (0 : Int)) - ((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int)))) ≠ (Znth ((i + 2) - 1) suf_values (0 : Int)))) (PreH2 : (((Znth i ((0 : Int) :: values) (0 : Int)) - ((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int)))) >= (0 : Int))) (PreH3 : (((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int))) >= (0 : Int))) (PreH4 : ((Znth ((i + 2) - 1) oksuf_values (0 : Int)) ≠ (0 : Int))) (PreH5 : ((Znth (i - 1) okpre_values (0 : Int)) ≠ (0 : Int))) (PreH6 : (i < n)) (PreH7 : (2 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH14 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH15 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH16 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH17 : (PrefixResidualState values pre_values okpre_values)) (PreH18 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH19 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH21 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  TT && emp 
|--
  “ (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values (i + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_12_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : (((Znth i ((0 : Int) :: values) (0 : Int)) - ((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int)))) ≠ (Znth ((i + 2) - 1) suf_values (0 : Int)))) (PreH2 : (((Znth i ((0 : Int) :: values) (0 : Int)) - ((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int)))) >= (0 : Int))) (PreH3 : (((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int))) >= (0 : Int))) (PreH4 : ((Znth ((i + 2) - 1) oksuf_values (0 : Int)) ≠ (0 : Int))) (PreH5 : ((Znth (i - 1) okpre_values (0 : Int)) ≠ (0 : Int))) (PreH6 : (i < n)) (PreH7 : (2 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH14 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH15 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH16 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH17 : (PrefixResidualState values pre_values okpre_values)) (PreH18 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH19 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH21 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values (i + 1))

noncomputable def solver_entail_wit_12_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (i - 1) okpre_values (0 : Int)) = (0 : Int))) (PreH2 : (i < n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH10 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH11 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH12 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH13 : (PrefixResidualState values pre_values okpre_values)) (PreH14 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH15 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH17 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  (charArray.full okpre (n + 1) okpre_values)
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (int64Array.seg suf 1 (n + 2) suf_values)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values)
|--
  EX pre_values_2 : (List Int), EX okpre_values_2 : (List Int), EX suf_values_2 : (List Int), EX oksuf_values_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (pre_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (okpre_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (suf_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (oksuf_values_2)) = (n + 1)) ” &&
  “ (PrefixResidualState values pre_values_2 okpre_values_2) ” &&
  “ (SuffixResidualState values 1 suf_values_2 oksuf_values_2) ” &&
  “ (CheckedSwapPrefix values pre_values_2 suf_values_2 okpre_values_2 oksuf_values_2 (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= (1000000000 * k)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values_2 (0 : Int))) ∧ ((Znth q suf_values_2 (0 : Int)) <= (1000000000 * (n - q))))) ”
  &&  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values_2)
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (int64Array.seg suf 1 (n + 2) suf_values_2)
  ** (charArray.full okpre (n + 1) okpre_values_2)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values_2)
) ∨
(
forall (values : (List Int)) (n : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (i - 1) okpre_values (0 : Int)) = (0 : Int))) (PreH2 : (i < n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH10 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH11 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH12 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH13 : (PrefixResidualState values pre_values okpre_values)) (PreH14 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH15 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH17 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  TT && emp 
|--
  “ (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values (i + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_12_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (i - 1) okpre_values (0 : Int)) = (0 : Int))) (PreH2 : (i < n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH10 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH11 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH12 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH13 : (PrefixResidualState values pre_values okpre_values)) (PreH14 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH15 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH17 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values (i + 1))

noncomputable def solver_entail_wit_12_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth ((i + 2) - 1) oksuf_values (0 : Int)) = (0 : Int))) (PreH2 : ((Znth (i - 1) okpre_values (0 : Int)) ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH11 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH12 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH13 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH14 : (PrefixResidualState values pre_values okpre_values)) (PreH15 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH16 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH18 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  (charArray.seg oksuf 1 (n + 2) oksuf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (int64Array.seg suf 1 (n + 2) suf_values)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
|--
  EX pre_values_2 : (List Int), EX okpre_values_2 : (List Int), EX suf_values_2 : (List Int), EX oksuf_values_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (pre_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (okpre_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (suf_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (oksuf_values_2)) = (n + 1)) ” &&
  “ (PrefixResidualState values pre_values_2 okpre_values_2) ” &&
  “ (SuffixResidualState values 1 suf_values_2 oksuf_values_2) ” &&
  “ (CheckedSwapPrefix values pre_values_2 suf_values_2 okpre_values_2 oksuf_values_2 (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= (1000000000 * k)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values_2 (0 : Int))) ∧ ((Znth q suf_values_2 (0 : Int)) <= (1000000000 * (n - q))))) ”
  &&  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values_2)
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (int64Array.seg suf 1 (n + 2) suf_values_2)
  ** (charArray.full okpre (n + 1) okpre_values_2)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values_2)
) ∨
(
forall (values : (List Int)) (n : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth ((i + 2) - 1) oksuf_values (0 : Int)) = (0 : Int))) (PreH2 : ((Znth (i - 1) okpre_values (0 : Int)) ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH11 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH12 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH13 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH14 : (PrefixResidualState values pre_values okpre_values)) (PreH15 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH16 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH18 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  TT && emp 
|--
  “ (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values (i + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_12_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth ((i + 2) - 1) oksuf_values (0 : Int)) = (0 : Int))) (PreH2 : ((Znth (i - 1) okpre_values (0 : Int)) ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH11 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH12 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH13 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH14 : (PrefixResidualState values pre_values okpre_values)) (PreH15 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH16 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH18 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values (i + 1))

noncomputable def solver_entail_wit_12_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : (((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int))) < (0 : Int))) (PreH2 : ((Znth ((i + 2) - 1) oksuf_values (0 : Int)) ≠ (0 : Int))) (PreH3 : ((Znth (i - 1) okpre_values (0 : Int)) ≠ (0 : Int))) (PreH4 : (i < n)) (PreH5 : (2 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : (1 <= i)) (PreH10 : (i <= n)) (PreH11 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH12 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH13 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH14 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH15 : (PrefixResidualState values pre_values okpre_values)) (PreH16 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH17 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH19 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (int64Array.seg suf 1 (n + 2) suf_values)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
|--
  EX pre_values_2 : (List Int), EX okpre_values_2 : (List Int), EX suf_values_2 : (List Int), EX oksuf_values_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (pre_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (okpre_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (suf_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (oksuf_values_2)) = (n + 1)) ” &&
  “ (PrefixResidualState values pre_values_2 okpre_values_2) ” &&
  “ (SuffixResidualState values 1 suf_values_2 oksuf_values_2) ” &&
  “ (CheckedSwapPrefix values pre_values_2 suf_values_2 okpre_values_2 oksuf_values_2 (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= (1000000000 * k)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values_2 (0 : Int))) ∧ ((Znth q suf_values_2 (0 : Int)) <= (1000000000 * (n - q))))) ”
  &&  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values_2)
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (int64Array.seg suf 1 (n + 2) suf_values_2)
  ** (charArray.full okpre (n + 1) okpre_values_2)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values_2)
) ∨
(
forall (values : (List Int)) (n : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : (((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int))) < (0 : Int))) (PreH2 : ((Znth ((i + 2) - 1) oksuf_values (0 : Int)) ≠ (0 : Int))) (PreH3 : ((Znth (i - 1) okpre_values (0 : Int)) ≠ (0 : Int))) (PreH4 : (i < n)) (PreH5 : (2 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : (1 <= i)) (PreH10 : (i <= n)) (PreH11 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH12 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH13 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH14 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH15 : (PrefixResidualState values pre_values okpre_values)) (PreH16 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH17 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH19 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  TT && emp 
|--
  “ (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values (i + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_12_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : (((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int))) < (0 : Int))) (PreH2 : ((Znth ((i + 2) - 1) oksuf_values (0 : Int)) ≠ (0 : Int))) (PreH3 : ((Znth (i - 1) okpre_values (0 : Int)) ≠ (0 : Int))) (PreH4 : (i < n)) (PreH5 : (2 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : (1 <= i)) (PreH10 : (i <= n)) (PreH11 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH12 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH13 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH14 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH15 : (PrefixResidualState values pre_values okpre_values)) (PreH16 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH17 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH19 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values (i + 1))

noncomputable def solver_entail_wit_12_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : (((Znth i ((0 : Int) :: values) (0 : Int)) - ((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int)))) < (0 : Int))) (PreH2 : (((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int))) >= (0 : Int))) (PreH3 : ((Znth ((i + 2) - 1) oksuf_values (0 : Int)) ≠ (0 : Int))) (PreH4 : ((Znth (i - 1) okpre_values (0 : Int)) ≠ (0 : Int))) (PreH5 : (i < n)) (PreH6 : (2 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH13 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH14 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH15 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH16 : (PrefixResidualState values pre_values okpre_values)) (PreH17 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH18 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH20 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (int64Array.seg suf 1 (n + 2) suf_values)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
|--
  EX pre_values_2 : (List Int), EX okpre_values_2 : (List Int), EX suf_values_2 : (List Int), EX oksuf_values_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (pre_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (okpre_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (suf_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (oksuf_values_2)) = (n + 1)) ” &&
  “ (PrefixResidualState values pre_values_2 okpre_values_2) ” &&
  “ (SuffixResidualState values 1 suf_values_2 oksuf_values_2) ” &&
  “ (CheckedSwapPrefix values pre_values_2 suf_values_2 okpre_values_2 oksuf_values_2 (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= (1000000000 * k)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values_2 (0 : Int))) ∧ ((Znth q suf_values_2 (0 : Int)) <= (1000000000 * (n - q))))) ”
  &&  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values_2)
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (int64Array.seg suf 1 (n + 2) suf_values_2)
  ** (charArray.full okpre (n + 1) okpre_values_2)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values_2)
) ∨
(
forall (values : (List Int)) (n : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : (((Znth i ((0 : Int) :: values) (0 : Int)) - ((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int)))) < (0 : Int))) (PreH2 : (((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int))) >= (0 : Int))) (PreH3 : ((Znth ((i + 2) - 1) oksuf_values (0 : Int)) ≠ (0 : Int))) (PreH4 : ((Znth (i - 1) okpre_values (0 : Int)) ≠ (0 : Int))) (PreH5 : (i < n)) (PreH6 : (2 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH13 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH14 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH15 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH16 : (PrefixResidualState values pre_values okpre_values)) (PreH17 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH18 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH20 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  TT && emp 
|--
  “ (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values (i + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_12_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : (((Znth i ((0 : Int) :: values) (0 : Int)) - ((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int)))) < (0 : Int))) (PreH2 : (((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int))) >= (0 : Int))) (PreH3 : ((Znth ((i + 2) - 1) oksuf_values (0 : Int)) ≠ (0 : Int))) (PreH4 : ((Znth (i - 1) okpre_values (0 : Int)) ≠ (0 : Int))) (PreH5 : (i < n)) (PreH6 : (2 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH13 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH14 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH15 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH16 : (PrefixResidualState values pre_values okpre_values)) (PreH17 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH18 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH20 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values (i + 1))

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH10 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH11 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH12 : (PrefixResidualState values pre_values okpre_values)) (PreH13 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH14 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH16 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (int64Array.seg suf 1 (n + 2) suf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values)
|--
  “ (Spec values (0 : Int)) ”
  &&  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full_shape pre (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.full_shape okpre (n + 1))
  ** (charArray.full_shape oksuf (n + 2))
) ∨
(
forall (values : (List Int)) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH10 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH11 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH12 : (PrefixResidualState values pre_values okpre_values)) (PreH13 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH14 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH16 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (int64Array.seg suf 1 (n + 2) suf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values)
|--
  “ (Spec values (0 : Int)) ”
  &&  (int64Array.full_shape pre (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.full_shape okpre (n + 1))
  ** (charArray.full_shape oksuf (n + 2))
)

noncomputable def solver_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH10 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH11 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH12 : (PrefixResidualState values pre_values okpre_values)) (PreH13 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH14 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH16 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (int64Array.seg suf 1 (n + 2) suf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values)
|--
  “ (Spec values (0 : Int)) ”

noncomputable def solver_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH10 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH11 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH12 : (PrefixResidualState values pre_values okpre_values)) (PreH13 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH14 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH16 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (int64Array.seg suf 1 (n + 2) suf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values)
|--
  (int64Array.full_shape pre (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.full_shape okpre (n + 1))
  ** (charArray.full_shape oksuf (n + 2))

noncomputable def solver_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : (((Znth i ((0 : Int) :: values) (0 : Int)) - ((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int)))) = (Znth ((i + 2) - 1) suf_values (0 : Int)))) (PreH2 : (((Znth i ((0 : Int) :: values) (0 : Int)) - ((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int)))) >= (0 : Int))) (PreH3 : (((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int))) >= (0 : Int))) (PreH4 : ((Znth ((i + 2) - 1) oksuf_values (0 : Int)) ≠ (0 : Int))) (PreH5 : ((Znth (i - 1) okpre_values (0 : Int)) ≠ (0 : Int))) (PreH6 : (i < n)) (PreH7 : (2 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH14 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH15 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH16 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH17 : (PrefixResidualState values pre_values okpre_values)) (PreH18 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH19 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH21 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  (int64Array.seg suf 1 (n + 2) suf_values)
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
|--
  “ (Spec values 1) ”
  &&  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full_shape pre (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.full_shape okpre (n + 1))
  ** (charArray.full_shape oksuf (n + 2))
) ∨
(
forall (values : (List Int)) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : (((Znth i ((0 : Int) :: values) (0 : Int)) - ((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int)))) = (Znth ((i + 2) - 1) suf_values (0 : Int)))) (PreH2 : (((Znth i ((0 : Int) :: values) (0 : Int)) - ((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int)))) >= (0 : Int))) (PreH3 : (((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int))) >= (0 : Int))) (PreH4 : ((Znth ((i + 2) - 1) oksuf_values (0 : Int)) ≠ (0 : Int))) (PreH5 : ((Znth (i - 1) okpre_values (0 : Int)) ≠ (0 : Int))) (PreH6 : (i < n)) (PreH7 : (2 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH14 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH15 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH16 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH17 : (PrefixResidualState values pre_values okpre_values)) (PreH18 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH19 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH21 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  (int64Array.seg suf 1 (n + 2) suf_values)
  ** (int64Array.full pre (n + 1) pre_values)
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
|--
  “ (Spec values 1) ”
  &&  (int64Array.full_shape pre (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.full_shape okpre (n + 1))
  ** (charArray.full_shape oksuf (n + 2))
)

noncomputable def solver_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : (((Znth i ((0 : Int) :: values) (0 : Int)) - ((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int)))) = (Znth ((i + 2) - 1) suf_values (0 : Int)))) (PreH2 : (((Znth i ((0 : Int) :: values) (0 : Int)) - ((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int)))) >= (0 : Int))) (PreH3 : (((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int))) >= (0 : Int))) (PreH4 : ((Znth ((i + 2) - 1) oksuf_values (0 : Int)) ≠ (0 : Int))) (PreH5 : ((Znth (i - 1) okpre_values (0 : Int)) ≠ (0 : Int))) (PreH6 : (i < n)) (PreH7 : (2 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH14 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH15 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH16 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH17 : (PrefixResidualState values pre_values okpre_values)) (PreH18 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH19 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH21 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  (int64Array.seg suf 1 (n + 2) suf_values)
  ** (int64Array.full pre (n + 1) pre_values)
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
|--
  “ (Spec values 1) ”

noncomputable def solver_return_wit_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : (((Znth i ((0 : Int) :: values) (0 : Int)) - ((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int)))) = (Znth ((i + 2) - 1) suf_values (0 : Int)))) (PreH2 : (((Znth i ((0 : Int) :: values) (0 : Int)) - ((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int)))) >= (0 : Int))) (PreH3 : (((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int))) >= (0 : Int))) (PreH4 : ((Znth ((i + 2) - 1) oksuf_values (0 : Int)) ≠ (0 : Int))) (PreH5 : ((Znth (i - 1) okpre_values (0 : Int)) ≠ (0 : Int))) (PreH6 : (i < n)) (PreH7 : (2 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH14 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH15 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH16 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH17 : (PrefixResidualState values pre_values okpre_values)) (PreH18 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH19 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH21 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  (int64Array.seg suf 1 (n + 2) suf_values)
  ** (int64Array.full pre (n + 1) pre_values)
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
|--
  (int64Array.full_shape pre (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.full_shape okpre (n + 1))
  ** (charArray.full_shape oksuf (n + 2))

noncomputable def solver_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth n pre_values (0 : Int)) = (0 : Int))) (PreH2 : ((Znth n okpre_values (0 : Int)) ≠ (0 : Int))) (PreH3 : (i < 1)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH11 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH12 : (((@Zlength Int) (suf_values)) = ((n + 1) - i))) (PreH13 : (((@Zlength Int) (oksuf_values)) = ((n + 1) - i))) (PreH14 : (PrefixResidualState values pre_values okpre_values)) (PreH15 : (SuffixResidualState values (i + 1) suf_values oksuf_values)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH17 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q)))))) ,
  (int64Array.full pre (n + 1) pre_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.seg_shape suf (0 : Int) (i + 1))
  ** (int64Array.seg suf (i + 1) (n + 2) suf_values)
  ** (charArray.seg_shape oksuf (0 : Int) (i + 1))
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values)
|--
  “ (Spec values 1) ”
  &&  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full_shape pre (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.full_shape okpre (n + 1))
  ** (charArray.full_shape oksuf (n + 2))
) ∨
(
forall (values : (List Int)) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth n pre_values (0 : Int)) = (0 : Int))) (PreH2 : ((Znth n okpre_values (0 : Int)) ≠ (0 : Int))) (PreH3 : (i < 1)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH11 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH12 : (((@Zlength Int) (suf_values)) = ((n + 1) - i))) (PreH13 : (((@Zlength Int) (oksuf_values)) = ((n + 1) - i))) (PreH14 : (PrefixResidualState values pre_values okpre_values)) (PreH15 : (SuffixResidualState values (i + 1) suf_values oksuf_values)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH17 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q)))))) ,
  (int64Array.full pre (n + 1) pre_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (int64Array.seg_shape suf (0 : Int) (i + 1))
  ** (int64Array.seg suf (i + 1) (n + 2) suf_values)
  ** (charArray.seg_shape oksuf (0 : Int) (i + 1))
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values)
|--
  “ (Spec values 1) ”
  &&  (int64Array.full_shape pre (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.full_shape okpre (n + 1))
  ** (charArray.full_shape oksuf (n + 2))
)

noncomputable def solver_return_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth n pre_values (0 : Int)) = (0 : Int))) (PreH2 : ((Znth n okpre_values (0 : Int)) ≠ (0 : Int))) (PreH3 : (i < 1)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH11 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH12 : (((@Zlength Int) (suf_values)) = ((n + 1) - i))) (PreH13 : (((@Zlength Int) (oksuf_values)) = ((n + 1) - i))) (PreH14 : (PrefixResidualState values pre_values okpre_values)) (PreH15 : (SuffixResidualState values (i + 1) suf_values oksuf_values)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH17 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q)))))) ,
  (int64Array.full pre (n + 1) pre_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (int64Array.seg_shape suf (0 : Int) (i + 1))
  ** (int64Array.seg suf (i + 1) (n + 2) suf_values)
  ** (charArray.seg_shape oksuf (0 : Int) (i + 1))
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values)
|--
  “ (Spec values 1) ”

noncomputable def solver_return_wit_3_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth n pre_values (0 : Int)) = (0 : Int))) (PreH2 : ((Znth n okpre_values (0 : Int)) ≠ (0 : Int))) (PreH3 : (i < 1)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH11 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH12 : (((@Zlength Int) (suf_values)) = ((n + 1) - i))) (PreH13 : (((@Zlength Int) (oksuf_values)) = ((n + 1) - i))) (PreH14 : (PrefixResidualState values pre_values okpre_values)) (PreH15 : (SuffixResidualState values (i + 1) suf_values oksuf_values)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH17 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q)))))) ,
  (int64Array.full pre (n + 1) pre_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (int64Array.seg_shape suf (0 : Int) (i + 1))
  ** (int64Array.seg suf (i + 1) (n + 2) suf_values)
  ** (charArray.seg_shape oksuf (0 : Int) (i + 1))
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values)
|--
  (int64Array.full_shape pre (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.full_shape okpre (n + 1))
  ** (charArray.full_shape oksuf (n + 2))

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (old_pre_i : Int) (old_okpre_i : Int) (i : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Int) (pre_values)) = i)) (PreH8 : (((@Zlength Int) (okpre_values)) = i)) (PreH9 : (PrefixResidualState values pre_values okpre_values)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) ,
  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.seg pre (0 : Int) i pre_values)
  ** (((pre + (i * sizeof(INT64)))) # Int64 |-> (old_pre_i))
  ** (int64Array.missing_i_shape pre i i (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.seg okpre (0 : Int) i okpre_values)
  ** (((okpre + (i * sizeof(CHAR)))) # Char |-> (old_okpre_i))
  ** (charArray.missing_i_shape okpre i i (n + 1))
  ** (charArray.full_shape oksuf (n + 2))
|--
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (pre_values)) = i) ” &&
  “ (((@Zlength Int) (okpre_values)) = i) ” &&
  “ (PrefixResidualState values pre_values okpre_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k)))) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64 |-> ((Znth i ((0 : Int) :: values) (0 : Int))))
  ** (int64Array.missing_i a i (0 : Int) (n + 1) ((0 : Int) :: values))
  ** (int64Array.seg pre (0 : Int) i pre_values)
  ** (((pre + (i * sizeof(INT64)))) # Int64 |-> (old_pre_i))
  ** (int64Array.missing_i_shape pre i i (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.seg okpre (0 : Int) i okpre_values)
  ** (((okpre + (i * sizeof(CHAR)))) # Char |-> (old_okpre_i))
  ** (charArray.missing_i_shape okpre i i (n + 1))
  ** (charArray.full_shape oksuf (n + 2))

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (old_pre_i : Int) (old_okpre_i : Int) (i : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Int) (pre_values)) = i)) (PreH8 : (((@Zlength Int) (okpre_values)) = i)) (PreH9 : (PrefixResidualState values pre_values okpre_values)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) ,
  (int64Array.seg pre (0 : Int) (i + 1) (pre_values ++ (old_pre_i :: (@List.nil Int))))
  ** (charArray.seg okpre (0 : Int) (i + 1) (okpre_values ++ (old_okpre_i :: (@List.nil Int))))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.missing_i_shape pre i i (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.missing_i_shape okpre i i (n + 1))
  ** (charArray.full_shape oksuf (n + 2))
|--
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (pre_values)) = i) ” &&
  “ (((@Zlength Int) (okpre_values)) = i) ” &&
  “ (PrefixResidualState values pre_values okpre_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k)))) ”
  &&  (((pre + ((i - 1) * sizeof(INT64)))) # Int64 |-> ((Znth ((i - 1) - (0 : Int)) (pre_values ++ (old_pre_i :: (@List.nil Int))) (0 : Int))))
  ** (int64Array.missing_i pre (i - 1) (0 : Int) (i + 1) (pre_values ++ (old_pre_i :: (@List.nil Int))))
  ** (charArray.seg okpre (0 : Int) (i + 1) (okpre_values ++ (old_okpre_i :: (@List.nil Int))))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.missing_i_shape pre i i (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.missing_i_shape okpre i i (n + 1))
  ** (charArray.full_shape oksuf (n + 2))

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (old_pre_i : Int) (old_okpre_i : Int) (i : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Int) (pre_values)) = i)) (PreH8 : (((@Zlength Int) (okpre_values)) = i)) (PreH9 : (PrefixResidualState values pre_values okpre_values)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) ,
  (int64Array.seg pre (0 : Int) (i + 1) (pre_values ++ (old_pre_i :: (@List.nil Int))))
  ** (charArray.seg okpre (0 : Int) (i + 1) (okpre_values ++ (old_okpre_i :: (@List.nil Int))))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.missing_i_shape pre i i (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.missing_i_shape okpre i i (n + 1))
  ** (charArray.full_shape oksuf (n + 2))
|--
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (pre_values)) = i) ” &&
  “ (((@Zlength Int) (okpre_values)) = i) ” &&
  “ (PrefixResidualState values pre_values okpre_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k)))) ”
  &&  (((pre + (i * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i pre i (0 : Int) (i + 1) (pre_values ++ (old_pre_i :: (@List.nil Int))))
  ** (charArray.seg okpre (0 : Int) (i + 1) (okpre_values ++ (old_okpre_i :: (@List.nil Int))))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.missing_i_shape pre i i (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.missing_i_shape okpre i i (n + 1))
  ** (charArray.full_shape oksuf (n + 2))

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (old_pre_i : Int) (old_okpre_i : Int) (i : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Int) (pre_values)) = i)) (PreH8 : (((@Zlength Int) (okpre_values)) = i)) (PreH9 : (PrefixResidualState values pre_values okpre_values)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) ,
  (int64Array.full pre (i + 1) ((@replace_Znth Int) (i) (((Znth i ((0 : Int) :: values) (0 : Int)) - (Znth ((i - 1) - (0 : Int)) (pre_values ++ (old_pre_i :: (@List.nil Int))) (0 : Int)))) ((pre_values ++ (old_pre_i :: (@List.nil Int))))))
  ** (charArray.seg okpre (0 : Int) (i + 1) (okpre_values ++ (old_okpre_i :: (@List.nil Int))))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.missing_i_shape pre i i (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.missing_i_shape okpre i i (n + 1))
  ** (charArray.full_shape oksuf (n + 2))
|--
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (pre_values)) = i) ” &&
  “ (((@Zlength Int) (okpre_values)) = i) ” &&
  “ (PrefixResidualState values pre_values okpre_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k)))) ”
  &&  (((okpre + ((i - 1) * sizeof(CHAR)))) # Char |-> ((Znth ((i - 1) - (0 : Int)) (okpre_values ++ (old_okpre_i :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i okpre (i - 1) (0 : Int) (i + 1) (okpre_values ++ (old_okpre_i :: (@List.nil Int))))
  ** (int64Array.full pre (i + 1) ((@replace_Znth Int) (i) (((Znth i ((0 : Int) :: values) (0 : Int)) - (Znth ((i - 1) - (0 : Int)) (pre_values ++ (old_pre_i :: (@List.nil Int))) (0 : Int)))) ((pre_values ++ (old_pre_i :: (@List.nil Int))))))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.missing_i_shape pre i i (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.missing_i_shape okpre i i (n + 1))
  ** (charArray.full_shape oksuf (n + 2))

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (old_pre_i : Int) (old_okpre_i : Int) (i : Int) ,
forall (PreH1 : ((Znth ((i - 1) - (0 : Int)) (okpre_values ++ (old_okpre_i :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (pre_values)) = i)) (PreH9 : (((@Zlength Int) (okpre_values)) = i)) (PreH10 : (PrefixResidualState values pre_values okpre_values)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) ,
  (charArray.seg okpre (0 : Int) (i + 1) (okpre_values ++ (old_okpre_i :: (@List.nil Int))))
  ** (int64Array.full pre (i + 1) ((@replace_Znth Int) (i) (((Znth i ((0 : Int) :: values) (0 : Int)) - (Znth ((i - 1) - (0 : Int)) (pre_values ++ (old_pre_i :: (@List.nil Int))) (0 : Int)))) ((pre_values ++ (old_pre_i :: (@List.nil Int))))))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.missing_i_shape pre i i (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.missing_i_shape okpre i i (n + 1))
  ** (charArray.full_shape oksuf (n + 2))
|--
  “ ((Znth ((i - 1) - (0 : Int)) (okpre_values ++ (old_okpre_i :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (pre_values)) = i) ” &&
  “ (((@Zlength Int) (okpre_values)) = i) ” &&
  “ (PrefixResidualState values pre_values okpre_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k)))) ”
  &&  (((pre + (i * sizeof(INT64)))) # Int64 |-> ((Znth i ((@replace_Znth Int) (i) (((Znth i ((0 : Int) :: values) (0 : Int)) - (Znth ((i - 1) - (0 : Int)) (pre_values ++ (old_pre_i :: (@List.nil Int))) (0 : Int)))) ((pre_values ++ (old_pre_i :: (@List.nil Int))))) (0 : Int))))
  ** (int64Array.missing_i pre i (0 : Int) (i + 1) ((@replace_Znth Int) (i) (((Znth i ((0 : Int) :: values) (0 : Int)) - (Znth ((i - 1) - (0 : Int)) (pre_values ++ (old_pre_i :: (@List.nil Int))) (0 : Int)))) ((pre_values ++ (old_pre_i :: (@List.nil Int))))))
  ** (charArray.seg okpre (0 : Int) (i + 1) (okpre_values ++ (old_okpre_i :: (@List.nil Int))))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.missing_i_shape pre i i (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.missing_i_shape okpre i i (n + 1))
  ** (charArray.full_shape oksuf (n + 2))

noncomputable def solver_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (old_pre_i : Int) (old_okpre_i : Int) (i : Int) ,
forall (PreH1 : ((Znth ((i - 1) - (0 : Int)) (okpre_values ++ (old_okpre_i :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (pre_values)) = i)) (PreH9 : (((@Zlength Int) (okpre_values)) = i)) (PreH10 : (PrefixResidualState values pre_values okpre_values)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) ,
  (charArray.seg okpre (0 : Int) (i + 1) (okpre_values ++ (old_okpre_i :: (@List.nil Int))))
  ** (int64Array.full pre (i + 1) ((@replace_Znth Int) (i) (((Znth i ((0 : Int) :: values) (0 : Int)) - (Znth ((i - 1) - (0 : Int)) (pre_values ++ (old_pre_i :: (@List.nil Int))) (0 : Int)))) ((pre_values ++ (old_pre_i :: (@List.nil Int))))))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.missing_i_shape pre i i (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.missing_i_shape okpre i i (n + 1))
  ** (charArray.full_shape oksuf (n + 2))
|--
  “ ((Znth ((i - 1) - (0 : Int)) (okpre_values ++ (old_okpre_i :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (pre_values)) = i) ” &&
  “ (((@Zlength Int) (okpre_values)) = i) ” &&
  “ (PrefixResidualState values pre_values okpre_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k)))) ”
  &&  (((okpre + (i * sizeof(CHAR)))) # Char |->_)
  ** (charArray.missing_i okpre i (0 : Int) (i + 1) (okpre_values ++ (old_okpre_i :: (@List.nil Int))))
  ** (int64Array.full pre (i + 1) ((@replace_Znth Int) (i) (((Znth i ((0 : Int) :: values) (0 : Int)) - (Znth ((i - 1) - (0 : Int)) (pre_values ++ (old_pre_i :: (@List.nil Int))) (0 : Int)))) ((pre_values ++ (old_pre_i :: (@List.nil Int))))))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.missing_i_shape pre i i (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.missing_i_shape okpre i i (n + 1))
  ** (charArray.full_shape oksuf (n + 2))

noncomputable def solver_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (old_pre_i : Int) (old_okpre_i : Int) (i : Int) ,
forall (PreH1 : ((Znth i ((@replace_Znth Int) (i) (((Znth i ((0 : Int) :: values) (0 : Int)) - (Znth ((i - 1) - (0 : Int)) (pre_values ++ (old_pre_i :: (@List.nil Int))) (0 : Int)))) ((pre_values ++ (old_pre_i :: (@List.nil Int))))) (0 : Int)) >= (0 : Int))) (PreH2 : ((Znth ((i - 1) - (0 : Int)) (okpre_values ++ (old_okpre_i :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (pre_values)) = i)) (PreH10 : (((@Zlength Int) (okpre_values)) = i)) (PreH11 : (PrefixResidualState values pre_values okpre_values)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) ,
  (int64Array.full pre (i + 1) ((@replace_Znth Int) (i) (((Znth i ((0 : Int) :: values) (0 : Int)) - (Znth ((i - 1) - (0 : Int)) (pre_values ++ (old_pre_i :: (@List.nil Int))) (0 : Int)))) ((pre_values ++ (old_pre_i :: (@List.nil Int))))))
  ** (charArray.seg okpre (0 : Int) (i + 1) (okpre_values ++ (old_okpre_i :: (@List.nil Int))))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.missing_i_shape pre i i (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.missing_i_shape okpre i i (n + 1))
  ** (charArray.full_shape oksuf (n + 2))
|--
  “ ((Znth i ((@replace_Znth Int) (i) (((Znth i ((0 : Int) :: values) (0 : Int)) - (Znth ((i - 1) - (0 : Int)) (pre_values ++ (old_pre_i :: (@List.nil Int))) (0 : Int)))) ((pre_values ++ (old_pre_i :: (@List.nil Int))))) (0 : Int)) >= (0 : Int)) ” &&
  “ ((Znth ((i - 1) - (0 : Int)) (okpre_values ++ (old_okpre_i :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (pre_values)) = i) ” &&
  “ (((@Zlength Int) (okpre_values)) = i) ” &&
  “ (PrefixResidualState values pre_values okpre_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k)))) ”
  &&  (((okpre + (i * sizeof(CHAR)))) # Char |->_)
  ** (charArray.missing_i okpre i (0 : Int) (i + 1) (okpre_values ++ (old_okpre_i :: (@List.nil Int))))
  ** (int64Array.full pre (i + 1) ((@replace_Znth Int) (i) (((Znth i ((0 : Int) :: values) (0 : Int)) - (Znth ((i - 1) - (0 : Int)) (pre_values ++ (old_pre_i :: (@List.nil Int))) (0 : Int)))) ((pre_values ++ (old_pre_i :: (@List.nil Int))))))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.missing_i_shape pre i i (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.missing_i_shape okpre i i (n + 1))
  ** (charArray.full_shape oksuf (n + 2))

noncomputable def solver_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (old_pre_i : Int) (old_okpre_i : Int) (i : Int) ,
forall (PreH1 : ((Znth i ((@replace_Znth Int) (i) (((Znth i ((0 : Int) :: values) (0 : Int)) - (Znth ((i - 1) - (0 : Int)) (pre_values ++ (old_pre_i :: (@List.nil Int))) (0 : Int)))) ((pre_values ++ (old_pre_i :: (@List.nil Int))))) (0 : Int)) < (0 : Int))) (PreH2 : ((Znth ((i - 1) - (0 : Int)) (okpre_values ++ (old_okpre_i :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (pre_values)) = i)) (PreH10 : (((@Zlength Int) (okpre_values)) = i)) (PreH11 : (PrefixResidualState values pre_values okpre_values)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) ,
  (int64Array.full pre (i + 1) ((@replace_Znth Int) (i) (((Znth i ((0 : Int) :: values) (0 : Int)) - (Znth ((i - 1) - (0 : Int)) (pre_values ++ (old_pre_i :: (@List.nil Int))) (0 : Int)))) ((pre_values ++ (old_pre_i :: (@List.nil Int))))))
  ** (charArray.seg okpre (0 : Int) (i + 1) (okpre_values ++ (old_okpre_i :: (@List.nil Int))))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.missing_i_shape pre i i (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.missing_i_shape okpre i i (n + 1))
  ** (charArray.full_shape oksuf (n + 2))
|--
  “ ((Znth i ((@replace_Znth Int) (i) (((Znth i ((0 : Int) :: values) (0 : Int)) - (Znth ((i - 1) - (0 : Int)) (pre_values ++ (old_pre_i :: (@List.nil Int))) (0 : Int)))) ((pre_values ++ (old_pre_i :: (@List.nil Int))))) (0 : Int)) < (0 : Int)) ” &&
  “ ((Znth ((i - 1) - (0 : Int)) (okpre_values ++ (old_okpre_i :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (pre_values)) = i) ” &&
  “ (((@Zlength Int) (okpre_values)) = i) ” &&
  “ (PrefixResidualState values pre_values okpre_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k)))) ”
  &&  (((okpre + (i * sizeof(CHAR)))) # Char |->_)
  ** (charArray.missing_i okpre i (0 : Int) (i + 1) (okpre_values ++ (old_okpre_i :: (@List.nil Int))))
  ** (int64Array.full pre (i + 1) ((@replace_Znth Int) (i) (((Znth i ((0 : Int) :: values) (0 : Int)) - (Znth ((i - 1) - (0 : Int)) (pre_values ++ (old_pre_i :: (@List.nil Int))) (0 : Int)))) ((pre_values ++ (old_pre_i :: (@List.nil Int))))))
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.missing_i_shape pre i i (n + 1))
  ** (int64Array.full_shape suf (n + 2))
  ** (charArray.missing_i_shape okpre i i (n + 1))
  ** (charArray.full_shape oksuf (n + 2))

noncomputable def solver_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (suf_prefix : (List Int)) (oksuf_prefix : (List Int)) (i : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH8 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (suf_values)) = ((n + 1) - i))) (PreH10 : (((@Zlength Int) (oksuf_values)) = ((n + 1) - i))) (PreH11 : (((@Zlength Int) (suf_prefix)) = (i + 1))) (PreH12 : (((@Zlength Int) (oksuf_prefix)) = (i + 1))) (PreH13 : (PrefixResidualState values pre_values okpre_values)) (PreH14 : (SuffixResidualState values (i + 1) suf_values oksuf_values)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH16 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q)))))) ,
  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg suf (0 : Int) (i + 1) suf_prefix)
  ** (int64Array.seg suf (i + 1) (n + 2) suf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (charArray.seg oksuf (0 : Int) (i + 1) oksuf_prefix)
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values)
|--
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (pre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (okpre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (suf_values)) = ((n + 1) - i)) ” &&
  “ (((@Zlength Int) (oksuf_values)) = ((n + 1) - i)) ” &&
  “ (((@Zlength Int) (suf_prefix)) = (i + 1)) ” &&
  “ (((@Zlength Int) (oksuf_prefix)) = (i + 1)) ” &&
  “ (PrefixResidualState values pre_values okpre_values) ” &&
  “ (SuffixResidualState values (i + 1) suf_values oksuf_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q))))) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64 |-> ((Znth i ((0 : Int) :: values) (0 : Int))))
  ** (int64Array.missing_i a i (0 : Int) (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg suf (0 : Int) (i + 1) suf_prefix)
  ** (int64Array.seg suf (i + 1) (n + 2) suf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (charArray.seg oksuf (0 : Int) (i + 1) oksuf_prefix)
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values)

noncomputable def solver_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (suf_prefix : (List Int)) (oksuf_prefix : (List Int)) (i : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH8 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (suf_values)) = ((n + 1) - i))) (PreH10 : (((@Zlength Int) (oksuf_values)) = ((n + 1) - i))) (PreH11 : (((@Zlength Int) (suf_prefix)) = (i + 1))) (PreH12 : (((@Zlength Int) (oksuf_prefix)) = (i + 1))) (PreH13 : (PrefixResidualState values pre_values okpre_values)) (PreH14 : (SuffixResidualState values (i + 1) suf_values oksuf_values)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH16 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q)))))) ,
  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg suf (0 : Int) (i + 1) suf_prefix)
  ** (int64Array.seg suf (i + 1) (n + 2) suf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (charArray.seg oksuf (0 : Int) (i + 1) oksuf_prefix)
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values)
|--
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (pre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (okpre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (suf_values)) = ((n + 1) - i)) ” &&
  “ (((@Zlength Int) (oksuf_values)) = ((n + 1) - i)) ” &&
  “ (((@Zlength Int) (suf_prefix)) = (i + 1)) ” &&
  “ (((@Zlength Int) (oksuf_prefix)) = (i + 1)) ” &&
  “ (PrefixResidualState values pre_values okpre_values) ” &&
  “ (SuffixResidualState values (i + 1) suf_values oksuf_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q))))) ”
  &&  (((suf + ((i + 1) * sizeof(INT64)))) # Int64 |-> ((Znth ((i + 1) - (i + 1)) suf_values (0 : Int))))
  ** (int64Array.missing_i suf (i + 1) (i + 1) (n + 2) suf_values)
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg suf (0 : Int) (i + 1) suf_prefix)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (charArray.seg oksuf (0 : Int) (i + 1) oksuf_prefix)
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values)

noncomputable def solver_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (suf_prefix : (List Int)) (oksuf_prefix : (List Int)) (i : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH8 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (suf_values)) = ((n + 1) - i))) (PreH10 : (((@Zlength Int) (oksuf_values)) = ((n + 1) - i))) (PreH11 : (((@Zlength Int) (suf_prefix)) = (i + 1))) (PreH12 : (((@Zlength Int) (oksuf_prefix)) = (i + 1))) (PreH13 : (PrefixResidualState values pre_values okpre_values)) (PreH14 : (SuffixResidualState values (i + 1) suf_values oksuf_values)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH16 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q)))))) ,
  (int64Array.seg suf (i + 1) (n + 2) suf_values)
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg suf (0 : Int) (i + 1) suf_prefix)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (charArray.seg oksuf (0 : Int) (i + 1) oksuf_prefix)
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values)
|--
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (pre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (okpre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (suf_values)) = ((n + 1) - i)) ” &&
  “ (((@Zlength Int) (oksuf_values)) = ((n + 1) - i)) ” &&
  “ (((@Zlength Int) (suf_prefix)) = (i + 1)) ” &&
  “ (((@Zlength Int) (oksuf_prefix)) = (i + 1)) ” &&
  “ (PrefixResidualState values pre_values okpre_values) ” &&
  “ (SuffixResidualState values (i + 1) suf_values oksuf_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q))))) ”
  &&  (((suf + (i * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i suf i (0 : Int) (i + 1) suf_prefix)
  ** (int64Array.seg suf (i + 1) (n + 2) suf_values)
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (charArray.seg oksuf (0 : Int) (i + 1) oksuf_prefix)
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values)

noncomputable def solver_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (suf_leading : (List Int)) (oksuf_prefix : (List Int)) (new_suf_i : Int) (i : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH8 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (suf_values)) = ((n + 1) - i))) (PreH10 : (((@Zlength Int) (oksuf_values)) = ((n + 1) - i))) (PreH11 : (((@Zlength Int) (suf_leading)) = i)) (PreH12 : (((@Zlength Int) (oksuf_prefix)) = (i + 1))) (PreH13 : (PrefixResidualState values pre_values okpre_values)) (PreH14 : (SuffixResidualState values (i + 1) suf_values oksuf_values)) (PreH15 : (new_suf_i = ((Znth (i - 1) values (0 : Int)) - (Znth (0 : Int) suf_values (0 : Int))))) (PreH16 : (((-1000000000) * ((n - i) + 1)) <= new_suf_i)) (PreH17 : (new_suf_i <= (1000000000 * ((n - i) + 1)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH19 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q)))))) ,
  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg suf (0 : Int) i suf_leading)
  ** (((suf + (i * sizeof(INT64)))) # Int64 |-> (new_suf_i))
  ** (int64Array.seg suf (i + 1) (n + 2) suf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (charArray.seg oksuf (0 : Int) (i + 1) oksuf_prefix)
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values)
|--
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (pre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (okpre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (suf_values)) = ((n + 1) - i)) ” &&
  “ (((@Zlength Int) (oksuf_values)) = ((n + 1) - i)) ” &&
  “ (((@Zlength Int) (suf_leading)) = i) ” &&
  “ (((@Zlength Int) (oksuf_prefix)) = (i + 1)) ” &&
  “ (PrefixResidualState values pre_values okpre_values) ” &&
  “ (SuffixResidualState values (i + 1) suf_values oksuf_values) ” &&
  “ (new_suf_i = ((Znth (i - 1) values (0 : Int)) - (Znth (0 : Int) suf_values (0 : Int)))) ” &&
  “ (((-1000000000) * ((n - i) + 1)) <= new_suf_i) ” &&
  “ (new_suf_i <= (1000000000 * ((n - i) + 1))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q))))) ”
  &&  (((oksuf + ((i + 1) * sizeof(CHAR)))) # Char |-> ((Znth ((i + 1) - (i + 1)) oksuf_values (0 : Int))))
  ** (charArray.missing_i oksuf (i + 1) (i + 1) (n + 2) oksuf_values)
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg suf (0 : Int) i suf_leading)
  ** (((suf + (i * sizeof(INT64)))) # Int64 |-> (new_suf_i))
  ** (int64Array.seg suf (i + 1) (n + 2) suf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (charArray.seg oksuf (0 : Int) (i + 1) oksuf_prefix)

noncomputable def solver_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (suf_leading : (List Int)) (oksuf_prefix : (List Int)) (new_suf_i : Int) (i : Int) ,
forall (PreH1 : ((Znth ((i + 1) - (i + 1)) oksuf_values (0 : Int)) ≠ (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH10 : (((@Zlength Int) (suf_values)) = ((n + 1) - i))) (PreH11 : (((@Zlength Int) (oksuf_values)) = ((n + 1) - i))) (PreH12 : (((@Zlength Int) (suf_leading)) = i)) (PreH13 : (((@Zlength Int) (oksuf_prefix)) = (i + 1))) (PreH14 : (PrefixResidualState values pre_values okpre_values)) (PreH15 : (SuffixResidualState values (i + 1) suf_values oksuf_values)) (PreH16 : (new_suf_i = ((Znth (i - 1) values (0 : Int)) - (Znth (0 : Int) suf_values (0 : Int))))) (PreH17 : (((-1000000000) * ((n - i) + 1)) <= new_suf_i)) (PreH18 : (new_suf_i <= (1000000000 * ((n - i) + 1)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH20 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q)))))) ,
  (int64Array.seg suf (0 : Int) (i + 1) (suf_leading ++ (new_suf_i :: (@List.nil Int))))
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values)
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg suf (i + 1) (n + 2) suf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (charArray.seg oksuf (0 : Int) (i + 1) oksuf_prefix)
|--
  “ ((Znth ((i + 1) - (i + 1)) oksuf_values (0 : Int)) ≠ (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (pre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (okpre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (suf_values)) = ((n + 1) - i)) ” &&
  “ (((@Zlength Int) (oksuf_values)) = ((n + 1) - i)) ” &&
  “ (((@Zlength Int) (suf_leading)) = i) ” &&
  “ (((@Zlength Int) (oksuf_prefix)) = (i + 1)) ” &&
  “ (PrefixResidualState values pre_values okpre_values) ” &&
  “ (SuffixResidualState values (i + 1) suf_values oksuf_values) ” &&
  “ (new_suf_i = ((Znth (i - 1) values (0 : Int)) - (Znth (0 : Int) suf_values (0 : Int)))) ” &&
  “ (((-1000000000) * ((n - i) + 1)) <= new_suf_i) ” &&
  “ (new_suf_i <= (1000000000 * ((n - i) + 1))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q))))) ”
  &&  (((suf + (i * sizeof(INT64)))) # Int64 |-> ((Znth (i - (0 : Int)) (suf_leading ++ (new_suf_i :: (@List.nil Int))) (0 : Int))))
  ** (int64Array.missing_i suf i (0 : Int) (i + 1) (suf_leading ++ (new_suf_i :: (@List.nil Int))))
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values)
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg suf (i + 1) (n + 2) suf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (charArray.seg oksuf (0 : Int) (i + 1) oksuf_prefix)

noncomputable def solver_partial_solve_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (suf_leading : (List Int)) (oksuf_prefix : (List Int)) (new_suf_i : Int) (i : Int) ,
forall (PreH1 : ((Znth ((i + 1) - (i + 1)) oksuf_values (0 : Int)) = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH10 : (((@Zlength Int) (suf_values)) = ((n + 1) - i))) (PreH11 : (((@Zlength Int) (oksuf_values)) = ((n + 1) - i))) (PreH12 : (((@Zlength Int) (suf_leading)) = i)) (PreH13 : (((@Zlength Int) (oksuf_prefix)) = (i + 1))) (PreH14 : (PrefixResidualState values pre_values okpre_values)) (PreH15 : (SuffixResidualState values (i + 1) suf_values oksuf_values)) (PreH16 : (new_suf_i = ((Znth (i - 1) values (0 : Int)) - (Znth (0 : Int) suf_values (0 : Int))))) (PreH17 : (((-1000000000) * ((n - i) + 1)) <= new_suf_i)) (PreH18 : (new_suf_i <= (1000000000 * ((n - i) + 1)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH20 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q)))))) ,
  (int64Array.seg suf (0 : Int) (i + 1) (suf_leading ++ (new_suf_i :: (@List.nil Int))))
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values)
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg suf (i + 1) (n + 2) suf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (charArray.seg oksuf (0 : Int) (i + 1) oksuf_prefix)
|--
  “ ((Znth ((i + 1) - (i + 1)) oksuf_values (0 : Int)) = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (pre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (okpre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (suf_values)) = ((n + 1) - i)) ” &&
  “ (((@Zlength Int) (oksuf_values)) = ((n + 1) - i)) ” &&
  “ (((@Zlength Int) (suf_leading)) = i) ” &&
  “ (((@Zlength Int) (oksuf_prefix)) = (i + 1)) ” &&
  “ (PrefixResidualState values pre_values okpre_values) ” &&
  “ (SuffixResidualState values (i + 1) suf_values oksuf_values) ” &&
  “ (new_suf_i = ((Znth (i - 1) values (0 : Int)) - (Znth (0 : Int) suf_values (0 : Int)))) ” &&
  “ (((-1000000000) * ((n - i) + 1)) <= new_suf_i) ” &&
  “ (new_suf_i <= (1000000000 * ((n - i) + 1))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q))))) ”
  &&  (((oksuf + (i * sizeof(CHAR)))) # Char |->_)
  ** (charArray.missing_i oksuf i (0 : Int) (i + 1) oksuf_prefix)
  ** (int64Array.seg suf (0 : Int) (i + 1) (suf_leading ++ (new_suf_i :: (@List.nil Int))))
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values)
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg suf (i + 1) (n + 2) suf_values)
  ** (charArray.full okpre (n + 1) okpre_values)

noncomputable def solver_partial_solve_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (suf_leading : (List Int)) (oksuf_prefix : (List Int)) (new_suf_i : Int) (i : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) (suf_leading ++ (new_suf_i :: (@List.nil Int))) (0 : Int)) >= (0 : Int))) (PreH2 : ((Znth ((i + 1) - (i + 1)) oksuf_values (0 : Int)) ≠ (0 : Int))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH10 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH11 : (((@Zlength Int) (suf_values)) = ((n + 1) - i))) (PreH12 : (((@Zlength Int) (oksuf_values)) = ((n + 1) - i))) (PreH13 : (((@Zlength Int) (suf_leading)) = i)) (PreH14 : (((@Zlength Int) (oksuf_prefix)) = (i + 1))) (PreH15 : (PrefixResidualState values pre_values okpre_values)) (PreH16 : (SuffixResidualState values (i + 1) suf_values oksuf_values)) (PreH17 : (new_suf_i = ((Znth (i - 1) values (0 : Int)) - (Znth (0 : Int) suf_values (0 : Int))))) (PreH18 : (((-1000000000) * ((n - i) + 1)) <= new_suf_i)) (PreH19 : (new_suf_i <= (1000000000 * ((n - i) + 1)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH21 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q)))))) ,
  (int64Array.seg suf (0 : Int) (i + 1) (suf_leading ++ (new_suf_i :: (@List.nil Int))))
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values)
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg suf (i + 1) (n + 2) suf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (charArray.seg oksuf (0 : Int) (i + 1) oksuf_prefix)
|--
  “ ((Znth (i - (0 : Int)) (suf_leading ++ (new_suf_i :: (@List.nil Int))) (0 : Int)) >= (0 : Int)) ” &&
  “ ((Znth ((i + 1) - (i + 1)) oksuf_values (0 : Int)) ≠ (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (pre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (okpre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (suf_values)) = ((n + 1) - i)) ” &&
  “ (((@Zlength Int) (oksuf_values)) = ((n + 1) - i)) ” &&
  “ (((@Zlength Int) (suf_leading)) = i) ” &&
  “ (((@Zlength Int) (oksuf_prefix)) = (i + 1)) ” &&
  “ (PrefixResidualState values pre_values okpre_values) ” &&
  “ (SuffixResidualState values (i + 1) suf_values oksuf_values) ” &&
  “ (new_suf_i = ((Znth (i - 1) values (0 : Int)) - (Znth (0 : Int) suf_values (0 : Int)))) ” &&
  “ (((-1000000000) * ((n - i) + 1)) <= new_suf_i) ” &&
  “ (new_suf_i <= (1000000000 * ((n - i) + 1))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q))))) ”
  &&  (((oksuf + (i * sizeof(CHAR)))) # Char |->_)
  ** (charArray.missing_i oksuf i (0 : Int) (i + 1) oksuf_prefix)
  ** (int64Array.seg suf (0 : Int) (i + 1) (suf_leading ++ (new_suf_i :: (@List.nil Int))))
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values)
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg suf (i + 1) (n + 2) suf_values)
  ** (charArray.full okpre (n + 1) okpre_values)

noncomputable def solver_partial_solve_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (suf_leading : (List Int)) (oksuf_prefix : (List Int)) (new_suf_i : Int) (i : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) (suf_leading ++ (new_suf_i :: (@List.nil Int))) (0 : Int)) < (0 : Int))) (PreH2 : ((Znth ((i + 1) - (i + 1)) oksuf_values (0 : Int)) ≠ (0 : Int))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH10 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH11 : (((@Zlength Int) (suf_values)) = ((n + 1) - i))) (PreH12 : (((@Zlength Int) (oksuf_values)) = ((n + 1) - i))) (PreH13 : (((@Zlength Int) (suf_leading)) = i)) (PreH14 : (((@Zlength Int) (oksuf_prefix)) = (i + 1))) (PreH15 : (PrefixResidualState values pre_values okpre_values)) (PreH16 : (SuffixResidualState values (i + 1) suf_values oksuf_values)) (PreH17 : (new_suf_i = ((Znth (i - 1) values (0 : Int)) - (Znth (0 : Int) suf_values (0 : Int))))) (PreH18 : (((-1000000000) * ((n - i) + 1)) <= new_suf_i)) (PreH19 : (new_suf_i <= (1000000000 * ((n - i) + 1)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH21 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q)))))) ,
  (int64Array.seg suf (0 : Int) (i + 1) (suf_leading ++ (new_suf_i :: (@List.nil Int))))
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values)
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg suf (i + 1) (n + 2) suf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (charArray.seg oksuf (0 : Int) (i + 1) oksuf_prefix)
|--
  “ ((Znth (i - (0 : Int)) (suf_leading ++ (new_suf_i :: (@List.nil Int))) (0 : Int)) < (0 : Int)) ” &&
  “ ((Znth ((i + 1) - (i + 1)) oksuf_values (0 : Int)) ≠ (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (pre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (okpre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (suf_values)) = ((n + 1) - i)) ” &&
  “ (((@Zlength Int) (oksuf_values)) = ((n + 1) - i)) ” &&
  “ (((@Zlength Int) (suf_leading)) = i) ” &&
  “ (((@Zlength Int) (oksuf_prefix)) = (i + 1)) ” &&
  “ (PrefixResidualState values pre_values okpre_values) ” &&
  “ (SuffixResidualState values (i + 1) suf_values oksuf_values) ” &&
  “ (new_suf_i = ((Znth (i - 1) values (0 : Int)) - (Znth (0 : Int) suf_values (0 : Int)))) ” &&
  “ (((-1000000000) * ((n - i) + 1)) <= new_suf_i) ” &&
  “ (new_suf_i <= (1000000000 * ((n - i) + 1))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q))))) ”
  &&  (((oksuf + (i * sizeof(CHAR)))) # Char |->_)
  ** (charArray.missing_i oksuf i (0 : Int) (i + 1) oksuf_prefix)
  ** (int64Array.seg suf (0 : Int) (i + 1) (suf_leading ++ (new_suf_i :: (@List.nil Int))))
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values)
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg suf (i + 1) (n + 2) suf_values)
  ** (charArray.full okpre (n + 1) okpre_values)

noncomputable def solver_partial_solve_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < 1)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH10 : (((@Zlength Int) (suf_values)) = ((n + 1) - i))) (PreH11 : (((@Zlength Int) (oksuf_values)) = ((n + 1) - i))) (PreH12 : (PrefixResidualState values pre_values okpre_values)) (PreH13 : (SuffixResidualState values (i + 1) suf_values oksuf_values)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH15 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q)))))) ,
  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg_shape suf (0 : Int) (i + 1))
  ** (int64Array.seg suf (i + 1) (n + 2) suf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (charArray.seg_shape oksuf (0 : Int) (i + 1))
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values)
|--
  “ (i < 1) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (pre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (okpre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (suf_values)) = ((n + 1) - i)) ” &&
  “ (((@Zlength Int) (oksuf_values)) = ((n + 1) - i)) ” &&
  “ (PrefixResidualState values pre_values okpre_values) ” &&
  “ (SuffixResidualState values (i + 1) suf_values oksuf_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q))))) ”
  &&  (((okpre + (n * sizeof(CHAR)))) # Char |-> ((Znth n okpre_values (0 : Int))))
  ** (charArray.missing_i okpre n (0 : Int) (n + 1) okpre_values)
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg_shape suf (0 : Int) (i + 1))
  ** (int64Array.seg suf (i + 1) (n + 2) suf_values)
  ** (charArray.seg_shape oksuf (0 : Int) (i + 1))
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values)

noncomputable def solver_partial_solve_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth n okpre_values (0 : Int)) ≠ (0 : Int))) (PreH2 : (i < 1)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH10 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH11 : (((@Zlength Int) (suf_values)) = ((n + 1) - i))) (PreH12 : (((@Zlength Int) (oksuf_values)) = ((n + 1) - i))) (PreH13 : (PrefixResidualState values pre_values okpre_values)) (PreH14 : (SuffixResidualState values (i + 1) suf_values oksuf_values)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH16 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q)))))) ,
  (charArray.full okpre (n + 1) okpre_values)
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg_shape suf (0 : Int) (i + 1))
  ** (int64Array.seg suf (i + 1) (n + 2) suf_values)
  ** (charArray.seg_shape oksuf (0 : Int) (i + 1))
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values)
|--
  “ ((Znth n okpre_values (0 : Int)) ≠ (0 : Int)) ” &&
  “ (i < 1) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (pre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (okpre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (suf_values)) = ((n + 1) - i)) ” &&
  “ (((@Zlength Int) (oksuf_values)) = ((n + 1) - i)) ” &&
  “ (PrefixResidualState values pre_values okpre_values) ” &&
  “ (SuffixResidualState values (i + 1) suf_values oksuf_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < ((@Zlength Int) (suf_values)))) -> ((((-1000000000) * ((n - i) - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * ((n - i) - q))))) ”
  &&  (((pre + (n * sizeof(INT64)))) # Int64 |-> ((Znth n pre_values (0 : Int))))
  ** (int64Array.missing_i pre n (0 : Int) (n + 1) pre_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.seg_shape suf (0 : Int) (i + 1))
  ** (int64Array.seg suf (i + 1) (n + 2) suf_values)
  ** (charArray.seg_shape oksuf (0 : Int) (i + 1))
  ** (charArray.seg oksuf (i + 1) (n + 2) oksuf_values)

noncomputable def solver_partial_solve_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH10 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH11 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH12 : (PrefixResidualState values pre_values okpre_values)) (PreH13 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH14 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH16 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (int64Array.seg suf 1 (n + 2) suf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values)
|--
  “ (i < n) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (pre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (okpre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (suf_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (oksuf_values)) = (n + 1)) ” &&
  “ (PrefixResidualState values pre_values okpre_values) ” &&
  “ (SuffixResidualState values 1 suf_values oksuf_values) ” &&
  “ (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q))))) ”
  &&  (((okpre + ((i - 1) * sizeof(CHAR)))) # Char |-> ((Znth (i - 1) okpre_values (0 : Int))))
  ** (charArray.missing_i okpre (i - 1) (0 : Int) (n + 1) okpre_values)
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (int64Array.seg suf 1 (n + 2) suf_values)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values)

noncomputable def solver_partial_solve_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (i - 1) okpre_values (0 : Int)) ≠ (0 : Int))) (PreH2 : (i < n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH10 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH11 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH12 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH13 : (PrefixResidualState values pre_values okpre_values)) (PreH14 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH15 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH17 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  (charArray.full okpre (n + 1) okpre_values)
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (int64Array.seg suf 1 (n + 2) suf_values)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values)
|--
  “ ((Znth (i - 1) okpre_values (0 : Int)) ≠ (0 : Int)) ” &&
  “ (i < n) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (pre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (okpre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (suf_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (oksuf_values)) = (n + 1)) ” &&
  “ (PrefixResidualState values pre_values okpre_values) ” &&
  “ (SuffixResidualState values 1 suf_values oksuf_values) ” &&
  “ (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q))))) ”
  &&  (((oksuf + ((i + 2) * sizeof(CHAR)))) # Char |-> ((Znth ((i + 2) - 1) oksuf_values (0 : Int))))
  ** (charArray.missing_i oksuf (i + 2) 1 (n + 2) oksuf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (int64Array.seg suf 1 (n + 2) suf_values)
  ** (charArray.seg_shape oksuf (0 : Int) 1)

noncomputable def solver_partial_solve_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth ((i + 2) - 1) oksuf_values (0 : Int)) ≠ (0 : Int))) (PreH2 : ((Znth (i - 1) okpre_values (0 : Int)) ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH11 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH12 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH13 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH14 : (PrefixResidualState values pre_values okpre_values)) (PreH15 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH16 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH18 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  (charArray.seg oksuf 1 (n + 2) oksuf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (int64Array.seg suf 1 (n + 2) suf_values)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
|--
  “ ((Znth ((i + 2) - 1) oksuf_values (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((Znth (i - 1) okpre_values (0 : Int)) ≠ (0 : Int)) ” &&
  “ (i < n) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (pre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (okpre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (suf_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (oksuf_values)) = (n + 1)) ” &&
  “ (PrefixResidualState values pre_values okpre_values) ” &&
  “ (SuffixResidualState values 1 suf_values oksuf_values) ” &&
  “ (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q))))) ”
  &&  (((a + ((i + 1) * sizeof(INT64)))) # Int64 |-> ((Znth (i + 1) ((0 : Int) :: values) (0 : Int))))
  ** (int64Array.missing_i a (i + 1) (0 : Int) (n + 1) ((0 : Int) :: values))
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (int64Array.seg suf 1 (n + 2) suf_values)
  ** (charArray.seg_shape oksuf (0 : Int) 1)

noncomputable def solver_partial_solve_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth ((i + 2) - 1) oksuf_values (0 : Int)) ≠ (0 : Int))) (PreH2 : ((Znth (i - 1) okpre_values (0 : Int)) ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH11 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH12 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH13 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH14 : (PrefixResidualState values pre_values okpre_values)) (PreH15 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH16 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH18 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (int64Array.seg suf 1 (n + 2) suf_values)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
|--
  “ ((Znth ((i + 2) - 1) oksuf_values (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((Znth (i - 1) okpre_values (0 : Int)) ≠ (0 : Int)) ” &&
  “ (i < n) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (pre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (okpre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (suf_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (oksuf_values)) = (n + 1)) ” &&
  “ (PrefixResidualState values pre_values okpre_values) ” &&
  “ (SuffixResidualState values 1 suf_values oksuf_values) ” &&
  “ (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q))))) ”
  &&  (((pre + ((i - 1) * sizeof(INT64)))) # Int64 |-> ((Znth (i - 1) pre_values (0 : Int))))
  ** (int64Array.missing_i pre (i - 1) (0 : Int) (n + 1) pre_values)
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (int64Array.seg suf 1 (n + 2) suf_values)
  ** (charArray.seg_shape oksuf (0 : Int) 1)

noncomputable def solver_partial_solve_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : (((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int))) >= (0 : Int))) (PreH2 : ((Znth ((i + 2) - 1) oksuf_values (0 : Int)) ≠ (0 : Int))) (PreH3 : ((Znth (i - 1) okpre_values (0 : Int)) ≠ (0 : Int))) (PreH4 : (i < n)) (PreH5 : (2 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : (1 <= i)) (PreH10 : (i <= n)) (PreH11 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH12 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH13 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH14 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH15 : (PrefixResidualState values pre_values okpre_values)) (PreH16 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH17 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH19 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (int64Array.seg suf 1 (n + 2) suf_values)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
|--
  “ (((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int))) >= (0 : Int)) ” &&
  “ ((Znth ((i + 2) - 1) oksuf_values (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((Znth (i - 1) okpre_values (0 : Int)) ≠ (0 : Int)) ” &&
  “ (i < n) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (pre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (okpre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (suf_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (oksuf_values)) = (n + 1)) ” &&
  “ (PrefixResidualState values pre_values okpre_values) ” &&
  “ (SuffixResidualState values 1 suf_values oksuf_values) ” &&
  “ (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q))))) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64 |-> ((Znth i ((0 : Int) :: values) (0 : Int))))
  ** (int64Array.missing_i a i (0 : Int) (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (int64Array.seg suf 1 (n + 2) suf_values)
  ** (charArray.seg_shape oksuf (0 : Int) 1)

noncomputable def solver_partial_solve_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (pre : Int) (suf : Int) (okpre : Int) (oksuf : Int) (pre_values : (List Int)) (okpre_values : (List Int)) (suf_values : (List Int)) (oksuf_values : (List Int)) (i : Int) ,
forall (PreH1 : (((Znth i ((0 : Int) :: values) (0 : Int)) - ((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int)))) >= (0 : Int))) (PreH2 : (((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int))) >= (0 : Int))) (PreH3 : ((Znth ((i + 2) - 1) oksuf_values (0 : Int)) ≠ (0 : Int))) (PreH4 : ((Znth (i - 1) okpre_values (0 : Int)) ≠ (0 : Int))) (PreH5 : (i < n)) (PreH6 : (2 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH13 : (((@Zlength Int) (okpre_values)) = (n + 1))) (PreH14 : (((@Zlength Int) (suf_values)) = (n + 1))) (PreH15 : (((@Zlength Int) (oksuf_values)) = (n + 1))) (PreH16 : (PrefixResidualState values pre_values okpre_values)) (PreH17 : (SuffixResidualState values 1 suf_values oksuf_values)) (PreH18 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k))))) (PreH20 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q)))))) ,
  (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (int64Array.seg suf 1 (n + 2) suf_values)
  ** (charArray.seg_shape oksuf (0 : Int) 1)
|--
  “ (((Znth i ((0 : Int) :: values) (0 : Int)) - ((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int)))) >= (0 : Int)) ” &&
  “ (((Znth (i + 1) ((0 : Int) :: values) (0 : Int)) - (Znth (i - 1) pre_values (0 : Int))) >= (0 : Int)) ” &&
  “ ((Znth ((i + 2) - 1) oksuf_values (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((Znth (i - 1) okpre_values (0 : Int)) ≠ (0 : Int)) ” &&
  “ (i < n) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (pre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (okpre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (suf_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (oksuf_values)) = (n + 1)) ” &&
  “ (PrefixResidualState values pre_values okpre_values) ” &&
  “ (SuffixResidualState values 1 suf_values oksuf_values) ” &&
  “ (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> ((((-1000000000) * k) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= (1000000000 * k)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= n)) -> ((((-1000000000) * (n - q)) <= (Znth q suf_values (0 : Int))) ∧ ((Znth q suf_values (0 : Int)) <= (1000000000 * (n - q))))) ”
  &&  (((suf + ((i + 2) * sizeof(INT64)))) # Int64 |-> ((Znth ((i + 2) - 1) suf_values (0 : Int))))
  ** (int64Array.missing_i suf (i + 2) 1 (n + 2) suf_values)
  ** (int64Array.full a (n + 1) ((0 : Int) :: values))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (charArray.seg oksuf 1 (n + 2) oksuf_values)
  ** (charArray.full okpre (n + 1) okpre_values)
  ** (int64Array.seg_shape suf (0 : Int) 1)
  ** (charArray.seg_shape oksuf (0 : Int) 1)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_solver_safety_wit_1 : solver_safety_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_2 : solver_safety_wit_2 (programVariables := programVariables)
  proof_of_solver_safety_wit_3 : solver_safety_wit_3 (programVariables := programVariables)
  proof_of_solver_safety_wit_4 : solver_safety_wit_4 (programVariables := programVariables)
  proof_of_solver_safety_wit_5 : solver_safety_wit_5 (programVariables := programVariables)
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
  proof_of_solver_safety_wit_44 : solver_safety_wit_44 (programVariables := programVariables)
  proof_of_solver_safety_wit_45 : solver_safety_wit_45 (programVariables := programVariables)
  proof_of_solver_safety_wit_46 : solver_safety_wit_46 (programVariables := programVariables)
  proof_of_solver_safety_wit_47 : solver_safety_wit_47 (programVariables := programVariables)
  proof_of_solver_safety_wit_48 : solver_safety_wit_48 (programVariables := programVariables)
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
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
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
  proof_of_solver_safety_wit_6 : solver_safety_wit_6 (programVariables := programVariables)
  proof_of_solver_safety_wit_25 : solver_safety_wit_25 (programVariables := programVariables)
  proof_of_solver_safety_wit_43 : solver_safety_wit_43 (programVariables := programVariables)
  proof_of_solver_safety_wit_49 : solver_safety_wit_49 (programVariables := programVariables)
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
  proof_of_solver_entail_wit_9_3 : solver_entail_wit_9_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_10_1 : solver_entail_wit_10_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_10_2 : solver_entail_wit_10_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_11_1 : solver_entail_wit_11_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_11_2 : solver_entail_wit_11_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_12_1 : solver_entail_wit_12_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_12_2 : solver_entail_wit_12_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_12_3 : solver_entail_wit_12_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_12_4 : solver_entail_wit_12_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_12_5 : solver_entail_wit_12_5 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
  proof_of_solver_return_wit_2 : solver_return_wit_2 (programVariables := programVariables)
  proof_of_solver_return_wit_3 : solver_return_wit_3 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_goal
