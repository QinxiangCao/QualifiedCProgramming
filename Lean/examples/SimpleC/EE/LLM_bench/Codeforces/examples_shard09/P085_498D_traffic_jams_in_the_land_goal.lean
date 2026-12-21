import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_lib
import SimpleC.EE.LLM_bench.Codeforces.array2_ext_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P085_498D_traffic_jams_in_the_land_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def pull_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) ,
forall (PreH1 : (1 <= v)) (PreH2 : (((2 * v) + 1) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Int) (arr)))) (PreH7 : (((@Zlength Int) (arr)) <= 100000)) (PreH8 : (PeriodsOK arr)) (PreH9 : (CellsShaped cells)) (PreH10 : (RowIs cells (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH11 : (RowIs cells ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) ,
  ((( &( "r" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def pull_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (PreH1 : (1 <= v)) (PreH2 : (((2 * v) + 1) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Int) (arr)))) (PreH7 : (((@Zlength Int) (arr)) <= 100000)) (PreH8 : ((0 : Int) <= r)) (PreH9 : (r <= 60)) (PreH10 : (PeriodsOK arr)) (PreH11 : (CellsShaped cellsr)) (PreH12 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH13 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH14 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH15 : (RowsAgreeExcept v cells cellsr)) ,
  ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr)
|--
  “ (60 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 60) ”

noncomputable def pull_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (PreH1 : (r < 60)) (PreH2 : (1 <= v)) (PreH3 : (((2 * v) + 1) < 400020)) (PreH4 : (1 <= lo)) (PreH5 : (lo <= mid)) (PreH6 : (mid < hi)) (PreH7 : (hi <= ((@Zlength Int) (arr)))) (PreH8 : (((@Zlength Int) (arr)) <= 100000)) (PreH9 : ((0 : Int) <= r)) (PreH10 : (r <= 60)) (PreH11 : (PeriodsOK arr)) (PreH12 : (CellsShaped cellsr)) (PreH13 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH14 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH15 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH16 : (RowsAgreeExcept v cells cellsr)) ,
  ((( &( "left" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr)
|--
  “ ((2 * v) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * v)) ”

noncomputable def pull_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (PreH1 : (r < 60)) (PreH2 : (1 <= v)) (PreH3 : (((2 * v) + 1) < 400020)) (PreH4 : (1 <= lo)) (PreH5 : (lo <= mid)) (PreH6 : (mid < hi)) (PreH7 : (hi <= ((@Zlength Int) (arr)))) (PreH8 : (((@Zlength Int) (arr)) <= 100000)) (PreH9 : ((0 : Int) <= r)) (PreH10 : (r <= 60)) (PreH11 : (PeriodsOK arr)) (PreH12 : (CellsShaped cellsr)) (PreH13 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH14 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH15 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH16 : (RowsAgreeExcept v cells cellsr)) ,
  ((( &( "left" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def pull_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) (left : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (1 <= v)) (PreH2 : (((2 * v) + 1) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Int) (arr)))) (PreH7 : (((@Zlength Int) (arr)) <= 100000)) (PreH8 : ((0 : Int) <= r)) (PreH9 : (r < 60)) (PreH10 : (left = (delta ((NodeSlice (arr) (lo) (mid))) (r)))) (PreH11 : (1 <= left)) (PreH12 : (left <= (2 * ((mid - lo) + 1)))) (PreH13 : ((0 : Int) <= (Z.rem (r + left) 60))) (PreH14 : ((Z.rem (r + left) 60) < 60)) (PreH15 : (PeriodsOK arr)) (PreH16 : (CellsShaped cellsr)) (PreH17 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH18 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  (intArray2.mixed_full ( &( "seg" ) ) 400020 60 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (((2 * v) + 1)) (((@replace_Znth (Option Int)) ((Z.rem (r + left) 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60)))))) ((Znth ((2 * v) + 1) cellsr __default)))) (cellsr)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "left" ) )) # Int |-> (left))
|--
  “ ((left + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60)))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (left + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60))))) ”
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) (left : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (1 <= v)) (PreH2 : (((2 * v) + 1) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Int) (arr)))) (PreH7 : (((@Zlength Int) (arr)) <= 100000)) (PreH8 : ((0 : Int) <= r)) (PreH9 : (r < 60)) (PreH10 : (left = (delta ((NodeSlice (arr) (lo) (mid))) (r)))) (PreH11 : (1 <= left)) (PreH12 : (left <= (2 * ((mid - lo) + 1)))) (PreH13 : ((0 : Int) <= (Z.rem (r + left) 60))) (PreH14 : ((Z.rem (r + left) 60) < 60)) (PreH15 : (PeriodsOK arr)) (PreH16 : (CellsShaped cellsr)) (PreH17 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH18 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  (intArray2.mixed_full ( &( "seg" ) ) 400020 60 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (((2 * v) + 1)) (((@replace_Znth (Option Int)) ((Z.rem (r + left) 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60)))))) ((Znth ((2 * v) + 1) cellsr __default)))) (cellsr)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "left" ) )) # Int |-> (left))
|--
  “ ((left + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60)))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (left + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60))))) ”
)

noncomputable def pull_safety_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) (left : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (1 <= v)) (PreH2 : (((2 * v) + 1) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Int) (arr)))) (PreH7 : (((@Zlength Int) (arr)) <= 100000)) (PreH8 : ((0 : Int) <= r)) (PreH9 : (r < 60)) (PreH10 : (left = (delta ((NodeSlice (arr) (lo) (mid))) (r)))) (PreH11 : (1 <= left)) (PreH12 : (left <= (2 * ((mid - lo) + 1)))) (PreH13 : ((0 : Int) <= (Z.rem (r + left) 60))) (PreH14 : ((Z.rem (r + left) 60) < 60)) (PreH15 : (PeriodsOK arr)) (PreH16 : (CellsShaped cellsr)) (PreH17 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH18 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  (intArray2.mixed_full ( &( "seg" ) ) 400020 60 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (((2 * v) + 1)) (((@replace_Znth (Option Int)) ((Z.rem (r + left) 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60)))))) ((Znth ((2 * v) + 1) cellsr __default)))) (cellsr)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "left" ) )) # Int |-> (left))
|--
  “ ((left + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60)))) <= INT_MAX) ”

noncomputable def pull_safety_wit_5_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) (left : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (1 <= v)) (PreH2 : (((2 * v) + 1) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Int) (arr)))) (PreH7 : (((@Zlength Int) (arr)) <= 100000)) (PreH8 : ((0 : Int) <= r)) (PreH9 : (r < 60)) (PreH10 : (left = (delta ((NodeSlice (arr) (lo) (mid))) (r)))) (PreH11 : (1 <= left)) (PreH12 : (left <= (2 * ((mid - lo) + 1)))) (PreH13 : ((0 : Int) <= (Z.rem (r + left) 60))) (PreH14 : ((Z.rem (r + left) 60) < 60)) (PreH15 : (PeriodsOK arr)) (PreH16 : (CellsShaped cellsr)) (PreH17 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH18 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  (intArray2.mixed_full ( &( "seg" ) ) 400020 60 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (((2 * v) + 1)) (((@replace_Znth (Option Int)) ((Z.rem (r + left) 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60)))))) ((Znth ((2 * v) + 1) cellsr __default)))) (cellsr)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "left" ) )) # Int |-> (left))
|--
  “ ((INT_MIN) <= (left + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60))))) ”

noncomputable def pull_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) (left : Int) ,
forall (PreH1 : (1 <= v)) (PreH2 : (((2 * v) + 1) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Int) (arr)))) (PreH7 : (((@Zlength Int) (arr)) <= 100000)) (PreH8 : ((0 : Int) <= r)) (PreH9 : (r < 60)) (PreH10 : (left = (delta ((NodeSlice (arr) (lo) (mid))) (r)))) (PreH11 : (1 <= left)) (PreH12 : (left <= (2 * ((mid - lo) + 1)))) (PreH13 : ((0 : Int) <= (Z.rem (r + left) 60))) (PreH14 : ((Z.rem (r + left) 60) < 60)) (PreH15 : (PeriodsOK arr)) (PreH16 : (CellsShaped cellsr)) (PreH17 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH18 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr)
|--
  “ (((r + left) ≠ (INT_MIN)) ∨ (60 ≠ (-1))) ” &&
  “ (60 ≠ (0 : Int)) ”

noncomputable def pull_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) (left : Int) ,
forall (PreH1 : (1 <= v)) (PreH2 : (((2 * v) + 1) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Int) (arr)))) (PreH7 : (((@Zlength Int) (arr)) <= 100000)) (PreH8 : ((0 : Int) <= r)) (PreH9 : (r < 60)) (PreH10 : (left = (delta ((NodeSlice (arr) (lo) (mid))) (r)))) (PreH11 : (1 <= left)) (PreH12 : (left <= (2 * ((mid - lo) + 1)))) (PreH13 : ((0 : Int) <= (Z.rem (r + left) 60))) (PreH14 : ((Z.rem (r + left) 60) < 60)) (PreH15 : (PeriodsOK arr)) (PreH16 : (CellsShaped cellsr)) (PreH17 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH18 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr)
|--
  “ ((r + left) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (r + left)) ”

noncomputable def pull_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) (left : Int) ,
forall (PreH1 : (1 <= v)) (PreH2 : (((2 * v) + 1) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Int) (arr)))) (PreH7 : (((@Zlength Int) (arr)) <= 100000)) (PreH8 : ((0 : Int) <= r)) (PreH9 : (r < 60)) (PreH10 : (left = (delta ((NodeSlice (arr) (lo) (mid))) (r)))) (PreH11 : (1 <= left)) (PreH12 : (left <= (2 * ((mid - lo) + 1)))) (PreH13 : ((0 : Int) <= (Z.rem (r + left) 60))) (PreH14 : ((Z.rem (r + left) 60) < 60)) (PreH15 : (PeriodsOK arr)) (PreH16 : (CellsShaped cellsr)) (PreH17 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH18 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr)
|--
  “ (((2 * v) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * v) + 1)) ”

noncomputable def pull_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) (left : Int) ,
forall (PreH1 : (1 <= v)) (PreH2 : (((2 * v) + 1) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Int) (arr)))) (PreH7 : (((@Zlength Int) (arr)) <= 100000)) (PreH8 : ((0 : Int) <= r)) (PreH9 : (r < 60)) (PreH10 : (left = (delta ((NodeSlice (arr) (lo) (mid))) (r)))) (PreH11 : (1 <= left)) (PreH12 : (left <= (2 * ((mid - lo) + 1)))) (PreH13 : ((0 : Int) <= (Z.rem (r + left) 60))) (PreH14 : ((Z.rem (r + left) 60) < 60)) (PreH15 : (PeriodsOK arr)) (PreH16 : (CellsShaped cellsr)) (PreH17 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH18 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr)
|--
  “ ((2 * v) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * v)) ”

noncomputable def pull_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) (left : Int) ,
forall (PreH1 : (1 <= v)) (PreH2 : (((2 * v) + 1) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Int) (arr)))) (PreH7 : (((@Zlength Int) (arr)) <= 100000)) (PreH8 : ((0 : Int) <= r)) (PreH9 : (r < 60)) (PreH10 : (left = (delta ((NodeSlice (arr) (lo) (mid))) (r)))) (PreH11 : (1 <= left)) (PreH12 : (left <= (2 * ((mid - lo) + 1)))) (PreH13 : ((0 : Int) <= (Z.rem (r + left) 60))) (PreH14 : ((Z.rem (r + left) 60) < 60)) (PreH15 : (PeriodsOK arr)) (PreH16 : (CellsShaped cellsr)) (PreH17 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH18 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def pull_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) (left : Int) ,
forall (PreH1 : (1 <= v)) (PreH2 : (((2 * v) + 1) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Int) (arr)))) (PreH7 : (((@Zlength Int) (arr)) <= 100000)) (PreH8 : ((0 : Int) <= r)) (PreH9 : (r < 60)) (PreH10 : (left = (delta ((NodeSlice (arr) (lo) (mid))) (r)))) (PreH11 : (1 <= left)) (PreH12 : (left <= (2 * ((mid - lo) + 1)))) (PreH13 : ((0 : Int) <= (Z.rem (r + left) 60))) (PreH14 : ((Z.rem (r + left) 60) < 60)) (PreH15 : (PeriodsOK arr)) (PreH16 : (CellsShaped cellsr)) (PreH17 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH18 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def pull_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) (left : Int) ,
forall (PreH1 : (1 <= v)) (PreH2 : (((2 * v) + 1) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Int) (arr)))) (PreH7 : (((@Zlength Int) (arr)) <= 100000)) (PreH8 : ((0 : Int) <= r)) (PreH9 : (r < 60)) (PreH10 : (left = (delta ((NodeSlice (arr) (lo) (mid))) (r)))) (PreH11 : (1 <= left)) (PreH12 : (left <= (2 * ((mid - lo) + 1)))) (PreH13 : ((0 : Int) <= (Z.rem (r + left) 60))) (PreH14 : ((Z.rem (r + left) 60) < 60)) (PreH15 : (PeriodsOK arr)) (PreH16 : (CellsShaped cellsr)) (PreH17 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH18 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr)
|--
  “ (60 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 60) ”

noncomputable def pull_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) (left : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (1 <= v)) (PreH2 : (((2 * v) + 1) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Int) (arr)))) (PreH7 : (((@Zlength Int) (arr)) <= 100000)) (PreH8 : ((0 : Int) <= r)) (PreH9 : (r < 60)) (PreH10 : (left = (delta ((NodeSlice (arr) (lo) (mid))) (r)))) (PreH11 : (1 <= left)) (PreH12 : (left <= (2 * ((mid - lo) + 1)))) (PreH13 : ((0 : Int) <= (Z.rem (r + left) 60))) (PreH14 : ((Z.rem (r + left) 60) < 60)) (PreH15 : (PeriodsOK arr)) (PreH16 : (CellsShaped cellsr)) (PreH17 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH18 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  (intArray2.mixed_full ( &( "seg" ) ) 400020 60 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) ((left + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60))))))) ((Znth v ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (((2 * v) + 1)) (((@replace_Znth (Option Int)) ((Z.rem (r + left) 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60)))))) ((Znth ((2 * v) + 1) cellsr __default)))) (cellsr)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (((2 * v) + 1)) (((@replace_Znth (Option Int)) ((Z.rem (r + left) 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60)))))) ((Znth ((2 * v) + 1) cellsr __default)))) (cellsr)))))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "r" ) )) # Int |-> (r))
|--
  “ ((r + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (r + 1)) ”

noncomputable def pull_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) (left : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (1 <= v)) (PreH2 : (((2 * v) + 1) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Int) (arr)))) (PreH7 : (((@Zlength Int) (arr)) <= 100000)) (PreH8 : ((0 : Int) <= r)) (PreH9 : (r < 60)) (PreH10 : (left = (delta ((NodeSlice (arr) (lo) (mid))) (r)))) (PreH11 : (1 <= left)) (PreH12 : (left <= (2 * ((mid - lo) + 1)))) (PreH13 : ((0 : Int) <= (Z.rem (r + left) 60))) (PreH14 : ((Z.rem (r + left) 60) < 60)) (PreH15 : (PeriodsOK arr)) (PreH16 : (CellsShaped cellsr)) (PreH17 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH18 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  (intArray2.mixed_full ( &( "seg" ) ) 400020 60 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) ((left + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60))))))) ((Znth v ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (((2 * v) + 1)) (((@replace_Znth (Option Int)) ((Z.rem (r + left) 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60)))))) ((Znth ((2 * v) + 1) cellsr __default)))) (cellsr)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (((2 * v) + 1)) (((@replace_Znth (Option Int)) ((Z.rem (r + left) 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60)))))) ((Znth ((2 * v) + 1) cellsr __default)))) (cellsr)))))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "r" ) )) # Int |-> (r))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def pull_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) ,
forall (PreH1 : (1 <= v)) (PreH2 : (((2 * v) + 1) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Int) (arr)))) (PreH7 : (((@Zlength Int) (arr)) <= 100000)) (PreH8 : (PeriodsOK arr)) (PreH9 : (CellsShaped cells)) (PreH10 : (RowIs cells (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH11 : (RowIs cells ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) ,
  (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  EX cellsr : (List (List (Option Int))),
  “ (1 <= v) ” &&
  “ (((2 * v) + 1) < 400020) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= mid) ” &&
  “ (mid < hi) ” &&
  “ (hi <= ((@Zlength Int) (arr))) ” &&
  “ (((@Zlength Int) (arr)) <= 100000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 60) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cellsr) ” &&
  “ (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid))) ” &&
  “ (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi))) ” &&
  “ (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) (0 : Int)) ” &&
  “ (RowsAgreeExcept v cells cellsr) ”
  &&  (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr)
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) ,
forall (PreH1 : (1 <= v)) (PreH2 : (((2 * v) + 1) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Int) (arr)))) (PreH7 : (((@Zlength Int) (arr)) <= 100000)) (PreH8 : (PeriodsOK arr)) (PreH9 : (CellsShaped cells)) (PreH10 : (RowIs cells (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH11 : (RowIs cells ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) ,
  TT && emp 
|--
  “ (RowsAgreeExcept v cells cells) ” &&
  “ (RowPrefixIs cells v (NodeSlice (arr) (lo) (hi)) (0 : Int)) ”
  &&  emp
)

noncomputable def pull_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) ,
forall (PreH1 : (1 <= v)) (PreH2 : (((2 * v) + 1) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Int) (arr)))) (PreH7 : (((@Zlength Int) (arr)) <= 100000)) (PreH8 : (PeriodsOK arr)) (PreH9 : (CellsShaped cells)) (PreH10 : (RowIs cells (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH11 : (RowIs cells ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) ,
  (RowsAgreeExcept v cells cells)

noncomputable def pull_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) ,
forall (PreH1 : (1 <= v)) (PreH2 : (((2 * v) + 1) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Int) (arr)))) (PreH7 : (((@Zlength Int) (arr)) <= 100000)) (PreH8 : (PeriodsOK arr)) (PreH9 : (CellsShaped cells)) (PreH10 : (RowIs cells (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH11 : (RowIs cells ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) ,
  (RowPrefixIs cells v (NodeSlice (arr) (lo) (hi)) (0 : Int))

noncomputable def pull_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (r < 60)) (PreH2 : (1 <= v)) (PreH3 : (((2 * v) + 1) < 400020)) (PreH4 : (1 <= lo)) (PreH5 : (lo <= mid)) (PreH6 : (mid < hi)) (PreH7 : (hi <= ((@Zlength Int) (arr)))) (PreH8 : (((@Zlength Int) (arr)) <= 100000)) (PreH9 : ((0 : Int) <= r)) (PreH10 : (r <= 60)) (PreH11 : (PeriodsOK arr)) (PreH12 : (CellsShaped cellsr)) (PreH13 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH14 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH15 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH16 : (RowsAgreeExcept v cells cellsr)) ,
  (intArray2.mixed_full ( &( "seg" ) ) 400020 60 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((2 * v)) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (2 * v) cellsr __default)) (r))))) ((Znth (2 * v) cellsr __default)))) (cellsr)))
|--
  EX cellsr_2 : (List (List (Option Int))),
  “ (1 <= v) ” &&
  “ (((2 * v) + 1) < 400020) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= mid) ” &&
  “ (mid < hi) ” &&
  “ (hi <= ((@Zlength Int) (arr))) ” &&
  “ (((@Zlength Int) (arr)) <= 100000) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r < 60) ” &&
  “ (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (2 * v) cellsr __default)) (r)) = (delta ((NodeSlice (arr) (lo) (mid))) (r))) ” &&
  “ (1 <= ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (2 * v) cellsr __default)) (r))) ” &&
  “ (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (2 * v) cellsr __default)) (r)) <= (2 * ((mid - lo) + 1))) ” &&
  “ ((0 : Int) <= (Z.rem (r + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (2 * v) cellsr __default)) (r))) 60)) ” &&
  “ ((Z.rem (r + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (2 * v) cellsr __default)) (r))) 60) < 60) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cellsr_2) ” &&
  “ (RowIs cellsr_2 (2 * v) (NodeSlice (arr) (lo) (mid))) ” &&
  “ (RowIs cellsr_2 ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi))) ” &&
  “ (RowPrefixIs cellsr_2 v (NodeSlice (arr) (lo) (hi)) r) ” &&
  “ (RowsAgreeExcept v cells cellsr_2) ”
  &&  (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr_2)
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (r < 60)) (PreH2 : (1 <= v)) (PreH3 : (((2 * v) + 1) < 400020)) (PreH4 : (1 <= lo)) (PreH5 : (lo <= mid)) (PreH6 : (mid < hi)) (PreH7 : (hi <= ((@Zlength Int) (arr)))) (PreH8 : (((@Zlength Int) (arr)) <= 100000)) (PreH9 : ((0 : Int) <= r)) (PreH10 : (r <= 60)) (PreH11 : (PeriodsOK arr)) (PreH12 : (CellsShaped cellsr)) (PreH13 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH14 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH15 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH16 : (RowsAgreeExcept v cells cellsr)) ,
  TT && emp 
|--
  “ (RowsAgreeExcept v cells ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((2 * v)) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (2 * v) cellsr __default)) (r))))) ((Znth (2 * v) cellsr __default)))) (cellsr))) ” &&
  “ (RowPrefixIs ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((2 * v)) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (2 * v) cellsr __default)) (r))))) ((Znth (2 * v) cellsr __default)))) (cellsr)) v (NodeSlice (arr) (lo) (hi)) r) ” &&
  “ (RowIs ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((2 * v)) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (2 * v) cellsr __default)) (r))))) ((Znth (2 * v) cellsr __default)))) (cellsr)) ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi))) ” &&
  “ (RowIs ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((2 * v)) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (2 * v) cellsr __default)) (r))))) ((Znth (2 * v) cellsr __default)))) (cellsr)) (2 * v) (NodeSlice (arr) (lo) (mid))) ” &&
  “ (CellsShaped ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((2 * v)) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (2 * v) cellsr __default)) (r))))) ((Znth (2 * v) cellsr __default)))) (cellsr))) ” &&
  “ ((Z.rem (r + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (2 * v) cellsr __default)) (r))) 60) < 60) ” &&
  “ ((0 : Int) <= (Z.rem (r + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (2 * v) cellsr __default)) (r))) 60)) ” &&
  “ (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (2 * v) cellsr __default)) (r)) <= (2 * ((mid - lo) + 1))) ” &&
  “ (1 <= ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (2 * v) cellsr __default)) (r))) ” &&
  “ (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (2 * v) cellsr __default)) (r)) = (delta ((NodeSlice (arr) (lo) (mid))) (r))) ”
  &&  emp
)

noncomputable def pull_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (r < 60)) (PreH2 : (1 <= v)) (PreH3 : (((2 * v) + 1) < 400020)) (PreH4 : (1 <= lo)) (PreH5 : (lo <= mid)) (PreH6 : (mid < hi)) (PreH7 : (hi <= ((@Zlength Int) (arr)))) (PreH8 : (((@Zlength Int) (arr)) <= 100000)) (PreH9 : ((0 : Int) <= r)) (PreH10 : (r <= 60)) (PreH11 : (PeriodsOK arr)) (PreH12 : (CellsShaped cellsr)) (PreH13 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH14 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH15 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH16 : (RowsAgreeExcept v cells cellsr)) ,
  (RowsAgreeExcept v cells ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((2 * v)) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (2 * v) cellsr __default)) (r))))) ((Znth (2 * v) cellsr __default)))) (cellsr)))

noncomputable def pull_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (r < 60)) (PreH2 : (1 <= v)) (PreH3 : (((2 * v) + 1) < 400020)) (PreH4 : (1 <= lo)) (PreH5 : (lo <= mid)) (PreH6 : (mid < hi)) (PreH7 : (hi <= ((@Zlength Int) (arr)))) (PreH8 : (((@Zlength Int) (arr)) <= 100000)) (PreH9 : ((0 : Int) <= r)) (PreH10 : (r <= 60)) (PreH11 : (PeriodsOK arr)) (PreH12 : (CellsShaped cellsr)) (PreH13 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH14 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH15 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH16 : (RowsAgreeExcept v cells cellsr)) ,
  (RowPrefixIs ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((2 * v)) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (2 * v) cellsr __default)) (r))))) ((Znth (2 * v) cellsr __default)))) (cellsr)) v (NodeSlice (arr) (lo) (hi)) r)

noncomputable def pull_entail_wit_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (r < 60)) (PreH2 : (1 <= v)) (PreH3 : (((2 * v) + 1) < 400020)) (PreH4 : (1 <= lo)) (PreH5 : (lo <= mid)) (PreH6 : (mid < hi)) (PreH7 : (hi <= ((@Zlength Int) (arr)))) (PreH8 : (((@Zlength Int) (arr)) <= 100000)) (PreH9 : ((0 : Int) <= r)) (PreH10 : (r <= 60)) (PreH11 : (PeriodsOK arr)) (PreH12 : (CellsShaped cellsr)) (PreH13 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH14 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH15 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH16 : (RowsAgreeExcept v cells cellsr)) ,
  (RowIs ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((2 * v)) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (2 * v) cellsr __default)) (r))))) ((Znth (2 * v) cellsr __default)))) (cellsr)) ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))

noncomputable def pull_entail_wit_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (r < 60)) (PreH2 : (1 <= v)) (PreH3 : (((2 * v) + 1) < 400020)) (PreH4 : (1 <= lo)) (PreH5 : (lo <= mid)) (PreH6 : (mid < hi)) (PreH7 : (hi <= ((@Zlength Int) (arr)))) (PreH8 : (((@Zlength Int) (arr)) <= 100000)) (PreH9 : ((0 : Int) <= r)) (PreH10 : (r <= 60)) (PreH11 : (PeriodsOK arr)) (PreH12 : (CellsShaped cellsr)) (PreH13 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH14 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH15 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH16 : (RowsAgreeExcept v cells cellsr)) ,
  (RowIs ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((2 * v)) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (2 * v) cellsr __default)) (r))))) ((Znth (2 * v) cellsr __default)))) (cellsr)) (2 * v) (NodeSlice (arr) (lo) (mid)))

noncomputable def pull_entail_wit_2_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (r < 60)) (PreH2 : (1 <= v)) (PreH3 : (((2 * v) + 1) < 400020)) (PreH4 : (1 <= lo)) (PreH5 : (lo <= mid)) (PreH6 : (mid < hi)) (PreH7 : (hi <= ((@Zlength Int) (arr)))) (PreH8 : (((@Zlength Int) (arr)) <= 100000)) (PreH9 : ((0 : Int) <= r)) (PreH10 : (r <= 60)) (PreH11 : (PeriodsOK arr)) (PreH12 : (CellsShaped cellsr)) (PreH13 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH14 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH15 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH16 : (RowsAgreeExcept v cells cellsr)) ,
  (CellsShaped ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((2 * v)) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (2 * v) cellsr __default)) (r))))) ((Znth (2 * v) cellsr __default)))) (cellsr)))

noncomputable def pull_entail_wit_2_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (r < 60)) (PreH2 : (1 <= v)) (PreH3 : (((2 * v) + 1) < 400020)) (PreH4 : (1 <= lo)) (PreH5 : (lo <= mid)) (PreH6 : (mid < hi)) (PreH7 : (hi <= ((@Zlength Int) (arr)))) (PreH8 : (((@Zlength Int) (arr)) <= 100000)) (PreH9 : ((0 : Int) <= r)) (PreH10 : (r <= 60)) (PreH11 : (PeriodsOK arr)) (PreH12 : (CellsShaped cellsr)) (PreH13 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH14 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH15 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH16 : (RowsAgreeExcept v cells cellsr)) ,
  ((Z.rem (r + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (2 * v) cellsr __default)) (r))) 60) < 60)

noncomputable def pull_entail_wit_2_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (r < 60)) (PreH2 : (1 <= v)) (PreH3 : (((2 * v) + 1) < 400020)) (PreH4 : (1 <= lo)) (PreH5 : (lo <= mid)) (PreH6 : (mid < hi)) (PreH7 : (hi <= ((@Zlength Int) (arr)))) (PreH8 : (((@Zlength Int) (arr)) <= 100000)) (PreH9 : ((0 : Int) <= r)) (PreH10 : (r <= 60)) (PreH11 : (PeriodsOK arr)) (PreH12 : (CellsShaped cellsr)) (PreH13 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH14 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH15 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH16 : (RowsAgreeExcept v cells cellsr)) ,
  ((0 : Int) <= (Z.rem (r + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (2 * v) cellsr __default)) (r))) 60))

noncomputable def pull_entail_wit_2_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (r < 60)) (PreH2 : (1 <= v)) (PreH3 : (((2 * v) + 1) < 400020)) (PreH4 : (1 <= lo)) (PreH5 : (lo <= mid)) (PreH6 : (mid < hi)) (PreH7 : (hi <= ((@Zlength Int) (arr)))) (PreH8 : (((@Zlength Int) (arr)) <= 100000)) (PreH9 : ((0 : Int) <= r)) (PreH10 : (r <= 60)) (PreH11 : (PeriodsOK arr)) (PreH12 : (CellsShaped cellsr)) (PreH13 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH14 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH15 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH16 : (RowsAgreeExcept v cells cellsr)) ,
  (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (2 * v) cellsr __default)) (r)) <= (2 * ((mid - lo) + 1)))

noncomputable def pull_entail_wit_2_split_goal_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (r < 60)) (PreH2 : (1 <= v)) (PreH3 : (((2 * v) + 1) < 400020)) (PreH4 : (1 <= lo)) (PreH5 : (lo <= mid)) (PreH6 : (mid < hi)) (PreH7 : (hi <= ((@Zlength Int) (arr)))) (PreH8 : (((@Zlength Int) (arr)) <= 100000)) (PreH9 : ((0 : Int) <= r)) (PreH10 : (r <= 60)) (PreH11 : (PeriodsOK arr)) (PreH12 : (CellsShaped cellsr)) (PreH13 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH14 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH15 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH16 : (RowsAgreeExcept v cells cellsr)) ,
  (1 <= ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (2 * v) cellsr __default)) (r)))

noncomputable def pull_entail_wit_2_split_goal_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (r < 60)) (PreH2 : (1 <= v)) (PreH3 : (((2 * v) + 1) < 400020)) (PreH4 : (1 <= lo)) (PreH5 : (lo <= mid)) (PreH6 : (mid < hi)) (PreH7 : (hi <= ((@Zlength Int) (arr)))) (PreH8 : (((@Zlength Int) (arr)) <= 100000)) (PreH9 : ((0 : Int) <= r)) (PreH10 : (r <= 60)) (PreH11 : (PeriodsOK arr)) (PreH12 : (CellsShaped cellsr)) (PreH13 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH14 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH15 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH16 : (RowsAgreeExcept v cells cellsr)) ,
  (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (2 * v) cellsr __default)) (r)) = (delta ((NodeSlice (arr) (lo) (mid))) (r)))

noncomputable def pull_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) (left : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (1 <= v)) (PreH2 : (((2 * v) + 1) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Int) (arr)))) (PreH7 : (((@Zlength Int) (arr)) <= 100000)) (PreH8 : ((0 : Int) <= r)) (PreH9 : (r < 60)) (PreH10 : (left = (delta ((NodeSlice (arr) (lo) (mid))) (r)))) (PreH11 : (1 <= left)) (PreH12 : (left <= (2 * ((mid - lo) + 1)))) (PreH13 : ((0 : Int) <= (Z.rem (r + left) 60))) (PreH14 : ((Z.rem (r + left) 60) < 60)) (PreH15 : (PeriodsOK arr)) (PreH16 : (CellsShaped cellsr)) (PreH17 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH18 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  (intArray2.mixed_full ( &( "seg" ) ) 400020 60 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) ((left + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60))))))) ((Znth v ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (((2 * v) + 1)) (((@replace_Znth (Option Int)) ((Z.rem (r + left) 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60)))))) ((Znth ((2 * v) + 1) cellsr __default)))) (cellsr)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (((2 * v) + 1)) (((@replace_Znth (Option Int)) ((Z.rem (r + left) 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60)))))) ((Znth ((2 * v) + 1) cellsr __default)))) (cellsr)))))
|--
  EX cellsr_2 : (List (List (Option Int))),
  “ (1 <= v) ” &&
  “ (((2 * v) + 1) < 400020) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= mid) ” &&
  “ (mid < hi) ” &&
  “ (hi <= ((@Zlength Int) (arr))) ” &&
  “ (((@Zlength Int) (arr)) <= 100000) ” &&
  “ ((0 : Int) <= (r + 1)) ” &&
  “ ((r + 1) <= 60) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cellsr_2) ” &&
  “ (RowIs cellsr_2 (2 * v) (NodeSlice (arr) (lo) (mid))) ” &&
  “ (RowIs cellsr_2 ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi))) ” &&
  “ (RowPrefixIs cellsr_2 v (NodeSlice (arr) (lo) (hi)) (r + 1)) ” &&
  “ (RowsAgreeExcept v cells cellsr_2) ”
  &&  (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr_2)
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) (left : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (1 <= v)) (PreH2 : (((2 * v) + 1) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Int) (arr)))) (PreH7 : (((@Zlength Int) (arr)) <= 100000)) (PreH8 : ((0 : Int) <= r)) (PreH9 : (r < 60)) (PreH10 : (left = (delta ((NodeSlice (arr) (lo) (mid))) (r)))) (PreH11 : (1 <= left)) (PreH12 : (left <= (2 * ((mid - lo) + 1)))) (PreH13 : ((0 : Int) <= (Z.rem (r + left) 60))) (PreH14 : ((Z.rem (r + left) 60) < 60)) (PreH15 : (PeriodsOK arr)) (PreH16 : (CellsShaped cellsr)) (PreH17 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH18 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  TT && emp 
|--
  “ (RowsAgreeExcept v cells ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) ((left + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60))))))) ((Znth v ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (((2 * v) + 1)) (((@replace_Znth (Option Int)) ((Z.rem (r + left) 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60)))))) ((Znth ((2 * v) + 1) cellsr __default)))) (cellsr)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (((2 * v) + 1)) (((@replace_Znth (Option Int)) ((Z.rem (r + left) 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60)))))) ((Znth ((2 * v) + 1) cellsr __default)))) (cellsr))))) ” &&
  “ (RowPrefixIs ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) ((left + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60))))))) ((Znth v ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (((2 * v) + 1)) (((@replace_Znth (Option Int)) ((Z.rem (r + left) 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60)))))) ((Znth ((2 * v) + 1) cellsr __default)))) (cellsr)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (((2 * v) + 1)) (((@replace_Znth (Option Int)) ((Z.rem (r + left) 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60)))))) ((Znth ((2 * v) + 1) cellsr __default)))) (cellsr)))) v (NodeSlice (arr) (lo) (hi)) (r + 1)) ” &&
  “ (RowIs ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) ((left + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60))))))) ((Znth v ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (((2 * v) + 1)) (((@replace_Znth (Option Int)) ((Z.rem (r + left) 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60)))))) ((Znth ((2 * v) + 1) cellsr __default)))) (cellsr)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (((2 * v) + 1)) (((@replace_Znth (Option Int)) ((Z.rem (r + left) 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60)))))) ((Znth ((2 * v) + 1) cellsr __default)))) (cellsr)))) ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi))) ” &&
  “ (RowIs ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) ((left + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60))))))) ((Znth v ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (((2 * v) + 1)) (((@replace_Znth (Option Int)) ((Z.rem (r + left) 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60)))))) ((Znth ((2 * v) + 1) cellsr __default)))) (cellsr)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (((2 * v) + 1)) (((@replace_Znth (Option Int)) ((Z.rem (r + left) 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60)))))) ((Znth ((2 * v) + 1) cellsr __default)))) (cellsr)))) (2 * v) (NodeSlice (arr) (lo) (mid))) ” &&
  “ (CellsShaped ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) ((left + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60))))))) ((Znth v ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (((2 * v) + 1)) (((@replace_Znth (Option Int)) ((Z.rem (r + left) 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60)))))) ((Znth ((2 * v) + 1) cellsr __default)))) (cellsr)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (((2 * v) + 1)) (((@replace_Znth (Option Int)) ((Z.rem (r + left) 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60)))))) ((Znth ((2 * v) + 1) cellsr __default)))) (cellsr))))) ”
  &&  emp
)

noncomputable def pull_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) (left : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (1 <= v)) (PreH2 : (((2 * v) + 1) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Int) (arr)))) (PreH7 : (((@Zlength Int) (arr)) <= 100000)) (PreH8 : ((0 : Int) <= r)) (PreH9 : (r < 60)) (PreH10 : (left = (delta ((NodeSlice (arr) (lo) (mid))) (r)))) (PreH11 : (1 <= left)) (PreH12 : (left <= (2 * ((mid - lo) + 1)))) (PreH13 : ((0 : Int) <= (Z.rem (r + left) 60))) (PreH14 : ((Z.rem (r + left) 60) < 60)) (PreH15 : (PeriodsOK arr)) (PreH16 : (CellsShaped cellsr)) (PreH17 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH18 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  (RowsAgreeExcept v cells ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) ((left + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60))))))) ((Znth v ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (((2 * v) + 1)) (((@replace_Znth (Option Int)) ((Z.rem (r + left) 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60)))))) ((Znth ((2 * v) + 1) cellsr __default)))) (cellsr)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (((2 * v) + 1)) (((@replace_Znth (Option Int)) ((Z.rem (r + left) 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60)))))) ((Znth ((2 * v) + 1) cellsr __default)))) (cellsr)))))

noncomputable def pull_entail_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) (left : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (1 <= v)) (PreH2 : (((2 * v) + 1) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Int) (arr)))) (PreH7 : (((@Zlength Int) (arr)) <= 100000)) (PreH8 : ((0 : Int) <= r)) (PreH9 : (r < 60)) (PreH10 : (left = (delta ((NodeSlice (arr) (lo) (mid))) (r)))) (PreH11 : (1 <= left)) (PreH12 : (left <= (2 * ((mid - lo) + 1)))) (PreH13 : ((0 : Int) <= (Z.rem (r + left) 60))) (PreH14 : ((Z.rem (r + left) 60) < 60)) (PreH15 : (PeriodsOK arr)) (PreH16 : (CellsShaped cellsr)) (PreH17 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH18 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  (RowPrefixIs ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) ((left + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60))))))) ((Znth v ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (((2 * v) + 1)) (((@replace_Znth (Option Int)) ((Z.rem (r + left) 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60)))))) ((Znth ((2 * v) + 1) cellsr __default)))) (cellsr)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (((2 * v) + 1)) (((@replace_Znth (Option Int)) ((Z.rem (r + left) 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60)))))) ((Znth ((2 * v) + 1) cellsr __default)))) (cellsr)))) v (NodeSlice (arr) (lo) (hi)) (r + 1))

noncomputable def pull_entail_wit_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) (left : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (1 <= v)) (PreH2 : (((2 * v) + 1) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Int) (arr)))) (PreH7 : (((@Zlength Int) (arr)) <= 100000)) (PreH8 : ((0 : Int) <= r)) (PreH9 : (r < 60)) (PreH10 : (left = (delta ((NodeSlice (arr) (lo) (mid))) (r)))) (PreH11 : (1 <= left)) (PreH12 : (left <= (2 * ((mid - lo) + 1)))) (PreH13 : ((0 : Int) <= (Z.rem (r + left) 60))) (PreH14 : ((Z.rem (r + left) 60) < 60)) (PreH15 : (PeriodsOK arr)) (PreH16 : (CellsShaped cellsr)) (PreH17 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH18 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  (RowIs ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) ((left + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60))))))) ((Znth v ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (((2 * v) + 1)) (((@replace_Znth (Option Int)) ((Z.rem (r + left) 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60)))))) ((Znth ((2 * v) + 1) cellsr __default)))) (cellsr)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (((2 * v) + 1)) (((@replace_Znth (Option Int)) ((Z.rem (r + left) 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60)))))) ((Znth ((2 * v) + 1) cellsr __default)))) (cellsr)))) ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))

noncomputable def pull_entail_wit_3_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) (left : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (1 <= v)) (PreH2 : (((2 * v) + 1) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Int) (arr)))) (PreH7 : (((@Zlength Int) (arr)) <= 100000)) (PreH8 : ((0 : Int) <= r)) (PreH9 : (r < 60)) (PreH10 : (left = (delta ((NodeSlice (arr) (lo) (mid))) (r)))) (PreH11 : (1 <= left)) (PreH12 : (left <= (2 * ((mid - lo) + 1)))) (PreH13 : ((0 : Int) <= (Z.rem (r + left) 60))) (PreH14 : ((Z.rem (r + left) 60) < 60)) (PreH15 : (PeriodsOK arr)) (PreH16 : (CellsShaped cellsr)) (PreH17 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH18 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  (RowIs ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) ((left + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60))))))) ((Znth v ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (((2 * v) + 1)) (((@replace_Znth (Option Int)) ((Z.rem (r + left) 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60)))))) ((Znth ((2 * v) + 1) cellsr __default)))) (cellsr)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (((2 * v) + 1)) (((@replace_Znth (Option Int)) ((Z.rem (r + left) 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60)))))) ((Znth ((2 * v) + 1) cellsr __default)))) (cellsr)))) (2 * v) (NodeSlice (arr) (lo) (mid)))

noncomputable def pull_entail_wit_3_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) (left : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (1 <= v)) (PreH2 : (((2 * v) + 1) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Int) (arr)))) (PreH7 : (((@Zlength Int) (arr)) <= 100000)) (PreH8 : ((0 : Int) <= r)) (PreH9 : (r < 60)) (PreH10 : (left = (delta ((NodeSlice (arr) (lo) (mid))) (r)))) (PreH11 : (1 <= left)) (PreH12 : (left <= (2 * ((mid - lo) + 1)))) (PreH13 : ((0 : Int) <= (Z.rem (r + left) 60))) (PreH14 : ((Z.rem (r + left) 60) < 60)) (PreH15 : (PeriodsOK arr)) (PreH16 : (CellsShaped cellsr)) (PreH17 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH18 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  (CellsShaped ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) ((left + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60))))))) ((Znth v ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (((2 * v) + 1)) (((@replace_Znth (Option Int)) ((Z.rem (r + left) 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60)))))) ((Znth ((2 * v) + 1) cellsr __default)))) (cellsr)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (((2 * v) + 1)) (((@replace_Znth (Option Int)) ((Z.rem (r + left) 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60)))))) ((Znth ((2 * v) + 1) cellsr __default)))) (cellsr)))))

noncomputable def pull_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (PreH1 : (r >= 60)) (PreH2 : (1 <= v)) (PreH3 : (((2 * v) + 1) < 400020)) (PreH4 : (1 <= lo)) (PreH5 : (lo <= mid)) (PreH6 : (mid < hi)) (PreH7 : (hi <= ((@Zlength Int) (arr)))) (PreH8 : (((@Zlength Int) (arr)) <= 100000)) (PreH9 : ((0 : Int) <= r)) (PreH10 : (r <= 60)) (PreH11 : (PeriodsOK arr)) (PreH12 : (CellsShaped cellsr)) (PreH13 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH14 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH15 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH16 : (RowsAgreeExcept v cells cellsr)) ,
  (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr)
|--
  EX cells1 : (List (List (Option Int))),
  “ (CellsShaped cells1) ” &&
  “ (RowIs cells1 v (NodeSlice (arr) (lo) (hi))) ” &&
  “ (RowsAgreeExcept v cells cells1) ”
  &&  (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (PreH1 : (r >= 60)) (PreH2 : (1 <= v)) (PreH3 : (((2 * v) + 1) < 400020)) (PreH4 : (1 <= lo)) (PreH5 : (lo <= mid)) (PreH6 : (mid < hi)) (PreH7 : (hi <= ((@Zlength Int) (arr)))) (PreH8 : (((@Zlength Int) (arr)) <= 100000)) (PreH9 : ((0 : Int) <= r)) (PreH10 : (r <= 60)) (PreH11 : (PeriodsOK arr)) (PreH12 : (CellsShaped cellsr)) (PreH13 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH14 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH15 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH16 : (RowsAgreeExcept v cells cellsr)) ,
  TT && emp 
|--
  “ (RowIs cellsr v (NodeSlice (arr) (lo) (hi))) ”
  &&  emp
)

noncomputable def pull_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (PreH1 : (r >= 60)) (PreH2 : (1 <= v)) (PreH3 : (((2 * v) + 1) < 400020)) (PreH4 : (1 <= lo)) (PreH5 : (lo <= mid)) (PreH6 : (mid < hi)) (PreH7 : (hi <= ((@Zlength Int) (arr)))) (PreH8 : (((@Zlength Int) (arr)) <= 100000)) (PreH9 : ((0 : Int) <= r)) (PreH10 : (r <= 60)) (PreH11 : (PeriodsOK arr)) (PreH12 : (CellsShaped cellsr)) (PreH13 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH14 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH15 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH16 : (RowsAgreeExcept v cells cellsr)) ,
  (RowIs cellsr v (NodeSlice (arr) (lo) (hi)))

noncomputable def pull_partial_solve_wit_1_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (r < 60)) (PreH2 : (1 <= v)) (PreH3 : (((2 * v) + 1) < 400020)) (PreH4 : (1 <= lo)) (PreH5 : (lo <= mid)) (PreH6 : (mid < hi)) (PreH7 : (hi <= ((@Zlength Int) (arr)))) (PreH8 : (((@Zlength Int) (arr)) <= 100000)) (PreH9 : ((0 : Int) <= r)) (PreH10 : (r <= 60)) (PreH11 : (PeriodsOK arr)) (PreH12 : (CellsShaped cellsr)) (PreH13 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH14 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH15 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH16 : (RowsAgreeExcept v cells cellsr)) ,
  ((( &( "left" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_def  (Znth (2 * v) cellsr __default) r) ”
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (r <= INT_MAX)) (PreH2 : (v <= INT_MAX)) (PreH3 : (r >= INT_MIN)) (PreH4 : (v >= INT_MIN)) (PreH5 : (r < 60)) (PreH6 : (1 <= v)) (PreH7 : (((2 * v) + 1) < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= mid)) (PreH10 : (mid < hi)) (PreH11 : (hi <= ((@Zlength Int) (arr)))) (PreH12 : (((@Zlength Int) (arr)) <= 100000)) (PreH13 : ((0 : Int) <= r)) (PreH14 : (r <= 60)) (PreH15 : (PeriodsOK arr)) (PreH16 : (CellsShaped cellsr)) (PreH17 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH18 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  ((( &( "left" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_def  (Znth (2 * v) cellsr __default) r) ”
)

noncomputable def pull_partial_solve_wit_1_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (r <= INT_MAX)) (PreH2 : (v <= INT_MAX)) (PreH3 : (r >= INT_MIN)) (PreH4 : (v >= INT_MIN)) (PreH5 : (r < 60)) (PreH6 : (1 <= v)) (PreH7 : (((2 * v) + 1) < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= mid)) (PreH10 : (mid < hi)) (PreH11 : (hi <= ((@Zlength Int) (arr)))) (PreH12 : (((@Zlength Int) (arr)) <= 100000)) (PreH13 : ((0 : Int) <= r)) (PreH14 : (r <= 60)) (PreH15 : (PeriodsOK arr)) (PreH16 : (CellsShaped cellsr)) (PreH17 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH18 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  ((( &( "left" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_def  (Znth (2 * v) cellsr __default) r) ”

noncomputable def pull_partial_solve_wit_1_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (r < 60)) (PreH2 : (1 <= v)) (PreH3 : (((2 * v) + 1) < 400020)) (PreH4 : (1 <= lo)) (PreH5 : (lo <= mid)) (PreH6 : (mid < hi)) (PreH7 : (hi <= ((@Zlength Int) (arr)))) (PreH8 : (((@Zlength Int) (arr)) <= 100000)) (PreH9 : ((0 : Int) <= r)) (PreH10 : (r <= 60)) (PreH11 : (PeriodsOK arr)) (PreH12 : (CellsShaped cellsr)) (PreH13 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH14 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH15 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH16 : (RowsAgreeExcept v cells cellsr)) ,
  (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr)
|--
  “ (r < 60) ” &&
  “ (1 <= v) ” &&
  “ (((2 * v) + 1) < 400020) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= mid) ” &&
  “ (mid < hi) ” &&
  “ (hi <= ((@Zlength Int) (arr))) ” &&
  “ (((@Zlength Int) (arr)) <= 100000) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r <= 60) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cellsr) ” &&
  “ (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid))) ” &&
  “ (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi))) ” &&
  “ (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r) ” &&
  “ (RowsAgreeExcept v cells cellsr) ”
  &&  ((((( &( "seg" ) ) + ((2 * v) * (sizeof(INT) * 60))) + (r * sizeof(INT)))) # Int |-> (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (2 * v) cellsr __default)) (r))))
  ** (intArray.mixed_missing_i (( &( "seg" ) ) + ((2 * v) * (sizeof(INT) * 60))) r (0 : Int) 60 (Znth (2 * v) cellsr __default))
  ** (intArray2.mixed_missing_i ( &( "seg" ) ) (2 * v) (0 : Int) 400020 60 cellsr)

noncomputable def pull_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  pull_partial_solve_wit_1_pure (programVariables := programVariables) -> pull_partial_solve_wit_1_aux (programVariables := programVariables)

noncomputable def pull_partial_solve_wit_2_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) (left : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (1 <= v)) (PreH2 : (((2 * v) + 1) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Int) (arr)))) (PreH7 : (((@Zlength Int) (arr)) <= 100000)) (PreH8 : ((0 : Int) <= r)) (PreH9 : (r < 60)) (PreH10 : (left = (delta ((NodeSlice (arr) (lo) (mid))) (r)))) (PreH11 : (1 <= left)) (PreH12 : (left <= (2 * ((mid - lo) + 1)))) (PreH13 : ((0 : Int) <= (Z.rem (r + left) 60))) (PreH14 : ((Z.rem (r + left) 60) < 60)) (PreH15 : (PeriodsOK arr)) (PreH16 : (CellsShaped cellsr)) (PreH17 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH18 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_def  (Znth ((2 * v) + 1) cellsr __default) (Z.rem (r + left) 60)) ”
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) (left : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (left <= INT_MAX)) (PreH2 : (r <= INT_MAX)) (PreH3 : (v <= INT_MAX)) (PreH4 : (left >= INT_MIN)) (PreH5 : (r >= INT_MIN)) (PreH6 : (v >= INT_MIN)) (PreH7 : (1 <= v)) (PreH8 : (((2 * v) + 1) < 400020)) (PreH9 : (1 <= lo)) (PreH10 : (lo <= mid)) (PreH11 : (mid < hi)) (PreH12 : (hi <= ((@Zlength Int) (arr)))) (PreH13 : (((@Zlength Int) (arr)) <= 100000)) (PreH14 : ((0 : Int) <= r)) (PreH15 : (r < 60)) (PreH16 : (left = (delta ((NodeSlice (arr) (lo) (mid))) (r)))) (PreH17 : (1 <= left)) (PreH18 : (left <= (2 * ((mid - lo) + 1)))) (PreH19 : ((0 : Int) <= (Z.rem (r + left) 60))) (PreH20 : ((Z.rem (r + left) 60) < 60)) (PreH21 : (PeriodsOK arr)) (PreH22 : (CellsShaped cellsr)) (PreH23 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH24 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH25 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH26 : (RowsAgreeExcept v cells cellsr)) ,
  ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_def  (Znth ((2 * v) + 1) cellsr __default) (Z.rem (r + left) 60)) ”
)

noncomputable def pull_partial_solve_wit_2_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) (left : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (left <= INT_MAX)) (PreH2 : (r <= INT_MAX)) (PreH3 : (v <= INT_MAX)) (PreH4 : (left >= INT_MIN)) (PreH5 : (r >= INT_MIN)) (PreH6 : (v >= INT_MIN)) (PreH7 : (1 <= v)) (PreH8 : (((2 * v) + 1) < 400020)) (PreH9 : (1 <= lo)) (PreH10 : (lo <= mid)) (PreH11 : (mid < hi)) (PreH12 : (hi <= ((@Zlength Int) (arr)))) (PreH13 : (((@Zlength Int) (arr)) <= 100000)) (PreH14 : ((0 : Int) <= r)) (PreH15 : (r < 60)) (PreH16 : (left = (delta ((NodeSlice (arr) (lo) (mid))) (r)))) (PreH17 : (1 <= left)) (PreH18 : (left <= (2 * ((mid - lo) + 1)))) (PreH19 : ((0 : Int) <= (Z.rem (r + left) 60))) (PreH20 : ((Z.rem (r + left) 60) < 60)) (PreH21 : (PeriodsOK arr)) (PreH22 : (CellsShaped cellsr)) (PreH23 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH24 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH25 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH26 : (RowsAgreeExcept v cells cellsr)) ,
  ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_def  (Znth ((2 * v) + 1) cellsr __default) (Z.rem (r + left) 60)) ”

noncomputable def pull_partial_solve_wit_2_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) (left : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (1 <= v)) (PreH2 : (((2 * v) + 1) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Int) (arr)))) (PreH7 : (((@Zlength Int) (arr)) <= 100000)) (PreH8 : ((0 : Int) <= r)) (PreH9 : (r < 60)) (PreH10 : (left = (delta ((NodeSlice (arr) (lo) (mid))) (r)))) (PreH11 : (1 <= left)) (PreH12 : (left <= (2 * ((mid - lo) + 1)))) (PreH13 : ((0 : Int) <= (Z.rem (r + left) 60))) (PreH14 : ((Z.rem (r + left) 60) < 60)) (PreH15 : (PeriodsOK arr)) (PreH16 : (CellsShaped cellsr)) (PreH17 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH18 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr)
|--
  “ (1 <= v) ” &&
  “ (((2 * v) + 1) < 400020) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= mid) ” &&
  “ (mid < hi) ” &&
  “ (hi <= ((@Zlength Int) (arr))) ” &&
  “ (((@Zlength Int) (arr)) <= 100000) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r < 60) ” &&
  “ (left = (delta ((NodeSlice (arr) (lo) (mid))) (r))) ” &&
  “ (1 <= left) ” &&
  “ (left <= (2 * ((mid - lo) + 1))) ” &&
  “ ((0 : Int) <= (Z.rem (r + left) 60)) ” &&
  “ ((Z.rem (r + left) 60) < 60) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cellsr) ” &&
  “ (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid))) ” &&
  “ (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi))) ” &&
  “ (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r) ” &&
  “ (RowsAgreeExcept v cells cellsr) ”
  &&  ((((( &( "seg" ) ) + (((2 * v) + 1) * (sizeof(INT) * 60))) + ((Z.rem (r + left) 60) * sizeof(INT)))) # Int |-> (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60)))))
  ** (intArray.mixed_missing_i (( &( "seg" ) ) + (((2 * v) + 1) * (sizeof(INT) * 60))) (Z.rem (r + left) 60) (0 : Int) 60 (Znth ((2 * v) + 1) cellsr __default))
  ** (intArray2.mixed_missing_i ( &( "seg" ) ) ((2 * v) + 1) (0 : Int) 400020 60 cellsr)

noncomputable def pull_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  pull_partial_solve_wit_2_pure (programVariables := programVariables) -> pull_partial_solve_wit_2_aux (programVariables := programVariables)

noncomputable def pull_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) (left : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (1 <= v)) (PreH2 : (((2 * v) + 1) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Int) (arr)))) (PreH7 : (((@Zlength Int) (arr)) <= 100000)) (PreH8 : ((0 : Int) <= r)) (PreH9 : (r < 60)) (PreH10 : (left = (delta ((NodeSlice (arr) (lo) (mid))) (r)))) (PreH11 : (1 <= left)) (PreH12 : (left <= (2 * ((mid - lo) + 1)))) (PreH13 : ((0 : Int) <= (Z.rem (r + left) 60))) (PreH14 : ((Z.rem (r + left) 60) < 60)) (PreH15 : (PeriodsOK arr)) (PreH16 : (CellsShaped cellsr)) (PreH17 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH18 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  (intArray2.mixed_full ( &( "seg" ) ) 400020 60 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (((2 * v) + 1)) (((@replace_Znth (Option Int)) ((Z.rem (r + left) 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60)))))) ((Znth ((2 * v) + 1) cellsr __default)))) (cellsr)))
|--
  “ (1 <= v) ” &&
  “ (((2 * v) + 1) < 400020) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= mid) ” &&
  “ (mid < hi) ” &&
  “ (hi <= ((@Zlength Int) (arr))) ” &&
  “ (((@Zlength Int) (arr)) <= 100000) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r < 60) ” &&
  “ (left = (delta ((NodeSlice (arr) (lo) (mid))) (r))) ” &&
  “ (1 <= left) ” &&
  “ (left <= (2 * ((mid - lo) + 1))) ” &&
  “ ((0 : Int) <= (Z.rem (r + left) 60)) ” &&
  “ ((Z.rem (r + left) 60) < 60) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cellsr) ” &&
  “ (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid))) ” &&
  “ (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi))) ” &&
  “ (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r) ” &&
  “ (RowsAgreeExcept v cells cellsr) ”
  &&  ((((( &( "seg" ) ) + (v * (sizeof(INT) * 60))) + (r * sizeof(INT)))) # Int |->_)
  ** (intArray.mixed_missing_i (( &( "seg" ) ) + (v * (sizeof(INT) * 60))) r (0 : Int) 60 (Znth v ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (((2 * v) + 1)) (((@replace_Znth (Option Int)) ((Z.rem (r + left) 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60)))))) ((Znth ((2 * v) + 1) cellsr __default)))) (cellsr)) __default))
  ** (intArray2.mixed_missing_i ( &( "seg" ) ) v (0 : Int) 400020 60 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (((2 * v) + 1)) (((@replace_Znth (Option Int)) ((Z.rem (r + left) 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60)))))) ((Znth ((2 * v) + 1) cellsr __default)))) (cellsr)))

noncomputable def build_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo = hi)) (PreH2 : (NodeFits v lo hi)) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Int) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (PeriodsOK arr)) (PreH8 : (CellsShaped cells)) ,
  ((( &( "r" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def build_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (PreH1 : (lo = hi)) (PreH2 : (NodeFits v lo hi)) (PreH3 : (1 <= v)) (PreH4 : (v < 400020)) (PreH5 : (1 <= lo)) (PreH6 : (lo <= n)) (PreH7 : (hi <= n)) (PreH8 : (n = ((@Zlength Int) (arr)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH12 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH13 : ((0 : Int) <= r)) (PreH14 : (r <= 60)) (PreH15 : (PeriodsOK arr)) (PreH16 : (CellsShaped cellsr)) (PreH17 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH18 : (RowsAgreeExcept v cells cellsr)) ,
  ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr)
|--
  “ (60 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 60) ”

noncomputable def build_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : ((Z.rem r (Znth (lo - 1) arr (0 : Int))) = (0 : Int))) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= n)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH14 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r <= 60)) (PreH17 : (PeriodsOK arr)) (PreH18 : (CellsShaped cellsr)) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  (intArray2.mixed_full ( &( "seg" ) ) 400020 60 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (2))) ((Znth v cellsr __default)))) (cellsr)))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "r" ) )) # Int |-> (r))
|--
  “ ((r + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (r + 1)) ”

noncomputable def build_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : ((Z.rem r (Znth (lo - 1) arr (0 : Int))) = (0 : Int))) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= n)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH14 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r <= 60)) (PreH17 : (PeriodsOK arr)) (PreH18 : (CellsShaped cellsr)) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  (intArray2.mixed_full ( &( "seg" ) ) 400020 60 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (2))) ((Znth v cellsr __default)))) (cellsr)))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "r" ) )) # Int |-> (r))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def build_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : ((Z.rem r (Znth (lo - 1) arr (0 : Int))) ≠ (0 : Int))) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= n)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH14 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r <= 60)) (PreH17 : (PeriodsOK arr)) (PreH18 : (CellsShaped cellsr)) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  (intArray2.mixed_full ( &( "seg" ) ) 400020 60 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (1))) ((Znth v cellsr __default)))) (cellsr)))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "r" ) )) # Int |-> (r))
|--
  “ ((r + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (r + 1)) ”

noncomputable def build_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : ((Z.rem r (Znth (lo - 1) arr (0 : Int))) ≠ (0 : Int))) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= n)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH14 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r <= 60)) (PreH17 : (PeriodsOK arr)) (PreH18 : (CellsShaped cellsr)) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  (intArray2.mixed_full ( &( "seg" ) ) 400020 60 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (1))) ((Znth v cellsr __default)))) (cellsr)))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "r" ) )) # Int |-> (r))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def build_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (PreH1 : (r < 60)) (PreH2 : (lo = hi)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= n)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Int) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH13 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH14 : ((0 : Int) <= r)) (PreH15 : (r <= 60)) (PreH16 : (PeriodsOK arr)) (PreH17 : (CellsShaped cellsr)) (PreH18 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH19 : (RowsAgreeExcept v cells cellsr)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr)
|--
  “ ((r ≠ (INT_MIN)) ∨ ((Znth (lo - 1) arr (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth (lo - 1) arr (0 : Int)) ≠ (0 : Int)) ”

noncomputable def build_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (PreH1 : (r < 60)) (PreH2 : (lo = hi)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= n)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Int) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH13 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH14 : ((0 : Int) <= r)) (PreH15 : (r <= 60)) (PreH16 : (PeriodsOK arr)) (PreH17 : (CellsShaped cellsr)) (PreH18 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH19 : (RowsAgreeExcept v cells cellsr)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def build_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (PreH1 : ((Z.rem r (Znth (lo - 1) arr (0 : Int))) = (0 : Int))) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= n)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH14 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r <= 60)) (PreH17 : (PeriodsOK arr)) (PreH18 : (CellsShaped cellsr)) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def build_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (PreH1 : ((Z.rem r (Znth (lo - 1) arr (0 : Int))) ≠ (0 : Int))) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= n)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH14 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r <= 60)) (PreH17 : (PeriodsOK arr)) (PreH18 : (CellsShaped cellsr)) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def build_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo ≠ hi)) (PreH2 : (NodeFits v lo hi)) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Int) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (PeriodsOK arr)) (PreH8 : (CellsShaped cells)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (((lo + hi) ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def build_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo ≠ hi)) (PreH2 : (NodeFits v lo hi)) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Int) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (PeriodsOK arr)) (PreH8 : (CellsShaped cells)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((lo + hi) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (lo + hi)) ”
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo ≠ hi)) (PreH2 : (NodeFits v lo hi)) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Int) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (PeriodsOK arr)) (PreH8 : (CellsShaped cells)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((lo + hi) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (lo + hi)) ”
)

noncomputable def build_safety_wit_12_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo ≠ hi)) (PreH2 : (NodeFits v lo hi)) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Int) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (PeriodsOK arr)) (PreH8 : (CellsShaped cells)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((lo + hi) <= INT_MAX) ”

noncomputable def build_safety_wit_12_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo ≠ hi)) (PreH2 : (NodeFits v lo hi)) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Int) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (PeriodsOK arr)) (PreH8 : (CellsShaped cells)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((INT_MIN) <= (lo + hi)) ”

noncomputable def build_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo ≠ hi)) (PreH2 : (NodeFits v lo hi)) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Int) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (PeriodsOK arr)) (PreH8 : (CellsShaped cells)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def build_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo ≠ hi)) (PreH2 : (NodeFits v lo hi)) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Int) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (PeriodsOK arr)) (PreH8 : (CellsShaped cells)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((2 * v) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * v)) ”
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo ≠ hi)) (PreH2 : (NodeFits v lo hi)) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Int) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (PeriodsOK arr)) (PreH8 : (CellsShaped cells)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((2 * v) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * v)) ”
)

noncomputable def build_safety_wit_14_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo ≠ hi)) (PreH2 : (NodeFits v lo hi)) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Int) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (PeriodsOK arr)) (PreH8 : (CellsShaped cells)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((2 * v) <= INT_MAX) ”

noncomputable def build_safety_wit_14_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo ≠ hi)) (PreH2 : (NodeFits v lo hi)) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Int) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (PeriodsOK arr)) (PreH8 : (CellsShaped cells)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((INT_MIN) <= (2 * v)) ”

noncomputable def build_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo ≠ hi)) (PreH2 : (NodeFits v lo hi)) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Int) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (PeriodsOK arr)) (PreH8 : (CellsShaped cells)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def build_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 arr (2 * v) lo (Z.quot (lo + hi) 2))) (PreH3 : (CellsAgreeOutside (2 * v) lo (Z.quot (lo + hi) 2) cells cells1)) (PreH4 : (lo ≠ hi)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (hi <= n)) (PreH7 : (n = ((@Zlength Int) (arr)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (PeriodsOK arr)) (PreH11 : (CellsShaped cells)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ (((Z.quot (lo + hi) 2) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot (lo + hi) 2) + 1)) ”
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 arr (2 * v) lo (Z.quot (lo + hi) 2))) (PreH3 : (CellsAgreeOutside (2 * v) lo (Z.quot (lo + hi) 2) cells cells1)) (PreH4 : (lo ≠ hi)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (hi <= n)) (PreH7 : (n = ((@Zlength Int) (arr)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (PeriodsOK arr)) (PreH11 : (CellsShaped cells)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ (((Z.quot (lo + hi) 2) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot (lo + hi) 2) + 1)) ”
)

noncomputable def build_safety_wit_16_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 arr (2 * v) lo (Z.quot (lo + hi) 2))) (PreH3 : (CellsAgreeOutside (2 * v) lo (Z.quot (lo + hi) 2) cells cells1)) (PreH4 : (lo ≠ hi)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (hi <= n)) (PreH7 : (n = ((@Zlength Int) (arr)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (PeriodsOK arr)) (PreH11 : (CellsShaped cells)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ (((Z.quot (lo + hi) 2) + 1) <= INT_MAX) ”

noncomputable def build_safety_wit_16_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 arr (2 * v) lo (Z.quot (lo + hi) 2))) (PreH3 : (CellsAgreeOutside (2 * v) lo (Z.quot (lo + hi) 2) cells cells1)) (PreH4 : (lo ≠ hi)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (hi <= n)) (PreH7 : (n = ((@Zlength Int) (arr)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (PeriodsOK arr)) (PreH11 : (CellsShaped cells)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ ((INT_MIN) <= ((Z.quot (lo + hi) 2) + 1)) ”

noncomputable def build_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 arr (2 * v) lo (Z.quot (lo + hi) 2))) (PreH3 : (CellsAgreeOutside (2 * v) lo (Z.quot (lo + hi) 2) cells cells1)) (PreH4 : (lo ≠ hi)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (hi <= n)) (PreH7 : (n = ((@Zlength Int) (arr)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (PeriodsOK arr)) (PreH11 : (CellsShaped cells)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ (((2 * v) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * v) + 1)) ”
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 arr (2 * v) lo (Z.quot (lo + hi) 2))) (PreH3 : (CellsAgreeOutside (2 * v) lo (Z.quot (lo + hi) 2) cells cells1)) (PreH4 : (lo ≠ hi)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (hi <= n)) (PreH7 : (n = ((@Zlength Int) (arr)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (PeriodsOK arr)) (PreH11 : (CellsShaped cells)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ (((2 * v) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * v) + 1)) ”
)

noncomputable def build_safety_wit_17_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 arr (2 * v) lo (Z.quot (lo + hi) 2))) (PreH3 : (CellsAgreeOutside (2 * v) lo (Z.quot (lo + hi) 2) cells cells1)) (PreH4 : (lo ≠ hi)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (hi <= n)) (PreH7 : (n = ((@Zlength Int) (arr)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (PeriodsOK arr)) (PreH11 : (CellsShaped cells)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ (((2 * v) + 1) <= INT_MAX) ”

noncomputable def build_safety_wit_17_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 arr (2 * v) lo (Z.quot (lo + hi) 2))) (PreH3 : (CellsAgreeOutside (2 * v) lo (Z.quot (lo + hi) 2) cells cells1)) (PreH4 : (lo ≠ hi)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (hi <= n)) (PreH7 : (n = ((@Zlength Int) (arr)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (PeriodsOK arr)) (PreH11 : (CellsShaped cells)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ ((INT_MIN) <= ((2 * v) + 1)) ”

noncomputable def build_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 arr (2 * v) lo (Z.quot (lo + hi) 2))) (PreH3 : (CellsAgreeOutside (2 * v) lo (Z.quot (lo + hi) 2) cells cells1)) (PreH4 : (lo ≠ hi)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (hi <= n)) (PreH7 : (n = ((@Zlength Int) (arr)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (PeriodsOK arr)) (PreH11 : (CellsShaped cells)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ ((2 * v) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * v)) ”
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 arr (2 * v) lo (Z.quot (lo + hi) 2))) (PreH3 : (CellsAgreeOutside (2 * v) lo (Z.quot (lo + hi) 2) cells cells1)) (PreH4 : (lo ≠ hi)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (hi <= n)) (PreH7 : (n = ((@Zlength Int) (arr)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (PeriodsOK arr)) (PreH11 : (CellsShaped cells)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ ((2 * v) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * v)) ”
)

noncomputable def build_safety_wit_18_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 arr (2 * v) lo (Z.quot (lo + hi) 2))) (PreH3 : (CellsAgreeOutside (2 * v) lo (Z.quot (lo + hi) 2) cells cells1)) (PreH4 : (lo ≠ hi)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (hi <= n)) (PreH7 : (n = ((@Zlength Int) (arr)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (PeriodsOK arr)) (PreH11 : (CellsShaped cells)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ ((2 * v) <= INT_MAX) ”

noncomputable def build_safety_wit_18_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 arr (2 * v) lo (Z.quot (lo + hi) 2))) (PreH3 : (CellsAgreeOutside (2 * v) lo (Z.quot (lo + hi) 2) cells cells1)) (PreH4 : (lo ≠ hi)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (hi <= n)) (PreH7 : (n = ((@Zlength Int) (arr)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (PeriodsOK arr)) (PreH11 : (CellsShaped cells)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ ((INT_MIN) <= (2 * v)) ”

noncomputable def build_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 arr (2 * v) lo (Z.quot (lo + hi) 2))) (PreH3 : (CellsAgreeOutside (2 * v) lo (Z.quot (lo + hi) 2) cells cells1)) (PreH4 : (lo ≠ hi)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (hi <= n)) (PreH7 : (n = ((@Zlength Int) (arr)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (PeriodsOK arr)) (PreH11 : (CellsShaped cells)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def build_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 arr (2 * v) lo (Z.quot (lo + hi) 2))) (PreH3 : (CellsAgreeOutside (2 * v) lo (Z.quot (lo + hi) 2) cells cells1)) (PreH4 : (lo ≠ hi)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (hi <= n)) (PreH7 : (n = ((@Zlength Int) (arr)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (PeriodsOK arr)) (PreH11 : (CellsShaped cells)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def build_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 arr (2 * v) lo (Z.quot (lo + hi) 2))) (PreH3 : (CellsAgreeOutside (2 * v) lo (Z.quot (lo + hi) 2) cells cells1)) (PreH4 : (lo ≠ hi)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (hi <= n)) (PreH7 : (n = ((@Zlength Int) (arr)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (PeriodsOK arr)) (PreH11 : (CellsShaped cells)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def build_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo = hi)) (PreH2 : (NodeFits v lo hi)) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Int) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (PeriodsOK arr)) (PreH8 : (CellsShaped cells)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  EX cellsr : (List (List (Option Int))),
  “ (lo = hi) ” &&
  “ (NodeFits v lo hi) ” &&
  “ (1 <= v) ” &&
  “ (v < 400020) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= n) ” &&
  “ (hi <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int)))) ” &&
  “ (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 60) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cellsr) ” &&
  “ (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) (0 : Int)) ” &&
  “ (RowsAgreeExcept v cells cellsr) ”
  &&  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr)
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo = hi)) (PreH2 : (NodeFits v lo hi)) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Int) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (PeriodsOK arr)) (PreH8 : (CellsShaped cells)) ,
  TT && emp 
|--
  “ (RowsAgreeExcept v cells cells) ” &&
  “ (RowPrefixIs cells v (NodeSlice (arr) (lo) (lo)) (0 : Int)) ” &&
  “ (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6) ” &&
  “ (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int)))) ” &&
  “ (1 <= lo) ” &&
  “ (v < 400020) ” &&
  “ (1 <= v) ”
  &&  emp
)

noncomputable def build_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo = hi)) (PreH2 : (NodeFits v lo hi)) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Int) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (PeriodsOK arr)) (PreH8 : (CellsShaped cells)) ,
  (RowsAgreeExcept v cells cells)

noncomputable def build_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo = hi)) (PreH2 : (NodeFits v lo hi)) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Int) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (PeriodsOK arr)) (PreH8 : (CellsShaped cells)) ,
  (RowPrefixIs cells v (NodeSlice (arr) (lo) (lo)) (0 : Int))

noncomputable def build_entail_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo = hi)) (PreH2 : (NodeFits v lo hi)) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Int) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (PeriodsOK arr)) (PreH8 : (CellsShaped cells)) ,
  (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)

noncomputable def build_entail_wit_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo = hi)) (PreH2 : (NodeFits v lo hi)) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Int) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (PeriodsOK arr)) (PreH8 : (CellsShaped cells)) ,
  (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))

noncomputable def build_entail_wit_1_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo = hi)) (PreH2 : (NodeFits v lo hi)) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Int) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (PeriodsOK arr)) (PreH8 : (CellsShaped cells)) ,
  (1 <= lo)

noncomputable def build_entail_wit_1_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo = hi)) (PreH2 : (NodeFits v lo hi)) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Int) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (PeriodsOK arr)) (PreH8 : (CellsShaped cells)) ,
  (v < 400020)

noncomputable def build_entail_wit_1_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo = hi)) (PreH2 : (NodeFits v lo hi)) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Int) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (PeriodsOK arr)) (PreH8 : (CellsShaped cells)) ,
  (1 <= v)

noncomputable def build_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : ((Z.rem r (Znth (lo - 1) arr (0 : Int))) = (0 : Int))) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= n)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH14 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r <= 60)) (PreH17 : (PeriodsOK arr)) (PreH18 : (CellsShaped cellsr)) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  (intArray2.mixed_full ( &( "seg" ) ) 400020 60 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (2))) ((Znth v cellsr __default)))) (cellsr)))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
|--
  EX cellsr_2 : (List (List (Option Int))),
  “ (lo = hi) ” &&
  “ (NodeFits v lo hi) ” &&
  “ (1 <= v) ” &&
  “ (v < 400020) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= n) ” &&
  “ (hi <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int)))) ” &&
  “ (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6) ” &&
  “ ((0 : Int) <= (r + 1)) ” &&
  “ ((r + 1) <= 60) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cellsr_2) ” &&
  “ (RowPrefixIs cellsr_2 v (NodeSlice (arr) (lo) (hi)) (r + 1)) ” &&
  “ (RowsAgreeExcept v cells cellsr_2) ”
  &&  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr_2)
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : ((Z.rem r (Znth (lo - 1) arr (0 : Int))) = (0 : Int))) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= n)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH14 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r <= 60)) (PreH17 : (PeriodsOK arr)) (PreH18 : (CellsShaped cellsr)) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  TT && emp 
|--
  “ (RowsAgreeExcept v cells ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (2))) ((Znth v cellsr __default)))) (cellsr))) ” &&
  “ (RowPrefixIs ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (2))) ((Znth v cellsr __default)))) (cellsr)) v (NodeSlice (arr) (lo) (lo)) (r + 1)) ” &&
  “ (CellsShaped ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (2))) ((Znth v cellsr __default)))) (cellsr))) ”
  &&  emp
)

noncomputable def build_entail_wit_2_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : ((Z.rem r (Znth (lo - 1) arr (0 : Int))) = (0 : Int))) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= n)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH14 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r <= 60)) (PreH17 : (PeriodsOK arr)) (PreH18 : (CellsShaped cellsr)) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  (RowsAgreeExcept v cells ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (2))) ((Znth v cellsr __default)))) (cellsr)))

noncomputable def build_entail_wit_2_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : ((Z.rem r (Znth (lo - 1) arr (0 : Int))) = (0 : Int))) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= n)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH14 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r <= 60)) (PreH17 : (PeriodsOK arr)) (PreH18 : (CellsShaped cellsr)) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  (RowPrefixIs ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (2))) ((Znth v cellsr __default)))) (cellsr)) v (NodeSlice (arr) (lo) (lo)) (r + 1))

noncomputable def build_entail_wit_2_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : ((Z.rem r (Znth (lo - 1) arr (0 : Int))) = (0 : Int))) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= n)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH14 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r <= 60)) (PreH17 : (PeriodsOK arr)) (PreH18 : (CellsShaped cellsr)) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  (CellsShaped ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (2))) ((Znth v cellsr __default)))) (cellsr)))

noncomputable def build_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : ((Z.rem r (Znth (lo - 1) arr (0 : Int))) ≠ (0 : Int))) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= n)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH14 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r <= 60)) (PreH17 : (PeriodsOK arr)) (PreH18 : (CellsShaped cellsr)) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  (intArray2.mixed_full ( &( "seg" ) ) 400020 60 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (1))) ((Znth v cellsr __default)))) (cellsr)))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
|--
  EX cellsr_2 : (List (List (Option Int))),
  “ (lo = hi) ” &&
  “ (NodeFits v lo hi) ” &&
  “ (1 <= v) ” &&
  “ (v < 400020) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= n) ” &&
  “ (hi <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int)))) ” &&
  “ (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6) ” &&
  “ ((0 : Int) <= (r + 1)) ” &&
  “ ((r + 1) <= 60) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cellsr_2) ” &&
  “ (RowPrefixIs cellsr_2 v (NodeSlice (arr) (lo) (hi)) (r + 1)) ” &&
  “ (RowsAgreeExcept v cells cellsr_2) ”
  &&  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr_2)
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : ((Z.rem r (Znth (lo - 1) arr (0 : Int))) ≠ (0 : Int))) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= n)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH14 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r <= 60)) (PreH17 : (PeriodsOK arr)) (PreH18 : (CellsShaped cellsr)) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  TT && emp 
|--
  “ (RowsAgreeExcept v cells ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (1))) ((Znth v cellsr __default)))) (cellsr))) ” &&
  “ (RowPrefixIs ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (1))) ((Znth v cellsr __default)))) (cellsr)) v (NodeSlice (arr) (lo) (lo)) (r + 1)) ” &&
  “ (CellsShaped ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (1))) ((Znth v cellsr __default)))) (cellsr))) ”
  &&  emp
)

noncomputable def build_entail_wit_2_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : ((Z.rem r (Znth (lo - 1) arr (0 : Int))) ≠ (0 : Int))) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= n)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH14 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r <= 60)) (PreH17 : (PeriodsOK arr)) (PreH18 : (CellsShaped cellsr)) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  (RowsAgreeExcept v cells ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (1))) ((Znth v cellsr __default)))) (cellsr)))

noncomputable def build_entail_wit_2_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : ((Z.rem r (Znth (lo - 1) arr (0 : Int))) ≠ (0 : Int))) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= n)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH14 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r <= 60)) (PreH17 : (PeriodsOK arr)) (PreH18 : (CellsShaped cellsr)) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  (RowPrefixIs ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (1))) ((Znth v cellsr __default)))) (cellsr)) v (NodeSlice (arr) (lo) (lo)) (r + 1))

noncomputable def build_entail_wit_2_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : ((Z.rem r (Znth (lo - 1) arr (0 : Int))) ≠ (0 : Int))) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= n)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH14 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r <= 60)) (PreH17 : (PeriodsOK arr)) (PreH18 : (CellsShaped cellsr)) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  (CellsShaped ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (1))) ((Znth v cellsr __default)))) (cellsr)))

noncomputable def build_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cells1 : (List (List (Option Int)))) (cells1_2 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1_2)) (PreH2 : (TreeOK cells1_2 arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi)) (PreH3 : (CellsAgreeOutside ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi cells1 cells1_2)) (PreH4 : (CellsShaped cells1)) (PreH5 : (TreeOK cells1 arr (2 * v) lo (Z.quot (lo + hi) 2))) (PreH6 : (CellsAgreeOutside (2 * v) lo (Z.quot (lo + hi) 2) cells cells1)) (PreH7 : (lo ≠ hi)) (PreH8 : (NodeFits v lo hi)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (PeriodsOK arr)) (PreH14 : (CellsShaped cells)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1_2)
|--
  EX cells2 : (List (List (Option Int))),
  “ (NodeFits v lo hi) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= (Z.quot (lo + hi) 2)) ” &&
  “ ((Z.quot (lo + hi) 2) < hi) ” &&
  “ (hi <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((Z.quot (lo + hi) 2) = (Z.quot (lo + hi) 2)) ” &&
  “ (((2 * v) + 1) < 400020) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cells2) ” &&
  “ (TreeOK cells2 arr (2 * v) lo (Z.quot (lo + hi) 2)) ” &&
  “ (TreeOK cells2 arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ” &&
  “ (CellsAgreeOutside v lo hi cells cells2) ”
  &&  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells2)
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cells1 : (List (List (Option Int)))) (cells1_2 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1_2)) (PreH2 : (TreeOK cells1_2 arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi)) (PreH3 : (CellsAgreeOutside ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi cells1 cells1_2)) (PreH4 : (CellsShaped cells1)) (PreH5 : (TreeOK cells1 arr (2 * v) lo (Z.quot (lo + hi) 2))) (PreH6 : (CellsAgreeOutside (2 * v) lo (Z.quot (lo + hi) 2) cells cells1)) (PreH7 : (lo ≠ hi)) (PreH8 : (NodeFits v lo hi)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (PeriodsOK arr)) (PreH14 : (CellsShaped cells)) ,
  TT && emp 
|--
  “ (CellsAgreeOutside v lo hi cells cells1_2) ” &&
  “ (TreeOK cells1_2 arr (2 * v) lo (Z.quot (lo + hi) 2)) ” &&
  “ (((2 * v) + 1) < 400020) ” &&
  “ ((Z.quot (lo + hi) 2) < hi) ” &&
  “ (lo <= (Z.quot (lo + hi) 2)) ” &&
  “ (1 <= lo) ”
  &&  emp
)

noncomputable def build_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cells1 : (List (List (Option Int)))) (cells1_2 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1_2)) (PreH2 : (TreeOK cells1_2 arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi)) (PreH3 : (CellsAgreeOutside ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi cells1 cells1_2)) (PreH4 : (CellsShaped cells1)) (PreH5 : (TreeOK cells1 arr (2 * v) lo (Z.quot (lo + hi) 2))) (PreH6 : (CellsAgreeOutside (2 * v) lo (Z.quot (lo + hi) 2) cells cells1)) (PreH7 : (lo ≠ hi)) (PreH8 : (NodeFits v lo hi)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (PeriodsOK arr)) (PreH14 : (CellsShaped cells)) ,
  (CellsAgreeOutside v lo hi cells cells1_2)

noncomputable def build_entail_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cells1 : (List (List (Option Int)))) (cells1_2 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1_2)) (PreH2 : (TreeOK cells1_2 arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi)) (PreH3 : (CellsAgreeOutside ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi cells1 cells1_2)) (PreH4 : (CellsShaped cells1)) (PreH5 : (TreeOK cells1 arr (2 * v) lo (Z.quot (lo + hi) 2))) (PreH6 : (CellsAgreeOutside (2 * v) lo (Z.quot (lo + hi) 2) cells cells1)) (PreH7 : (lo ≠ hi)) (PreH8 : (NodeFits v lo hi)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (PeriodsOK arr)) (PreH14 : (CellsShaped cells)) ,
  (TreeOK cells1_2 arr (2 * v) lo (Z.quot (lo + hi) 2))

noncomputable def build_entail_wit_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cells1 : (List (List (Option Int)))) (cells1_2 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1_2)) (PreH2 : (TreeOK cells1_2 arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi)) (PreH3 : (CellsAgreeOutside ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi cells1 cells1_2)) (PreH4 : (CellsShaped cells1)) (PreH5 : (TreeOK cells1 arr (2 * v) lo (Z.quot (lo + hi) 2))) (PreH6 : (CellsAgreeOutside (2 * v) lo (Z.quot (lo + hi) 2) cells cells1)) (PreH7 : (lo ≠ hi)) (PreH8 : (NodeFits v lo hi)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (PeriodsOK arr)) (PreH14 : (CellsShaped cells)) ,
  (((2 * v) + 1) < 400020)

noncomputable def build_entail_wit_3_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cells1 : (List (List (Option Int)))) (cells1_2 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1_2)) (PreH2 : (TreeOK cells1_2 arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi)) (PreH3 : (CellsAgreeOutside ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi cells1 cells1_2)) (PreH4 : (CellsShaped cells1)) (PreH5 : (TreeOK cells1 arr (2 * v) lo (Z.quot (lo + hi) 2))) (PreH6 : (CellsAgreeOutside (2 * v) lo (Z.quot (lo + hi) 2) cells cells1)) (PreH7 : (lo ≠ hi)) (PreH8 : (NodeFits v lo hi)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (PeriodsOK arr)) (PreH14 : (CellsShaped cells)) ,
  ((Z.quot (lo + hi) 2) < hi)

noncomputable def build_entail_wit_3_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cells1 : (List (List (Option Int)))) (cells1_2 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1_2)) (PreH2 : (TreeOK cells1_2 arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi)) (PreH3 : (CellsAgreeOutside ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi cells1 cells1_2)) (PreH4 : (CellsShaped cells1)) (PreH5 : (TreeOK cells1 arr (2 * v) lo (Z.quot (lo + hi) 2))) (PreH6 : (CellsAgreeOutside (2 * v) lo (Z.quot (lo + hi) 2) cells cells1)) (PreH7 : (lo ≠ hi)) (PreH8 : (NodeFits v lo hi)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (PeriodsOK arr)) (PreH14 : (CellsShaped cells)) ,
  (lo <= (Z.quot (lo + hi) 2))

noncomputable def build_entail_wit_3_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cells1 : (List (List (Option Int)))) (cells1_2 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1_2)) (PreH2 : (TreeOK cells1_2 arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi)) (PreH3 : (CellsAgreeOutside ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi cells1 cells1_2)) (PreH4 : (CellsShaped cells1)) (PreH5 : (TreeOK cells1 arr (2 * v) lo (Z.quot (lo + hi) 2))) (PreH6 : (CellsAgreeOutside (2 * v) lo (Z.quot (lo + hi) 2) cells cells1)) (PreH7 : (lo ≠ hi)) (PreH8 : (NodeFits v lo hi)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (PeriodsOK arr)) (PreH14 : (CellsShaped cells)) ,
  (1 <= lo)

noncomputable def build_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (PreH1 : (r >= 60)) (PreH2 : (lo = hi)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= n)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Int) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH13 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH14 : ((0 : Int) <= r)) (PreH15 : (r <= 60)) (PreH16 : (PeriodsOK arr)) (PreH17 : (CellsShaped cellsr)) (PreH18 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH19 : (RowsAgreeExcept v cells cellsr)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr)
|--
  EX cells1 : (List (List (Option Int))),
  “ (CellsShaped cells1) ” &&
  “ (TreeOK cells1 arr v lo hi) ” &&
  “ (CellsAgreeOutside v lo hi cells cells1) ”
  &&  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (PreH1 : (r >= 60)) (PreH2 : (lo = hi)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= n)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Int) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH13 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH14 : ((0 : Int) <= r)) (PreH15 : (r <= 60)) (PreH16 : (PeriodsOK arr)) (PreH17 : (CellsShaped cellsr)) (PreH18 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH19 : (RowsAgreeExcept v cells cellsr)) ,
  TT && emp 
|--
  “ (CellsAgreeOutside v lo lo cells cellsr) ” &&
  “ (TreeOK cellsr arr v lo lo) ”
  &&  emp
)

noncomputable def build_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (PreH1 : (r >= 60)) (PreH2 : (lo = hi)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= n)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Int) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH13 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH14 : ((0 : Int) <= r)) (PreH15 : (r <= 60)) (PreH16 : (PeriodsOK arr)) (PreH17 : (CellsShaped cellsr)) (PreH18 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH19 : (RowsAgreeExcept v cells cellsr)) ,
  (CellsAgreeOutside v lo lo cells cellsr)

noncomputable def build_return_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (PreH1 : (r >= 60)) (PreH2 : (lo = hi)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= n)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Int) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH13 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH14 : ((0 : Int) <= r)) (PreH15 : (r <= 60)) (PreH16 : (PeriodsOK arr)) (PreH17 : (CellsShaped cellsr)) (PreH18 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH19 : (RowsAgreeExcept v cells cellsr)) ,
  (TreeOK cellsr arr v lo lo)

noncomputable def build_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cells2 : (List (List (Option Int)))) (mid : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (RowIs cells1 v (NodeSlice (arr) (lo) (hi)))) (PreH3 : (RowsAgreeExcept v cells2 cells1)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= lo)) (PreH6 : (lo <= mid)) (PreH7 : (mid < hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Int) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (mid = (Z.quot (lo + hi) 2))) (PreH13 : (((2 * v) + 1) < 400020)) (PreH14 : (PeriodsOK arr)) (PreH15 : (CellsShaped cells2)) (PreH16 : (TreeOK cells2 arr (2 * v) lo mid)) (PreH17 : (TreeOK cells2 arr ((2 * v) + 1) (mid + 1) hi)) (PreH18 : (CellsAgreeOutside v lo hi cells cells2)) ,
  (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
|--
  EX cells1_2 : (List (List (Option Int))),
  “ (CellsShaped cells1_2) ” &&
  “ (TreeOK cells1_2 arr v lo hi) ” &&
  “ (CellsAgreeOutside v lo hi cells cells1_2) ”
  &&  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1_2)
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cells2 : (List (List (Option Int)))) (mid : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (RowIs cells1 v (NodeSlice (arr) (lo) (hi)))) (PreH3 : (RowsAgreeExcept v cells2 cells1)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= lo)) (PreH6 : (lo <= mid)) (PreH7 : (mid < hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Int) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (mid = (Z.quot (lo + hi) 2))) (PreH13 : (((2 * v) + 1) < 400020)) (PreH14 : (PeriodsOK arr)) (PreH15 : (CellsShaped cells2)) (PreH16 : (TreeOK cells2 arr (2 * v) lo mid)) (PreH17 : (TreeOK cells2 arr ((2 * v) + 1) (mid + 1) hi)) (PreH18 : (CellsAgreeOutside v lo hi cells cells2)) ,
  TT && emp 
|--
  “ (CellsAgreeOutside v lo hi cells cells1) ” &&
  “ (TreeOK cells1 arr v lo hi) ”
  &&  emp
)

noncomputable def build_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cells2 : (List (List (Option Int)))) (mid : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (RowIs cells1 v (NodeSlice (arr) (lo) (hi)))) (PreH3 : (RowsAgreeExcept v cells2 cells1)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= lo)) (PreH6 : (lo <= mid)) (PreH7 : (mid < hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Int) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (mid = (Z.quot (lo + hi) 2))) (PreH13 : (((2 * v) + 1) < 400020)) (PreH14 : (PeriodsOK arr)) (PreH15 : (CellsShaped cells2)) (PreH16 : (TreeOK cells2 arr (2 * v) lo mid)) (PreH17 : (TreeOK cells2 arr ((2 * v) + 1) (mid + 1) hi)) (PreH18 : (CellsAgreeOutside v lo hi cells cells2)) ,
  (CellsAgreeOutside v lo hi cells cells1)

noncomputable def build_return_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cells2 : (List (List (Option Int)))) (mid : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (RowIs cells1 v (NodeSlice (arr) (lo) (hi)))) (PreH3 : (RowsAgreeExcept v cells2 cells1)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= lo)) (PreH6 : (lo <= mid)) (PreH7 : (mid < hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Int) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (mid = (Z.quot (lo + hi) 2))) (PreH13 : (((2 * v) + 1) < 400020)) (PreH14 : (PeriodsOK arr)) (PreH15 : (CellsShaped cells2)) (PreH16 : (TreeOK cells2 arr (2 * v) lo mid)) (PreH17 : (TreeOK cells2 arr ((2 * v) + 1) (mid + 1) hi)) (PreH18 : (CellsAgreeOutside v lo hi cells cells2)) ,
  (TreeOK cells1 arr v lo hi)

noncomputable def build_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (PreH1 : (r < 60)) (PreH2 : (lo = hi)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= n)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Int) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH13 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH14 : ((0 : Int) <= r)) (PreH15 : (r <= 60)) (PreH16 : (PeriodsOK arr)) (PreH17 : (CellsShaped cellsr)) (PreH18 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH19 : (RowsAgreeExcept v cells cellsr)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr)
|--
  “ (r < 60) ” &&
  “ (lo = hi) ” &&
  “ (NodeFits v lo hi) ” &&
  “ (1 <= v) ” &&
  “ (v < 400020) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= n) ” &&
  “ (hi <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int)))) ” &&
  “ (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r <= 60) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cellsr) ” &&
  “ (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r) ” &&
  “ (RowsAgreeExcept v cells cellsr) ”
  &&  (((( &( "a_" ) ) + (lo * sizeof(INT)))) # Int |-> ((Znth (lo - 1) arr (0 : Int))))
  ** (intArray.missing_i ( &( "a_" ) ) lo 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr)

noncomputable def build_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : ((Z.rem r (Znth (lo - 1) arr (0 : Int))) = (0 : Int))) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= n)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH14 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r <= 60)) (PreH17 : (PeriodsOK arr)) (PreH18 : (CellsShaped cellsr)) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr)
|--
  “ ((Z.rem r (Znth (lo - 1) arr (0 : Int))) = (0 : Int)) ” &&
  “ (r < 60) ” &&
  “ (lo = hi) ” &&
  “ (NodeFits v lo hi) ” &&
  “ (1 <= v) ” &&
  “ (v < 400020) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= n) ” &&
  “ (hi <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int)))) ” &&
  “ (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r <= 60) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cellsr) ” &&
  “ (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r) ” &&
  “ (RowsAgreeExcept v cells cellsr) ”
  &&  ((((( &( "seg" ) ) + (v * (sizeof(INT) * 60))) + (r * sizeof(INT)))) # Int |->_)
  ** (intArray.mixed_missing_i (( &( "seg" ) ) + (v * (sizeof(INT) * 60))) r (0 : Int) 60 (Znth v cellsr __default))
  ** (intArray2.mixed_missing_i ( &( "seg" ) ) v (0 : Int) 400020 60 cellsr)
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)

noncomputable def build_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : ((Z.rem r (Znth (lo - 1) arr (0 : Int))) ≠ (0 : Int))) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= n)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH14 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r <= 60)) (PreH17 : (PeriodsOK arr)) (PreH18 : (CellsShaped cellsr)) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr)
|--
  “ ((Z.rem r (Znth (lo - 1) arr (0 : Int))) ≠ (0 : Int)) ” &&
  “ (r < 60) ” &&
  “ (lo = hi) ” &&
  “ (NodeFits v lo hi) ” &&
  “ (1 <= v) ” &&
  “ (v < 400020) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= n) ” &&
  “ (hi <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int)))) ” &&
  “ (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r <= 60) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cellsr) ” &&
  “ (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r) ” &&
  “ (RowsAgreeExcept v cells cellsr) ”
  &&  ((((( &( "seg" ) ) + (v * (sizeof(INT) * 60))) + (r * sizeof(INT)))) # Int |->_)
  ** (intArray.mixed_missing_i (( &( "seg" ) ) + (v * (sizeof(INT) * 60))) r (0 : Int) 60 (Znth v cellsr __default))
  ** (intArray2.mixed_missing_i ( &( "seg" ) ) v (0 : Int) 400020 60 cellsr)
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)

noncomputable def build_partial_solve_wit_4_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo ≠ hi)) (PreH2 : (NodeFits v lo hi)) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Int) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (PeriodsOK arr)) (PreH8 : (CellsShaped cells)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((Z.quot (lo + hi) 2) <= n) ” &&
  “ (NodeFits (2 * v) lo (Z.quot (lo + hi) 2)) ”
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (hi <= INT_MAX)) (PreH2 : (lo <= INT_MAX)) (PreH3 : (v <= INT_MAX)) (PreH4 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH5 : (hi >= INT_MIN)) (PreH6 : (lo >= INT_MIN)) (PreH7 : (v >= INT_MIN)) (PreH8 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH9 : (lo ≠ hi)) (PreH10 : (NodeFits v lo hi)) (PreH11 : (hi <= n)) (PreH12 : (n = ((@Zlength Int) (arr)))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100000)) (PreH15 : (PeriodsOK arr)) (PreH16 : (CellsShaped cells)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (NodeFits (2 * v) lo (Z.quot (lo + hi) 2)) ” &&
  “ ((Z.quot (lo + hi) 2) <= n) ”
)

noncomputable def build_partial_solve_wit_4_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (hi <= INT_MAX)) (PreH2 : (lo <= INT_MAX)) (PreH3 : (v <= INT_MAX)) (PreH4 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH5 : (hi >= INT_MIN)) (PreH6 : (lo >= INT_MIN)) (PreH7 : (v >= INT_MIN)) (PreH8 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH9 : (lo ≠ hi)) (PreH10 : (NodeFits v lo hi)) (PreH11 : (hi <= n)) (PreH12 : (n = ((@Zlength Int) (arr)))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100000)) (PreH15 : (PeriodsOK arr)) (PreH16 : (CellsShaped cells)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (NodeFits (2 * v) lo (Z.quot (lo + hi) 2)) ”

noncomputable def build_partial_solve_wit_4_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (hi <= INT_MAX)) (PreH2 : (lo <= INT_MAX)) (PreH3 : (v <= INT_MAX)) (PreH4 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH5 : (hi >= INT_MIN)) (PreH6 : (lo >= INT_MIN)) (PreH7 : (v >= INT_MIN)) (PreH8 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH9 : (lo ≠ hi)) (PreH10 : (NodeFits v lo hi)) (PreH11 : (hi <= n)) (PreH12 : (n = ((@Zlength Int) (arr)))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100000)) (PreH15 : (PeriodsOK arr)) (PreH16 : (CellsShaped cells)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((Z.quot (lo + hi) 2) <= n) ”

noncomputable def build_partial_solve_wit_4_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo ≠ hi)) (PreH2 : (NodeFits v lo hi)) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Int) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (PeriodsOK arr)) (PreH8 : (CellsShaped cells)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (NodeFits (2 * v) lo (Z.quot (lo + hi) 2)) ” &&
  “ ((Z.quot (lo + hi) 2) <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cells) ” &&
  “ (lo ≠ hi) ” &&
  “ (NodeFits v lo hi) ” &&
  “ (hi <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cells) ”
  &&  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)

noncomputable def build_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  build_partial_solve_wit_4_pure (programVariables := programVariables) -> build_partial_solve_wit_4_aux (programVariables := programVariables)

noncomputable def build_partial_solve_wit_5_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 arr (2 * v) lo (Z.quot (lo + hi) 2))) (PreH3 : (CellsAgreeOutside (2 * v) lo (Z.quot (lo + hi) 2) cells cells1)) (PreH4 : (lo ≠ hi)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (hi <= n)) (PreH7 : (n = ((@Zlength Int) (arr)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (PeriodsOK arr)) (PreH11 : (CellsShaped cells)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ (NodeFits ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ”
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (hi <= INT_MAX)) (PreH2 : (lo <= INT_MAX)) (PreH3 : (v <= INT_MAX)) (PreH4 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH5 : (hi >= INT_MIN)) (PreH6 : (lo >= INT_MIN)) (PreH7 : (v >= INT_MIN)) (PreH8 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH9 : (CellsShaped cells1)) (PreH10 : (TreeOK cells1 arr (2 * v) lo (Z.quot (lo + hi) 2))) (PreH11 : (CellsAgreeOutside (2 * v) lo (Z.quot (lo + hi) 2) cells cells1)) (PreH12 : (lo ≠ hi)) (PreH13 : (NodeFits v lo hi)) (PreH14 : (hi <= n)) (PreH15 : (n = ((@Zlength Int) (arr)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (PeriodsOK arr)) (PreH19 : (CellsShaped cells)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ (NodeFits ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ”
)

noncomputable def build_partial_solve_wit_5_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (hi <= INT_MAX)) (PreH2 : (lo <= INT_MAX)) (PreH3 : (v <= INT_MAX)) (PreH4 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH5 : (hi >= INT_MIN)) (PreH6 : (lo >= INT_MIN)) (PreH7 : (v >= INT_MIN)) (PreH8 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH9 : (CellsShaped cells1)) (PreH10 : (TreeOK cells1 arr (2 * v) lo (Z.quot (lo + hi) 2))) (PreH11 : (CellsAgreeOutside (2 * v) lo (Z.quot (lo + hi) 2) cells cells1)) (PreH12 : (lo ≠ hi)) (PreH13 : (NodeFits v lo hi)) (PreH14 : (hi <= n)) (PreH15 : (n = ((@Zlength Int) (arr)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (PeriodsOK arr)) (PreH19 : (CellsShaped cells)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ (NodeFits ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ”

noncomputable def build_partial_solve_wit_5_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 arr (2 * v) lo (Z.quot (lo + hi) 2))) (PreH3 : (CellsAgreeOutside (2 * v) lo (Z.quot (lo + hi) 2) cells cells1)) (PreH4 : (lo ≠ hi)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (hi <= n)) (PreH7 : (n = ((@Zlength Int) (arr)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (PeriodsOK arr)) (PreH11 : (CellsShaped cells)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)
|--
  “ (NodeFits ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ” &&
  “ (hi <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cells1) ” &&
  “ (CellsShaped cells1) ” &&
  “ (TreeOK cells1 arr (2 * v) lo (Z.quot (lo + hi) 2)) ” &&
  “ (CellsAgreeOutside (2 * v) lo (Z.quot (lo + hi) 2) cells cells1) ” &&
  “ (lo ≠ hi) ” &&
  “ (NodeFits v lo hi) ” &&
  “ (hi <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cells) ”
  &&  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)

noncomputable def build_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  build_partial_solve_wit_5_pure (programVariables := programVariables) -> build_partial_solve_wit_5_aux (programVariables := programVariables)

noncomputable def build_partial_solve_wit_6_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cells2 : (List (List (Option Int)))) (mid : Int) ,
forall (PreH1 : (NodeFits v lo hi)) (PreH2 : (1 <= lo)) (PreH3 : (lo <= mid)) (PreH4 : (mid < hi)) (PreH5 : (hi <= n)) (PreH6 : (n = ((@Zlength Int) (arr)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (mid = (Z.quot (lo + hi) 2))) (PreH10 : (((2 * v) + 1) < 400020)) (PreH11 : (PeriodsOK arr)) (PreH12 : (CellsShaped cells2)) (PreH13 : (TreeOK cells2 arr (2 * v) lo mid)) (PreH14 : (TreeOK cells2 arr ((2 * v) + 1) (mid + 1) hi)) (PreH15 : (CellsAgreeOutside v lo hi cells cells2)) ,
  ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells2)
|--
  “ (RowIs cells2 ((2 * v) + 1) (NodeSlice (arr) (((Z.quot (lo + hi) 2) + 1)) (hi))) ” &&
  “ (RowIs cells2 (2 * v) (NodeSlice (arr) (lo) ((Z.quot (lo + hi) 2)))) ” &&
  “ (1 <= v) ”
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cells2 : (List (List (Option Int)))) (mid : Int) ,
forall (PreH1 : (mid <= INT_MAX)) (PreH2 : (hi <= INT_MAX)) (PreH3 : (lo <= INT_MAX)) (PreH4 : (v <= INT_MAX)) (PreH5 : (mid >= INT_MIN)) (PreH6 : (hi >= INT_MIN)) (PreH7 : (lo >= INT_MIN)) (PreH8 : (v >= INT_MIN)) (PreH9 : (NodeFits v lo hi)) (PreH10 : (1 <= lo)) (PreH11 : (lo <= mid)) (PreH12 : (mid < hi)) (PreH13 : (hi <= n)) (PreH14 : (n = ((@Zlength Int) (arr)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (mid = (Z.quot (lo + hi) 2))) (PreH18 : (((2 * v) + 1) < 400020)) (PreH19 : (PeriodsOK arr)) (PreH20 : (CellsShaped cells2)) (PreH21 : (TreeOK cells2 arr (2 * v) lo mid)) (PreH22 : (TreeOK cells2 arr ((2 * v) + 1) (mid + 1) hi)) (PreH23 : (CellsAgreeOutside v lo hi cells cells2)) ,
  ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells2)
|--
  “ (1 <= v) ” &&
  “ (RowIs cells2 (2 * v) (NodeSlice (arr) (lo) ((Z.quot (lo + hi) 2)))) ” &&
  “ (RowIs cells2 ((2 * v) + 1) (NodeSlice (arr) (((Z.quot (lo + hi) 2) + 1)) (hi))) ”
)

noncomputable def build_partial_solve_wit_6_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cells2 : (List (List (Option Int)))) (mid : Int) ,
forall (PreH1 : (mid <= INT_MAX)) (PreH2 : (hi <= INT_MAX)) (PreH3 : (lo <= INT_MAX)) (PreH4 : (v <= INT_MAX)) (PreH5 : (mid >= INT_MIN)) (PreH6 : (hi >= INT_MIN)) (PreH7 : (lo >= INT_MIN)) (PreH8 : (v >= INT_MIN)) (PreH9 : (NodeFits v lo hi)) (PreH10 : (1 <= lo)) (PreH11 : (lo <= mid)) (PreH12 : (mid < hi)) (PreH13 : (hi <= n)) (PreH14 : (n = ((@Zlength Int) (arr)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (mid = (Z.quot (lo + hi) 2))) (PreH18 : (((2 * v) + 1) < 400020)) (PreH19 : (PeriodsOK arr)) (PreH20 : (CellsShaped cells2)) (PreH21 : (TreeOK cells2 arr (2 * v) lo mid)) (PreH22 : (TreeOK cells2 arr ((2 * v) + 1) (mid + 1) hi)) (PreH23 : (CellsAgreeOutside v lo hi cells cells2)) ,
  ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells2)
|--
  “ (1 <= v) ”

noncomputable def build_partial_solve_wit_6_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cells2 : (List (List (Option Int)))) (mid : Int) ,
forall (PreH1 : (mid <= INT_MAX)) (PreH2 : (hi <= INT_MAX)) (PreH3 : (lo <= INT_MAX)) (PreH4 : (v <= INT_MAX)) (PreH5 : (mid >= INT_MIN)) (PreH6 : (hi >= INT_MIN)) (PreH7 : (lo >= INT_MIN)) (PreH8 : (v >= INT_MIN)) (PreH9 : (NodeFits v lo hi)) (PreH10 : (1 <= lo)) (PreH11 : (lo <= mid)) (PreH12 : (mid < hi)) (PreH13 : (hi <= n)) (PreH14 : (n = ((@Zlength Int) (arr)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (mid = (Z.quot (lo + hi) 2))) (PreH18 : (((2 * v) + 1) < 400020)) (PreH19 : (PeriodsOK arr)) (PreH20 : (CellsShaped cells2)) (PreH21 : (TreeOK cells2 arr (2 * v) lo mid)) (PreH22 : (TreeOK cells2 arr ((2 * v) + 1) (mid + 1) hi)) (PreH23 : (CellsAgreeOutside v lo hi cells cells2)) ,
  ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells2)
|--
  “ (RowIs cells2 (2 * v) (NodeSlice (arr) (lo) ((Z.quot (lo + hi) 2)))) ”

noncomputable def build_partial_solve_wit_6_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cells2 : (List (List (Option Int)))) (mid : Int) ,
forall (PreH1 : (mid <= INT_MAX)) (PreH2 : (hi <= INT_MAX)) (PreH3 : (lo <= INT_MAX)) (PreH4 : (v <= INT_MAX)) (PreH5 : (mid >= INT_MIN)) (PreH6 : (hi >= INT_MIN)) (PreH7 : (lo >= INT_MIN)) (PreH8 : (v >= INT_MIN)) (PreH9 : (NodeFits v lo hi)) (PreH10 : (1 <= lo)) (PreH11 : (lo <= mid)) (PreH12 : (mid < hi)) (PreH13 : (hi <= n)) (PreH14 : (n = ((@Zlength Int) (arr)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (mid = (Z.quot (lo + hi) 2))) (PreH18 : (((2 * v) + 1) < 400020)) (PreH19 : (PeriodsOK arr)) (PreH20 : (CellsShaped cells2)) (PreH21 : (TreeOK cells2 arr (2 * v) lo mid)) (PreH22 : (TreeOK cells2 arr ((2 * v) + 1) (mid + 1) hi)) (PreH23 : (CellsAgreeOutside v lo hi cells cells2)) ,
  ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells2)
|--
  “ (RowIs cells2 ((2 * v) + 1) (NodeSlice (arr) (((Z.quot (lo + hi) 2) + 1)) (hi))) ”

noncomputable def build_partial_solve_wit_6_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cells2 : (List (List (Option Int)))) (mid : Int) ,
forall (PreH1 : (NodeFits v lo hi)) (PreH2 : (1 <= lo)) (PreH3 : (lo <= mid)) (PreH4 : (mid < hi)) (PreH5 : (hi <= n)) (PreH6 : (n = ((@Zlength Int) (arr)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (mid = (Z.quot (lo + hi) 2))) (PreH10 : (((2 * v) + 1) < 400020)) (PreH11 : (PeriodsOK arr)) (PreH12 : (CellsShaped cells2)) (PreH13 : (TreeOK cells2 arr (2 * v) lo mid)) (PreH14 : (TreeOK cells2 arr ((2 * v) + 1) (mid + 1) hi)) (PreH15 : (CellsAgreeOutside v lo hi cells cells2)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells2)
|--
  “ (1 <= v) ” &&
  “ (((2 * v) + 1) < 400020) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= mid) ” &&
  “ (mid < hi) ” &&
  “ (hi <= ((@Zlength Int) (arr))) ” &&
  “ (((@Zlength Int) (arr)) <= 100000) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cells2) ” &&
  “ (RowIs cells2 (2 * v) (NodeSlice (arr) (lo) (mid))) ” &&
  “ (RowIs cells2 ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi))) ” &&
  “ (NodeFits v lo hi) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= mid) ” &&
  “ (mid < hi) ” &&
  “ (hi <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (mid = (Z.quot (lo + hi) 2)) ” &&
  “ (((2 * v) + 1) < 400020) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cells2) ” &&
  “ (TreeOK cells2 arr (2 * v) lo mid) ” &&
  “ (TreeOK cells2 arr ((2 * v) + 1) (mid + 1) hi) ” &&
  “ (CellsAgreeOutside v lo hi cells cells2) ”
  &&  (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells2)
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)

noncomputable def build_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  build_partial_solve_wit_6_pure (programVariables := programVariables) -> build_partial_solve_wit_6_aux (programVariables := programVariables)

noncomputable def update_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (lo = hi)) (PreH2 : (NodeFits v lo hi)) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Int) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (lo <= pos)) (PreH8 : (pos <= hi)) (PreH9 : (PeriodsOK arr)) (PreH10 : (CellsShaped cells)) (PreH11 : (TreeStaleAt cells arr v lo hi pos)) ,
  ((( &( "r" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def update_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (PreH1 : (lo = hi)) (PreH2 : (lo = pos)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= n)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Int) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH13 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH14 : ((0 : Int) <= r)) (PreH15 : (r <= 60)) (PreH16 : (PeriodsOK arr)) (PreH17 : (CellsShaped cellsr)) (PreH18 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH19 : (RowsAgreeExcept v cells cellsr)) ,
  ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr)
|--
  “ (60 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 60) ”

noncomputable def update_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : ((Z.rem r (Znth (lo - 1) arr (0 : Int))) = (0 : Int))) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (lo = pos)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= n)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Int) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH15 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r <= 60)) (PreH18 : (PeriodsOK arr)) (PreH19 : (CellsShaped cellsr)) (PreH20 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH21 : (RowsAgreeExcept v cells cellsr)) ,
  (intArray2.mixed_full ( &( "seg" ) ) 400020 60 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (2))) ((Znth v cellsr __default)))) (cellsr)))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "r" ) )) # Int |-> (r))
|--
  “ ((r + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (r + 1)) ”

noncomputable def update_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : ((Z.rem r (Znth (lo - 1) arr (0 : Int))) = (0 : Int))) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (lo = pos)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= n)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Int) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH15 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r <= 60)) (PreH18 : (PeriodsOK arr)) (PreH19 : (CellsShaped cellsr)) (PreH20 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH21 : (RowsAgreeExcept v cells cellsr)) ,
  (intArray2.mixed_full ( &( "seg" ) ) 400020 60 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (2))) ((Znth v cellsr __default)))) (cellsr)))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "r" ) )) # Int |-> (r))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def update_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : ((Z.rem r (Znth (lo - 1) arr (0 : Int))) ≠ (0 : Int))) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (lo = pos)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= n)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Int) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH15 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r <= 60)) (PreH18 : (PeriodsOK arr)) (PreH19 : (CellsShaped cellsr)) (PreH20 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH21 : (RowsAgreeExcept v cells cellsr)) ,
  (intArray2.mixed_full ( &( "seg" ) ) 400020 60 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (1))) ((Znth v cellsr __default)))) (cellsr)))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "r" ) )) # Int |-> (r))
|--
  “ ((r + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (r + 1)) ”

noncomputable def update_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : ((Z.rem r (Znth (lo - 1) arr (0 : Int))) ≠ (0 : Int))) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (lo = pos)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= n)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Int) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH15 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r <= 60)) (PreH18 : (PeriodsOK arr)) (PreH19 : (CellsShaped cellsr)) (PreH20 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH21 : (RowsAgreeExcept v cells cellsr)) ,
  (intArray2.mixed_full ( &( "seg" ) ) 400020 60 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (1))) ((Znth v cellsr __default)))) (cellsr)))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "r" ) )) # Int |-> (r))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def update_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (PreH1 : (r < 60)) (PreH2 : (lo = hi)) (PreH3 : (lo = pos)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= n)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH14 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r <= 60)) (PreH17 : (PeriodsOK arr)) (PreH18 : (CellsShaped cellsr)) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr)
|--
  “ ((r ≠ (INT_MIN)) ∨ ((Znth (lo - 1) arr (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth (lo - 1) arr (0 : Int)) ≠ (0 : Int)) ”

noncomputable def update_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (PreH1 : (r < 60)) (PreH2 : (lo = hi)) (PreH3 : (lo = pos)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= n)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH14 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r <= 60)) (PreH17 : (PeriodsOK arr)) (PreH18 : (CellsShaped cellsr)) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def update_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (PreH1 : ((Z.rem r (Znth (lo - 1) arr (0 : Int))) = (0 : Int))) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (lo = pos)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= n)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Int) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH15 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r <= 60)) (PreH18 : (PeriodsOK arr)) (PreH19 : (CellsShaped cellsr)) (PreH20 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH21 : (RowsAgreeExcept v cells cellsr)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def update_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (PreH1 : ((Z.rem r (Znth (lo - 1) arr (0 : Int))) ≠ (0 : Int))) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (lo = pos)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= n)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Int) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH15 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r <= 60)) (PreH18 : (PeriodsOK arr)) (PreH19 : (CellsShaped cellsr)) (PreH20 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH21 : (RowsAgreeExcept v cells cellsr)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def update_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (lo ≠ hi)) (PreH2 : (NodeFits v lo hi)) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Int) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (lo <= pos)) (PreH8 : (pos <= hi)) (PreH9 : (PeriodsOK arr)) (PreH10 : (CellsShaped cells)) (PreH11 : (TreeStaleAt cells arr v lo hi pos)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (((lo + hi) ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def update_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (lo ≠ hi)) (PreH2 : (NodeFits v lo hi)) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Int) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (lo <= pos)) (PreH8 : (pos <= hi)) (PreH9 : (PeriodsOK arr)) (PreH10 : (CellsShaped cells)) (PreH11 : (TreeStaleAt cells arr v lo hi pos)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((lo + hi) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (lo + hi)) ”
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (lo ≠ hi)) (PreH2 : (NodeFits v lo hi)) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Int) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (lo <= pos)) (PreH8 : (pos <= hi)) (PreH9 : (PeriodsOK arr)) (PreH10 : (CellsShaped cells)) (PreH11 : (TreeStaleAt cells arr v lo hi pos)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((lo + hi) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (lo + hi)) ”
)

noncomputable def update_safety_wit_12_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (lo ≠ hi)) (PreH2 : (NodeFits v lo hi)) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Int) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (lo <= pos)) (PreH8 : (pos <= hi)) (PreH9 : (PeriodsOK arr)) (PreH10 : (CellsShaped cells)) (PreH11 : (TreeStaleAt cells arr v lo hi pos)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((lo + hi) <= INT_MAX) ”

noncomputable def update_safety_wit_12_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (lo ≠ hi)) (PreH2 : (NodeFits v lo hi)) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Int) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (lo <= pos)) (PreH8 : (pos <= hi)) (PreH9 : (PeriodsOK arr)) (PreH10 : (CellsShaped cells)) (PreH11 : (TreeStaleAt cells arr v lo hi pos)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((INT_MIN) <= (lo + hi)) ”

noncomputable def update_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (lo ≠ hi)) (PreH2 : (NodeFits v lo hi)) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Int) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (lo <= pos)) (PreH8 : (pos <= hi)) (PreH9 : (PeriodsOK arr)) (PreH10 : (CellsShaped cells)) (PreH11 : (TreeStaleAt cells arr v lo hi pos)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def update_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (pos <= (Z.quot (lo + hi) 2))) (PreH2 : (lo ≠ hi)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (hi <= n)) (PreH5 : (n = ((@Zlength Int) (arr)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (lo <= pos)) (PreH9 : (pos <= hi)) (PreH10 : (PeriodsOK arr)) (PreH11 : (CellsShaped cells)) (PreH12 : (TreeStaleAt cells arr v lo hi pos)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((2 * v) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * v)) ”
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (pos <= (Z.quot (lo + hi) 2))) (PreH2 : (lo ≠ hi)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (hi <= n)) (PreH5 : (n = ((@Zlength Int) (arr)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (lo <= pos)) (PreH9 : (pos <= hi)) (PreH10 : (PeriodsOK arr)) (PreH11 : (CellsShaped cells)) (PreH12 : (TreeStaleAt cells arr v lo hi pos)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((2 * v) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * v)) ”
)

noncomputable def update_safety_wit_14_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (pos <= (Z.quot (lo + hi) 2))) (PreH2 : (lo ≠ hi)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (hi <= n)) (PreH5 : (n = ((@Zlength Int) (arr)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (lo <= pos)) (PreH9 : (pos <= hi)) (PreH10 : (PeriodsOK arr)) (PreH11 : (CellsShaped cells)) (PreH12 : (TreeStaleAt cells arr v lo hi pos)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((2 * v) <= INT_MAX) ”

noncomputable def update_safety_wit_14_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (pos <= (Z.quot (lo + hi) 2))) (PreH2 : (lo ≠ hi)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (hi <= n)) (PreH5 : (n = ((@Zlength Int) (arr)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (lo <= pos)) (PreH9 : (pos <= hi)) (PreH10 : (PeriodsOK arr)) (PreH11 : (CellsShaped cells)) (PreH12 : (TreeStaleAt cells arr v lo hi pos)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((INT_MIN) <= (2 * v)) ”

noncomputable def update_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (pos <= (Z.quot (lo + hi) 2))) (PreH2 : (lo ≠ hi)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (hi <= n)) (PreH5 : (n = ((@Zlength Int) (arr)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (lo <= pos)) (PreH9 : (pos <= hi)) (PreH10 : (PeriodsOK arr)) (PreH11 : (CellsShaped cells)) (PreH12 : (TreeStaleAt cells arr v lo hi pos)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def update_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (pos > (Z.quot (lo + hi) 2))) (PreH2 : (lo ≠ hi)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (hi <= n)) (PreH5 : (n = ((@Zlength Int) (arr)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (lo <= pos)) (PreH9 : (pos <= hi)) (PreH10 : (PeriodsOK arr)) (PreH11 : (CellsShaped cells)) (PreH12 : (TreeStaleAt cells arr v lo hi pos)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (((Z.quot (lo + hi) 2) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot (lo + hi) 2) + 1)) ”

noncomputable def update_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (pos > (Z.quot (lo + hi) 2))) (PreH2 : (lo ≠ hi)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (hi <= n)) (PreH5 : (n = ((@Zlength Int) (arr)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (lo <= pos)) (PreH9 : (pos <= hi)) (PreH10 : (PeriodsOK arr)) (PreH11 : (CellsShaped cells)) (PreH12 : (TreeStaleAt cells arr v lo hi pos)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (((2 * v) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * v) + 1)) ”
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (pos > (Z.quot (lo + hi) 2))) (PreH2 : (lo ≠ hi)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (hi <= n)) (PreH5 : (n = ((@Zlength Int) (arr)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (lo <= pos)) (PreH9 : (pos <= hi)) (PreH10 : (PeriodsOK arr)) (PreH11 : (CellsShaped cells)) (PreH12 : (TreeStaleAt cells arr v lo hi pos)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (((2 * v) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * v) + 1)) ”
)

noncomputable def update_safety_wit_17_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (pos > (Z.quot (lo + hi) 2))) (PreH2 : (lo ≠ hi)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (hi <= n)) (PreH5 : (n = ((@Zlength Int) (arr)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (lo <= pos)) (PreH9 : (pos <= hi)) (PreH10 : (PeriodsOK arr)) (PreH11 : (CellsShaped cells)) (PreH12 : (TreeStaleAt cells arr v lo hi pos)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (((2 * v) + 1) <= INT_MAX) ”

noncomputable def update_safety_wit_17_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (pos > (Z.quot (lo + hi) 2))) (PreH2 : (lo ≠ hi)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (hi <= n)) (PreH5 : (n = ((@Zlength Int) (arr)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (lo <= pos)) (PreH9 : (pos <= hi)) (PreH10 : (PeriodsOK arr)) (PreH11 : (CellsShaped cells)) (PreH12 : (TreeStaleAt cells arr v lo hi pos)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((INT_MIN) <= ((2 * v) + 1)) ”

noncomputable def update_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (pos > (Z.quot (lo + hi) 2))) (PreH2 : (lo ≠ hi)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (hi <= n)) (PreH5 : (n = ((@Zlength Int) (arr)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (lo <= pos)) (PreH9 : (pos <= hi)) (PreH10 : (PeriodsOK arr)) (PreH11 : (CellsShaped cells)) (PreH12 : (TreeStaleAt cells arr v lo hi pos)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((2 * v) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * v)) ”
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (pos > (Z.quot (lo + hi) 2))) (PreH2 : (lo ≠ hi)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (hi <= n)) (PreH5 : (n = ((@Zlength Int) (arr)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (lo <= pos)) (PreH9 : (pos <= hi)) (PreH10 : (PeriodsOK arr)) (PreH11 : (CellsShaped cells)) (PreH12 : (TreeStaleAt cells arr v lo hi pos)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((2 * v) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * v)) ”
)

noncomputable def update_safety_wit_18_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (pos > (Z.quot (lo + hi) 2))) (PreH2 : (lo ≠ hi)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (hi <= n)) (PreH5 : (n = ((@Zlength Int) (arr)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (lo <= pos)) (PreH9 : (pos <= hi)) (PreH10 : (PeriodsOK arr)) (PreH11 : (CellsShaped cells)) (PreH12 : (TreeStaleAt cells arr v lo hi pos)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((2 * v) <= INT_MAX) ”

noncomputable def update_safety_wit_18_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (pos > (Z.quot (lo + hi) 2))) (PreH2 : (lo ≠ hi)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (hi <= n)) (PreH5 : (n = ((@Zlength Int) (arr)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (lo <= pos)) (PreH9 : (pos <= hi)) (PreH10 : (PeriodsOK arr)) (PreH11 : (CellsShaped cells)) (PreH12 : (TreeStaleAt cells arr v lo hi pos)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((INT_MIN) <= (2 * v)) ”

noncomputable def update_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (pos > (Z.quot (lo + hi) 2))) (PreH2 : (lo ≠ hi)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (hi <= n)) (PreH5 : (n = ((@Zlength Int) (arr)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (lo <= pos)) (PreH9 : (pos <= hi)) (PreH10 : (PeriodsOK arr)) (PreH11 : (CellsShaped cells)) (PreH12 : (TreeStaleAt cells arr v lo hi pos)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def update_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (pos > (Z.quot (lo + hi) 2))) (PreH2 : (lo ≠ hi)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (hi <= n)) (PreH5 : (n = ((@Zlength Int) (arr)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (lo <= pos)) (PreH9 : (pos <= hi)) (PreH10 : (PeriodsOK arr)) (PreH11 : (CellsShaped cells)) (PreH12 : (TreeStaleAt cells arr v lo hi pos)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def update_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (pos > (Z.quot (lo + hi) 2))) (PreH2 : (lo ≠ hi)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (hi <= n)) (PreH5 : (n = ((@Zlength Int) (arr)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (lo <= pos)) (PreH9 : (pos <= hi)) (PreH10 : (PeriodsOK arr)) (PreH11 : (CellsShaped cells)) (PreH12 : (TreeStaleAt cells arr v lo hi pos)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def update_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (lo = hi)) (PreH2 : (NodeFits v lo hi)) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Int) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (lo <= pos)) (PreH8 : (pos <= hi)) (PreH9 : (PeriodsOK arr)) (PreH10 : (CellsShaped cells)) (PreH11 : (TreeStaleAt cells arr v lo hi pos)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  EX cellsr : (List (List (Option Int))),
  “ (lo = hi) ” &&
  “ (lo = pos) ” &&
  “ (NodeFits v lo hi) ” &&
  “ (1 <= v) ” &&
  “ (v < 400020) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= n) ” &&
  “ (hi <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int)))) ” &&
  “ (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 60) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cellsr) ” &&
  “ (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) (0 : Int)) ” &&
  “ (RowsAgreeExcept v cells cellsr) ”
  &&  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr)
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (lo = hi)) (PreH2 : (NodeFits v lo hi)) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Int) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (lo <= pos)) (PreH8 : (pos <= hi)) (PreH9 : (PeriodsOK arr)) (PreH10 : (CellsShaped cells)) (PreH11 : (TreeStaleAt cells arr v lo hi pos)) ,
  TT && emp 
|--
  “ (RowsAgreeExcept v cells cells) ” &&
  “ (RowPrefixIs cells v (NodeSlice (arr) (lo) (lo)) (0 : Int)) ” &&
  “ (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6) ” &&
  “ (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int)))) ” &&
  “ (1 <= lo) ” &&
  “ (v < 400020) ” &&
  “ (1 <= v) ”
  &&  emp
)

noncomputable def update_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (lo = hi)) (PreH2 : (NodeFits v lo hi)) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Int) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (lo <= pos)) (PreH8 : (pos <= hi)) (PreH9 : (PeriodsOK arr)) (PreH10 : (CellsShaped cells)) (PreH11 : (TreeStaleAt cells arr v lo hi pos)) ,
  (RowsAgreeExcept v cells cells)

noncomputable def update_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (lo = hi)) (PreH2 : (NodeFits v lo hi)) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Int) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (lo <= pos)) (PreH8 : (pos <= hi)) (PreH9 : (PeriodsOK arr)) (PreH10 : (CellsShaped cells)) (PreH11 : (TreeStaleAt cells arr v lo hi pos)) ,
  (RowPrefixIs cells v (NodeSlice (arr) (lo) (lo)) (0 : Int))

noncomputable def update_entail_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (lo = hi)) (PreH2 : (NodeFits v lo hi)) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Int) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (lo <= pos)) (PreH8 : (pos <= hi)) (PreH9 : (PeriodsOK arr)) (PreH10 : (CellsShaped cells)) (PreH11 : (TreeStaleAt cells arr v lo hi pos)) ,
  (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)

noncomputable def update_entail_wit_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (lo = hi)) (PreH2 : (NodeFits v lo hi)) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Int) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (lo <= pos)) (PreH8 : (pos <= hi)) (PreH9 : (PeriodsOK arr)) (PreH10 : (CellsShaped cells)) (PreH11 : (TreeStaleAt cells arr v lo hi pos)) ,
  (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))

noncomputable def update_entail_wit_1_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (lo = hi)) (PreH2 : (NodeFits v lo hi)) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Int) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (lo <= pos)) (PreH8 : (pos <= hi)) (PreH9 : (PeriodsOK arr)) (PreH10 : (CellsShaped cells)) (PreH11 : (TreeStaleAt cells arr v lo hi pos)) ,
  (1 <= lo)

noncomputable def update_entail_wit_1_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (lo = hi)) (PreH2 : (NodeFits v lo hi)) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Int) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (lo <= pos)) (PreH8 : (pos <= hi)) (PreH9 : (PeriodsOK arr)) (PreH10 : (CellsShaped cells)) (PreH11 : (TreeStaleAt cells arr v lo hi pos)) ,
  (v < 400020)

noncomputable def update_entail_wit_1_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (lo = hi)) (PreH2 : (NodeFits v lo hi)) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Int) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (lo <= pos)) (PreH8 : (pos <= hi)) (PreH9 : (PeriodsOK arr)) (PreH10 : (CellsShaped cells)) (PreH11 : (TreeStaleAt cells arr v lo hi pos)) ,
  (1 <= v)

noncomputable def update_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : ((Z.rem r (Znth (lo - 1) arr (0 : Int))) = (0 : Int))) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (lo = pos)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= n)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Int) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH15 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r <= 60)) (PreH18 : (PeriodsOK arr)) (PreH19 : (CellsShaped cellsr)) (PreH20 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH21 : (RowsAgreeExcept v cells cellsr)) ,
  (intArray2.mixed_full ( &( "seg" ) ) 400020 60 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (2))) ((Znth v cellsr __default)))) (cellsr)))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
|--
  EX cellsr_2 : (List (List (Option Int))),
  “ (lo = hi) ” &&
  “ (lo = pos) ” &&
  “ (NodeFits v lo hi) ” &&
  “ (1 <= v) ” &&
  “ (v < 400020) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= n) ” &&
  “ (hi <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int)))) ” &&
  “ (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6) ” &&
  “ ((0 : Int) <= (r + 1)) ” &&
  “ ((r + 1) <= 60) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cellsr_2) ” &&
  “ (RowPrefixIs cellsr_2 v (NodeSlice (arr) (lo) (hi)) (r + 1)) ” &&
  “ (RowsAgreeExcept v cells cellsr_2) ”
  &&  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr_2)
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : ((Z.rem r (Znth (lo - 1) arr (0 : Int))) = (0 : Int))) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (lo = pos)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= n)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Int) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH15 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r <= 60)) (PreH18 : (PeriodsOK arr)) (PreH19 : (CellsShaped cellsr)) (PreH20 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH21 : (RowsAgreeExcept v cells cellsr)) ,
  TT && emp 
|--
  “ (RowsAgreeExcept v cells ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (2))) ((Znth v cellsr __default)))) (cellsr))) ” &&
  “ (RowPrefixIs ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (2))) ((Znth v cellsr __default)))) (cellsr)) v (NodeSlice (arr) (lo) (lo)) (r + 1)) ” &&
  “ (CellsShaped ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (2))) ((Znth v cellsr __default)))) (cellsr))) ”
  &&  emp
)

noncomputable def update_entail_wit_2_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : ((Z.rem r (Znth (lo - 1) arr (0 : Int))) = (0 : Int))) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (lo = pos)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= n)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Int) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH15 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r <= 60)) (PreH18 : (PeriodsOK arr)) (PreH19 : (CellsShaped cellsr)) (PreH20 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH21 : (RowsAgreeExcept v cells cellsr)) ,
  (RowsAgreeExcept v cells ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (2))) ((Znth v cellsr __default)))) (cellsr)))

noncomputable def update_entail_wit_2_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : ((Z.rem r (Znth (lo - 1) arr (0 : Int))) = (0 : Int))) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (lo = pos)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= n)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Int) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH15 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r <= 60)) (PreH18 : (PeriodsOK arr)) (PreH19 : (CellsShaped cellsr)) (PreH20 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH21 : (RowsAgreeExcept v cells cellsr)) ,
  (RowPrefixIs ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (2))) ((Znth v cellsr __default)))) (cellsr)) v (NodeSlice (arr) (lo) (lo)) (r + 1))

noncomputable def update_entail_wit_2_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : ((Z.rem r (Znth (lo - 1) arr (0 : Int))) = (0 : Int))) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (lo = pos)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= n)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Int) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH15 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r <= 60)) (PreH18 : (PeriodsOK arr)) (PreH19 : (CellsShaped cellsr)) (PreH20 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH21 : (RowsAgreeExcept v cells cellsr)) ,
  (CellsShaped ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (2))) ((Znth v cellsr __default)))) (cellsr)))

noncomputable def update_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : ((Z.rem r (Znth (lo - 1) arr (0 : Int))) ≠ (0 : Int))) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (lo = pos)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= n)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Int) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH15 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r <= 60)) (PreH18 : (PeriodsOK arr)) (PreH19 : (CellsShaped cellsr)) (PreH20 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH21 : (RowsAgreeExcept v cells cellsr)) ,
  (intArray2.mixed_full ( &( "seg" ) ) 400020 60 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (1))) ((Znth v cellsr __default)))) (cellsr)))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
|--
  EX cellsr_2 : (List (List (Option Int))),
  “ (lo = hi) ” &&
  “ (lo = pos) ” &&
  “ (NodeFits v lo hi) ” &&
  “ (1 <= v) ” &&
  “ (v < 400020) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= n) ” &&
  “ (hi <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int)))) ” &&
  “ (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6) ” &&
  “ ((0 : Int) <= (r + 1)) ” &&
  “ ((r + 1) <= 60) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cellsr_2) ” &&
  “ (RowPrefixIs cellsr_2 v (NodeSlice (arr) (lo) (hi)) (r + 1)) ” &&
  “ (RowsAgreeExcept v cells cellsr_2) ”
  &&  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr_2)
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : ((Z.rem r (Znth (lo - 1) arr (0 : Int))) ≠ (0 : Int))) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (lo = pos)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= n)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Int) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH15 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r <= 60)) (PreH18 : (PeriodsOK arr)) (PreH19 : (CellsShaped cellsr)) (PreH20 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH21 : (RowsAgreeExcept v cells cellsr)) ,
  TT && emp 
|--
  “ (RowsAgreeExcept v cells ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (1))) ((Znth v cellsr __default)))) (cellsr))) ” &&
  “ (RowPrefixIs ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (1))) ((Znth v cellsr __default)))) (cellsr)) v (NodeSlice (arr) (lo) (lo)) (r + 1)) ” &&
  “ (CellsShaped ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (1))) ((Znth v cellsr __default)))) (cellsr))) ”
  &&  emp
)

noncomputable def update_entail_wit_2_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : ((Z.rem r (Znth (lo - 1) arr (0 : Int))) ≠ (0 : Int))) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (lo = pos)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= n)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Int) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH15 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r <= 60)) (PreH18 : (PeriodsOK arr)) (PreH19 : (CellsShaped cellsr)) (PreH20 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH21 : (RowsAgreeExcept v cells cellsr)) ,
  (RowsAgreeExcept v cells ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (1))) ((Znth v cellsr __default)))) (cellsr)))

noncomputable def update_entail_wit_2_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : ((Z.rem r (Znth (lo - 1) arr (0 : Int))) ≠ (0 : Int))) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (lo = pos)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= n)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Int) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH15 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r <= 60)) (PreH18 : (PeriodsOK arr)) (PreH19 : (CellsShaped cellsr)) (PreH20 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH21 : (RowsAgreeExcept v cells cellsr)) ,
  (RowPrefixIs ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (1))) ((Znth v cellsr __default)))) (cellsr)) v (NodeSlice (arr) (lo) (lo)) (r + 1))

noncomputable def update_entail_wit_2_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : ((Z.rem r (Znth (lo - 1) arr (0 : Int))) ≠ (0 : Int))) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (lo = pos)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= n)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Int) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH15 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r <= 60)) (PreH18 : (PeriodsOK arr)) (PreH19 : (CellsShaped cellsr)) (PreH20 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH21 : (RowsAgreeExcept v cells cellsr)) ,
  (CellsShaped ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (1))) ((Znth v cellsr __default)))) (cellsr)))

noncomputable def update_entail_wit_3_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 arr (2 * v) lo (Z.quot (lo + hi) 2))) (PreH3 : (CellsAgreeOutside (2 * v) lo (Z.quot (lo + hi) 2) cells cells1)) (PreH4 : (pos <= (Z.quot (lo + hi) 2))) (PreH5 : (lo ≠ hi)) (PreH6 : (NodeFits v lo hi)) (PreH7 : (hi <= n)) (PreH8 : (n = ((@Zlength Int) (arr)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (lo <= pos)) (PreH12 : (pos <= hi)) (PreH13 : (PeriodsOK arr)) (PreH14 : (CellsShaped cells)) (PreH15 : (TreeStaleAt cells arr v lo hi pos)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)
|--
  EX cells2 : (List (List (Option Int))),
  “ (NodeFits v lo hi) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= (Z.quot (lo + hi) 2)) ” &&
  “ ((Z.quot (lo + hi) 2) < hi) ” &&
  “ (hi <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((Z.quot (lo + hi) 2) = (Z.quot (lo + hi) 2)) ” &&
  “ (lo <= pos) ” &&
  “ (pos <= hi) ” &&
  “ (((2 * v) + 1) < 400020) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cells2) ” &&
  “ (TreeOK cells2 arr (2 * v) lo (Z.quot (lo + hi) 2)) ” &&
  “ (TreeOK cells2 arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ” &&
  “ (CellsAgreeOutside v lo hi cells cells2) ”
  &&  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells2)
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 arr (2 * v) lo (Z.quot (lo + hi) 2))) (PreH3 : (CellsAgreeOutside (2 * v) lo (Z.quot (lo + hi) 2) cells cells1)) (PreH4 : (pos <= (Z.quot (lo + hi) 2))) (PreH5 : (lo ≠ hi)) (PreH6 : (NodeFits v lo hi)) (PreH7 : (hi <= n)) (PreH8 : (n = ((@Zlength Int) (arr)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (lo <= pos)) (PreH12 : (pos <= hi)) (PreH13 : (PeriodsOK arr)) (PreH14 : (CellsShaped cells)) (PreH15 : (TreeStaleAt cells arr v lo hi pos)) ,
  TT && emp 
|--
  “ (CellsAgreeOutside v lo hi cells cells1) ” &&
  “ (TreeOK cells1 arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ” &&
  “ (((2 * v) + 1) < 400020) ” &&
  “ ((Z.quot (lo + hi) 2) < hi) ” &&
  “ (1 <= lo) ”
  &&  emp
)

noncomputable def update_entail_wit_3_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 arr (2 * v) lo (Z.quot (lo + hi) 2))) (PreH3 : (CellsAgreeOutside (2 * v) lo (Z.quot (lo + hi) 2) cells cells1)) (PreH4 : (pos <= (Z.quot (lo + hi) 2))) (PreH5 : (lo ≠ hi)) (PreH6 : (NodeFits v lo hi)) (PreH7 : (hi <= n)) (PreH8 : (n = ((@Zlength Int) (arr)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (lo <= pos)) (PreH12 : (pos <= hi)) (PreH13 : (PeriodsOK arr)) (PreH14 : (CellsShaped cells)) (PreH15 : (TreeStaleAt cells arr v lo hi pos)) ,
  (CellsAgreeOutside v lo hi cells cells1)

noncomputable def update_entail_wit_3_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 arr (2 * v) lo (Z.quot (lo + hi) 2))) (PreH3 : (CellsAgreeOutside (2 * v) lo (Z.quot (lo + hi) 2) cells cells1)) (PreH4 : (pos <= (Z.quot (lo + hi) 2))) (PreH5 : (lo ≠ hi)) (PreH6 : (NodeFits v lo hi)) (PreH7 : (hi <= n)) (PreH8 : (n = ((@Zlength Int) (arr)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (lo <= pos)) (PreH12 : (pos <= hi)) (PreH13 : (PeriodsOK arr)) (PreH14 : (CellsShaped cells)) (PreH15 : (TreeStaleAt cells arr v lo hi pos)) ,
  (TreeOK cells1 arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi)

noncomputable def update_entail_wit_3_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 arr (2 * v) lo (Z.quot (lo + hi) 2))) (PreH3 : (CellsAgreeOutside (2 * v) lo (Z.quot (lo + hi) 2) cells cells1)) (PreH4 : (pos <= (Z.quot (lo + hi) 2))) (PreH5 : (lo ≠ hi)) (PreH6 : (NodeFits v lo hi)) (PreH7 : (hi <= n)) (PreH8 : (n = ((@Zlength Int) (arr)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (lo <= pos)) (PreH12 : (pos <= hi)) (PreH13 : (PeriodsOK arr)) (PreH14 : (CellsShaped cells)) (PreH15 : (TreeStaleAt cells arr v lo hi pos)) ,
  (((2 * v) + 1) < 400020)

noncomputable def update_entail_wit_3_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 arr (2 * v) lo (Z.quot (lo + hi) 2))) (PreH3 : (CellsAgreeOutside (2 * v) lo (Z.quot (lo + hi) 2) cells cells1)) (PreH4 : (pos <= (Z.quot (lo + hi) 2))) (PreH5 : (lo ≠ hi)) (PreH6 : (NodeFits v lo hi)) (PreH7 : (hi <= n)) (PreH8 : (n = ((@Zlength Int) (arr)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (lo <= pos)) (PreH12 : (pos <= hi)) (PreH13 : (PeriodsOK arr)) (PreH14 : (CellsShaped cells)) (PreH15 : (TreeStaleAt cells arr v lo hi pos)) ,
  ((Z.quot (lo + hi) 2) < hi)

noncomputable def update_entail_wit_3_1_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 arr (2 * v) lo (Z.quot (lo + hi) 2))) (PreH3 : (CellsAgreeOutside (2 * v) lo (Z.quot (lo + hi) 2) cells cells1)) (PreH4 : (pos <= (Z.quot (lo + hi) 2))) (PreH5 : (lo ≠ hi)) (PreH6 : (NodeFits v lo hi)) (PreH7 : (hi <= n)) (PreH8 : (n = ((@Zlength Int) (arr)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (lo <= pos)) (PreH12 : (pos <= hi)) (PreH13 : (PeriodsOK arr)) (PreH14 : (CellsShaped cells)) (PreH15 : (TreeStaleAt cells arr v lo hi pos)) ,
  (1 <= lo)

noncomputable def update_entail_wit_3_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi)) (PreH3 : (CellsAgreeOutside ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi cells cells1)) (PreH4 : (pos > (Z.quot (lo + hi) 2))) (PreH5 : (lo ≠ hi)) (PreH6 : (NodeFits v lo hi)) (PreH7 : (hi <= n)) (PreH8 : (n = ((@Zlength Int) (arr)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (lo <= pos)) (PreH12 : (pos <= hi)) (PreH13 : (PeriodsOK arr)) (PreH14 : (CellsShaped cells)) (PreH15 : (TreeStaleAt cells arr v lo hi pos)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)
|--
  EX cells2 : (List (List (Option Int))),
  “ (NodeFits v lo hi) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= (Z.quot (lo + hi) 2)) ” &&
  “ ((Z.quot (lo + hi) 2) < hi) ” &&
  “ (hi <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((Z.quot (lo + hi) 2) = (Z.quot (lo + hi) 2)) ” &&
  “ (lo <= pos) ” &&
  “ (pos <= hi) ” &&
  “ (((2 * v) + 1) < 400020) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cells2) ” &&
  “ (TreeOK cells2 arr (2 * v) lo (Z.quot (lo + hi) 2)) ” &&
  “ (TreeOK cells2 arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ” &&
  “ (CellsAgreeOutside v lo hi cells cells2) ”
  &&  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells2)
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi)) (PreH3 : (CellsAgreeOutside ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi cells cells1)) (PreH4 : (pos > (Z.quot (lo + hi) 2))) (PreH5 : (lo ≠ hi)) (PreH6 : (NodeFits v lo hi)) (PreH7 : (hi <= n)) (PreH8 : (n = ((@Zlength Int) (arr)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (lo <= pos)) (PreH12 : (pos <= hi)) (PreH13 : (PeriodsOK arr)) (PreH14 : (CellsShaped cells)) (PreH15 : (TreeStaleAt cells arr v lo hi pos)) ,
  TT && emp 
|--
  “ (CellsAgreeOutside v lo hi cells cells1) ” &&
  “ (TreeOK cells1 arr (2 * v) lo (Z.quot (lo + hi) 2)) ” &&
  “ (((2 * v) + 1) < 400020) ” &&
  “ (lo <= (Z.quot (lo + hi) 2)) ” &&
  “ (1 <= lo) ”
  &&  emp
)

noncomputable def update_entail_wit_3_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi)) (PreH3 : (CellsAgreeOutside ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi cells cells1)) (PreH4 : (pos > (Z.quot (lo + hi) 2))) (PreH5 : (lo ≠ hi)) (PreH6 : (NodeFits v lo hi)) (PreH7 : (hi <= n)) (PreH8 : (n = ((@Zlength Int) (arr)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (lo <= pos)) (PreH12 : (pos <= hi)) (PreH13 : (PeriodsOK arr)) (PreH14 : (CellsShaped cells)) (PreH15 : (TreeStaleAt cells arr v lo hi pos)) ,
  (CellsAgreeOutside v lo hi cells cells1)

noncomputable def update_entail_wit_3_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi)) (PreH3 : (CellsAgreeOutside ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi cells cells1)) (PreH4 : (pos > (Z.quot (lo + hi) 2))) (PreH5 : (lo ≠ hi)) (PreH6 : (NodeFits v lo hi)) (PreH7 : (hi <= n)) (PreH8 : (n = ((@Zlength Int) (arr)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (lo <= pos)) (PreH12 : (pos <= hi)) (PreH13 : (PeriodsOK arr)) (PreH14 : (CellsShaped cells)) (PreH15 : (TreeStaleAt cells arr v lo hi pos)) ,
  (TreeOK cells1 arr (2 * v) lo (Z.quot (lo + hi) 2))

noncomputable def update_entail_wit_3_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi)) (PreH3 : (CellsAgreeOutside ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi cells cells1)) (PreH4 : (pos > (Z.quot (lo + hi) 2))) (PreH5 : (lo ≠ hi)) (PreH6 : (NodeFits v lo hi)) (PreH7 : (hi <= n)) (PreH8 : (n = ((@Zlength Int) (arr)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (lo <= pos)) (PreH12 : (pos <= hi)) (PreH13 : (PeriodsOK arr)) (PreH14 : (CellsShaped cells)) (PreH15 : (TreeStaleAt cells arr v lo hi pos)) ,
  (((2 * v) + 1) < 400020)

noncomputable def update_entail_wit_3_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi)) (PreH3 : (CellsAgreeOutside ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi cells cells1)) (PreH4 : (pos > (Z.quot (lo + hi) 2))) (PreH5 : (lo ≠ hi)) (PreH6 : (NodeFits v lo hi)) (PreH7 : (hi <= n)) (PreH8 : (n = ((@Zlength Int) (arr)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (lo <= pos)) (PreH12 : (pos <= hi)) (PreH13 : (PeriodsOK arr)) (PreH14 : (CellsShaped cells)) (PreH15 : (TreeStaleAt cells arr v lo hi pos)) ,
  (lo <= (Z.quot (lo + hi) 2))

noncomputable def update_entail_wit_3_2_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi)) (PreH3 : (CellsAgreeOutside ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi cells cells1)) (PreH4 : (pos > (Z.quot (lo + hi) 2))) (PreH5 : (lo ≠ hi)) (PreH6 : (NodeFits v lo hi)) (PreH7 : (hi <= n)) (PreH8 : (n = ((@Zlength Int) (arr)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (lo <= pos)) (PreH12 : (pos <= hi)) (PreH13 : (PeriodsOK arr)) (PreH14 : (CellsShaped cells)) (PreH15 : (TreeStaleAt cells arr v lo hi pos)) ,
  (1 <= lo)

noncomputable def update_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (PreH1 : (r >= 60)) (PreH2 : (lo = hi)) (PreH3 : (lo = pos)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= n)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH14 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r <= 60)) (PreH17 : (PeriodsOK arr)) (PreH18 : (CellsShaped cellsr)) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr)
|--
  EX cells1 : (List (List (Option Int))),
  “ (CellsShaped cells1) ” &&
  “ (TreeOK cells1 arr v lo hi) ” &&
  “ (CellsAgreeOutside v lo hi cells cells1) ”
  &&  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (PreH1 : (r >= 60)) (PreH2 : (lo = hi)) (PreH3 : (lo = pos)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= n)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH14 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r <= 60)) (PreH17 : (PeriodsOK arr)) (PreH18 : (CellsShaped cellsr)) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  TT && emp 
|--
  “ (CellsAgreeOutside v lo lo cells cellsr) ” &&
  “ (TreeOK cellsr arr v lo lo) ”
  &&  emp
)

noncomputable def update_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (PreH1 : (r >= 60)) (PreH2 : (lo = hi)) (PreH3 : (lo = pos)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= n)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH14 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r <= 60)) (PreH17 : (PeriodsOK arr)) (PreH18 : (CellsShaped cellsr)) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  (CellsAgreeOutside v lo lo cells cellsr)

noncomputable def update_return_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (PreH1 : (r >= 60)) (PreH2 : (lo = hi)) (PreH3 : (lo = pos)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= n)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH14 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r <= 60)) (PreH17 : (PeriodsOK arr)) (PreH18 : (CellsShaped cellsr)) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  (TreeOK cellsr arr v lo lo)

noncomputable def update_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cells2 : (List (List (Option Int)))) (mid : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (RowIs cells1 v (NodeSlice (arr) (lo) (hi)))) (PreH3 : (RowsAgreeExcept v cells2 cells1)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= lo)) (PreH6 : (lo <= mid)) (PreH7 : (mid < hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Int) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (mid = (Z.quot (lo + hi) 2))) (PreH13 : (lo <= pos)) (PreH14 : (pos <= hi)) (PreH15 : (((2 * v) + 1) < 400020)) (PreH16 : (PeriodsOK arr)) (PreH17 : (CellsShaped cells2)) (PreH18 : (TreeOK cells2 arr (2 * v) lo mid)) (PreH19 : (TreeOK cells2 arr ((2 * v) + 1) (mid + 1) hi)) (PreH20 : (CellsAgreeOutside v lo hi cells cells2)) ,
  (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
|--
  EX cells1_2 : (List (List (Option Int))),
  “ (CellsShaped cells1_2) ” &&
  “ (TreeOK cells1_2 arr v lo hi) ” &&
  “ (CellsAgreeOutside v lo hi cells cells1_2) ”
  &&  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1_2)
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cells2 : (List (List (Option Int)))) (mid : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (RowIs cells1 v (NodeSlice (arr) (lo) (hi)))) (PreH3 : (RowsAgreeExcept v cells2 cells1)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= lo)) (PreH6 : (lo <= mid)) (PreH7 : (mid < hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Int) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (mid = (Z.quot (lo + hi) 2))) (PreH13 : (lo <= pos)) (PreH14 : (pos <= hi)) (PreH15 : (((2 * v) + 1) < 400020)) (PreH16 : (PeriodsOK arr)) (PreH17 : (CellsShaped cells2)) (PreH18 : (TreeOK cells2 arr (2 * v) lo mid)) (PreH19 : (TreeOK cells2 arr ((2 * v) + 1) (mid + 1) hi)) (PreH20 : (CellsAgreeOutside v lo hi cells cells2)) ,
  TT && emp 
|--
  “ (CellsAgreeOutside v lo hi cells cells1) ” &&
  “ (TreeOK cells1 arr v lo hi) ”
  &&  emp
)

noncomputable def update_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cells2 : (List (List (Option Int)))) (mid : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (RowIs cells1 v (NodeSlice (arr) (lo) (hi)))) (PreH3 : (RowsAgreeExcept v cells2 cells1)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= lo)) (PreH6 : (lo <= mid)) (PreH7 : (mid < hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Int) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (mid = (Z.quot (lo + hi) 2))) (PreH13 : (lo <= pos)) (PreH14 : (pos <= hi)) (PreH15 : (((2 * v) + 1) < 400020)) (PreH16 : (PeriodsOK arr)) (PreH17 : (CellsShaped cells2)) (PreH18 : (TreeOK cells2 arr (2 * v) lo mid)) (PreH19 : (TreeOK cells2 arr ((2 * v) + 1) (mid + 1) hi)) (PreH20 : (CellsAgreeOutside v lo hi cells cells2)) ,
  (CellsAgreeOutside v lo hi cells cells1)

noncomputable def update_return_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cells2 : (List (List (Option Int)))) (mid : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (RowIs cells1 v (NodeSlice (arr) (lo) (hi)))) (PreH3 : (RowsAgreeExcept v cells2 cells1)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= lo)) (PreH6 : (lo <= mid)) (PreH7 : (mid < hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Int) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (mid = (Z.quot (lo + hi) 2))) (PreH13 : (lo <= pos)) (PreH14 : (pos <= hi)) (PreH15 : (((2 * v) + 1) < 400020)) (PreH16 : (PeriodsOK arr)) (PreH17 : (CellsShaped cells2)) (PreH18 : (TreeOK cells2 arr (2 * v) lo mid)) (PreH19 : (TreeOK cells2 arr ((2 * v) + 1) (mid + 1) hi)) (PreH20 : (CellsAgreeOutside v lo hi cells cells2)) ,
  (TreeOK cells1 arr v lo hi)

noncomputable def update_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (PreH1 : (r < 60)) (PreH2 : (lo = hi)) (PreH3 : (lo = pos)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= n)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH14 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r <= 60)) (PreH17 : (PeriodsOK arr)) (PreH18 : (CellsShaped cellsr)) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr)
|--
  “ (r < 60) ” &&
  “ (lo = hi) ” &&
  “ (lo = pos) ” &&
  “ (NodeFits v lo hi) ” &&
  “ (1 <= v) ” &&
  “ (v < 400020) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= n) ” &&
  “ (hi <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int)))) ” &&
  “ (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r <= 60) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cellsr) ” &&
  “ (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r) ” &&
  “ (RowsAgreeExcept v cells cellsr) ”
  &&  (((( &( "a_" ) ) + (lo * sizeof(INT)))) # Int |-> ((Znth (lo - 1) arr (0 : Int))))
  ** (intArray.missing_i ( &( "a_" ) ) lo 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr)

noncomputable def update_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : ((Z.rem r (Znth (lo - 1) arr (0 : Int))) = (0 : Int))) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (lo = pos)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= n)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Int) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH15 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r <= 60)) (PreH18 : (PeriodsOK arr)) (PreH19 : (CellsShaped cellsr)) (PreH20 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH21 : (RowsAgreeExcept v cells cellsr)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr)
|--
  “ ((Z.rem r (Znth (lo - 1) arr (0 : Int))) = (0 : Int)) ” &&
  “ (r < 60) ” &&
  “ (lo = hi) ” &&
  “ (lo = pos) ” &&
  “ (NodeFits v lo hi) ” &&
  “ (1 <= v) ” &&
  “ (v < 400020) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= n) ” &&
  “ (hi <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int)))) ” &&
  “ (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r <= 60) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cellsr) ” &&
  “ (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r) ” &&
  “ (RowsAgreeExcept v cells cellsr) ”
  &&  ((((( &( "seg" ) ) + (v * (sizeof(INT) * 60))) + (r * sizeof(INT)))) # Int |->_)
  ** (intArray.mixed_missing_i (( &( "seg" ) ) + (v * (sizeof(INT) * 60))) r (0 : Int) 60 (Znth v cellsr __default))
  ** (intArray2.mixed_missing_i ( &( "seg" ) ) v (0 : Int) 400020 60 cellsr)
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)

noncomputable def update_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : ((Z.rem r (Znth (lo - 1) arr (0 : Int))) ≠ (0 : Int))) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (lo = pos)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= n)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Int) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH15 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r <= 60)) (PreH18 : (PeriodsOK arr)) (PreH19 : (CellsShaped cellsr)) (PreH20 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH21 : (RowsAgreeExcept v cells cellsr)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr)
|--
  “ ((Z.rem r (Znth (lo - 1) arr (0 : Int))) ≠ (0 : Int)) ” &&
  “ (r < 60) ” &&
  “ (lo = hi) ” &&
  “ (lo = pos) ” &&
  “ (NodeFits v lo hi) ” &&
  “ (1 <= v) ” &&
  “ (v < 400020) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= n) ” &&
  “ (hi <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int)))) ” &&
  “ (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r <= 60) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cellsr) ” &&
  “ (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r) ” &&
  “ (RowsAgreeExcept v cells cellsr) ”
  &&  ((((( &( "seg" ) ) + (v * (sizeof(INT) * 60))) + (r * sizeof(INT)))) # Int |->_)
  ** (intArray.mixed_missing_i (( &( "seg" ) ) + (v * (sizeof(INT) * 60))) r (0 : Int) 60 (Znth v cellsr __default))
  ** (intArray2.mixed_missing_i ( &( "seg" ) ) v (0 : Int) 400020 60 cellsr)
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)

noncomputable def update_partial_solve_wit_4_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (pos <= (Z.quot (lo + hi) 2))) (PreH2 : (lo ≠ hi)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (hi <= n)) (PreH5 : (n = ((@Zlength Int) (arr)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (lo <= pos)) (PreH9 : (pos <= hi)) (PreH10 : (PeriodsOK arr)) (PreH11 : (CellsShaped cells)) (PreH12 : (TreeStaleAt cells arr v lo hi pos)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (TreeStaleAt cells arr (2 * v) lo (Z.quot (lo + hi) 2) pos) ” &&
  “ ((Z.quot (lo + hi) 2) <= n) ” &&
  “ (NodeFits (2 * v) lo (Z.quot (lo + hi) 2)) ”
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (pos <= INT_MAX)) (PreH2 : (hi <= INT_MAX)) (PreH3 : (lo <= INT_MAX)) (PreH4 : (v <= INT_MAX)) (PreH5 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH6 : (pos >= INT_MIN)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (v >= INT_MIN)) (PreH10 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH11 : (pos <= (Z.quot (lo + hi) 2))) (PreH12 : (lo ≠ hi)) (PreH13 : (NodeFits v lo hi)) (PreH14 : (hi <= n)) (PreH15 : (n = ((@Zlength Int) (arr)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (lo <= pos)) (PreH19 : (pos <= hi)) (PreH20 : (PeriodsOK arr)) (PreH21 : (CellsShaped cells)) (PreH22 : (TreeStaleAt cells arr v lo hi pos)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (NodeFits (2 * v) lo (Z.quot (lo + hi) 2)) ” &&
  “ ((Z.quot (lo + hi) 2) <= n) ” &&
  “ (TreeStaleAt cells arr (2 * v) lo (Z.quot (lo + hi) 2) pos) ”
)

noncomputable def update_partial_solve_wit_4_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (pos <= INT_MAX)) (PreH2 : (hi <= INT_MAX)) (PreH3 : (lo <= INT_MAX)) (PreH4 : (v <= INT_MAX)) (PreH5 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH6 : (pos >= INT_MIN)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (v >= INT_MIN)) (PreH10 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH11 : (pos <= (Z.quot (lo + hi) 2))) (PreH12 : (lo ≠ hi)) (PreH13 : (NodeFits v lo hi)) (PreH14 : (hi <= n)) (PreH15 : (n = ((@Zlength Int) (arr)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (lo <= pos)) (PreH19 : (pos <= hi)) (PreH20 : (PeriodsOK arr)) (PreH21 : (CellsShaped cells)) (PreH22 : (TreeStaleAt cells arr v lo hi pos)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (NodeFits (2 * v) lo (Z.quot (lo + hi) 2)) ”

noncomputable def update_partial_solve_wit_4_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (pos <= INT_MAX)) (PreH2 : (hi <= INT_MAX)) (PreH3 : (lo <= INT_MAX)) (PreH4 : (v <= INT_MAX)) (PreH5 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH6 : (pos >= INT_MIN)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (v >= INT_MIN)) (PreH10 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH11 : (pos <= (Z.quot (lo + hi) 2))) (PreH12 : (lo ≠ hi)) (PreH13 : (NodeFits v lo hi)) (PreH14 : (hi <= n)) (PreH15 : (n = ((@Zlength Int) (arr)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (lo <= pos)) (PreH19 : (pos <= hi)) (PreH20 : (PeriodsOK arr)) (PreH21 : (CellsShaped cells)) (PreH22 : (TreeStaleAt cells arr v lo hi pos)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((Z.quot (lo + hi) 2) <= n) ”

noncomputable def update_partial_solve_wit_4_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (pos <= INT_MAX)) (PreH2 : (hi <= INT_MAX)) (PreH3 : (lo <= INT_MAX)) (PreH4 : (v <= INT_MAX)) (PreH5 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH6 : (pos >= INT_MIN)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (v >= INT_MIN)) (PreH10 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH11 : (pos <= (Z.quot (lo + hi) 2))) (PreH12 : (lo ≠ hi)) (PreH13 : (NodeFits v lo hi)) (PreH14 : (hi <= n)) (PreH15 : (n = ((@Zlength Int) (arr)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (lo <= pos)) (PreH19 : (pos <= hi)) (PreH20 : (PeriodsOK arr)) (PreH21 : (CellsShaped cells)) (PreH22 : (TreeStaleAt cells arr v lo hi pos)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (TreeStaleAt cells arr (2 * v) lo (Z.quot (lo + hi) 2) pos) ”

noncomputable def update_partial_solve_wit_4_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (pos <= (Z.quot (lo + hi) 2))) (PreH2 : (lo ≠ hi)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (hi <= n)) (PreH5 : (n = ((@Zlength Int) (arr)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (lo <= pos)) (PreH9 : (pos <= hi)) (PreH10 : (PeriodsOK arr)) (PreH11 : (CellsShaped cells)) (PreH12 : (TreeStaleAt cells arr v lo hi pos)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (NodeFits (2 * v) lo (Z.quot (lo + hi) 2)) ” &&
  “ ((Z.quot (lo + hi) 2) <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (lo <= pos) ” &&
  “ (pos <= (Z.quot (lo + hi) 2)) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cells) ” &&
  “ (TreeStaleAt cells arr (2 * v) lo (Z.quot (lo + hi) 2) pos) ” &&
  “ (pos <= (Z.quot (lo + hi) 2)) ” &&
  “ (lo ≠ hi) ” &&
  “ (NodeFits v lo hi) ” &&
  “ (hi <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (lo <= pos) ” &&
  “ (pos <= hi) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cells) ” &&
  “ (TreeStaleAt cells arr v lo hi pos) ”
  &&  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)

noncomputable def update_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  update_partial_solve_wit_4_pure (programVariables := programVariables) -> update_partial_solve_wit_4_aux (programVariables := programVariables)

noncomputable def update_partial_solve_wit_5_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (pos > (Z.quot (lo + hi) 2))) (PreH2 : (lo ≠ hi)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (hi <= n)) (PreH5 : (n = ((@Zlength Int) (arr)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (lo <= pos)) (PreH9 : (pos <= hi)) (PreH10 : (PeriodsOK arr)) (PreH11 : (CellsShaped cells)) (PreH12 : (TreeStaleAt cells arr v lo hi pos)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (TreeStaleAt cells arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi pos) ” &&
  “ (NodeFits ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ”
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (pos <= INT_MAX)) (PreH2 : (hi <= INT_MAX)) (PreH3 : (lo <= INT_MAX)) (PreH4 : (v <= INT_MAX)) (PreH5 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH6 : (pos >= INT_MIN)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (v >= INT_MIN)) (PreH10 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH11 : (pos > (Z.quot (lo + hi) 2))) (PreH12 : (lo ≠ hi)) (PreH13 : (NodeFits v lo hi)) (PreH14 : (hi <= n)) (PreH15 : (n = ((@Zlength Int) (arr)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (lo <= pos)) (PreH19 : (pos <= hi)) (PreH20 : (PeriodsOK arr)) (PreH21 : (CellsShaped cells)) (PreH22 : (TreeStaleAt cells arr v lo hi pos)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (NodeFits ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ” &&
  “ (TreeStaleAt cells arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi pos) ”
)

noncomputable def update_partial_solve_wit_5_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (pos <= INT_MAX)) (PreH2 : (hi <= INT_MAX)) (PreH3 : (lo <= INT_MAX)) (PreH4 : (v <= INT_MAX)) (PreH5 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH6 : (pos >= INT_MIN)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (v >= INT_MIN)) (PreH10 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH11 : (pos > (Z.quot (lo + hi) 2))) (PreH12 : (lo ≠ hi)) (PreH13 : (NodeFits v lo hi)) (PreH14 : (hi <= n)) (PreH15 : (n = ((@Zlength Int) (arr)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (lo <= pos)) (PreH19 : (pos <= hi)) (PreH20 : (PeriodsOK arr)) (PreH21 : (CellsShaped cells)) (PreH22 : (TreeStaleAt cells arr v lo hi pos)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (NodeFits ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ”

noncomputable def update_partial_solve_wit_5_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (pos <= INT_MAX)) (PreH2 : (hi <= INT_MAX)) (PreH3 : (lo <= INT_MAX)) (PreH4 : (v <= INT_MAX)) (PreH5 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH6 : (pos >= INT_MIN)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (v >= INT_MIN)) (PreH10 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH11 : (pos > (Z.quot (lo + hi) 2))) (PreH12 : (lo ≠ hi)) (PreH13 : (NodeFits v lo hi)) (PreH14 : (hi <= n)) (PreH15 : (n = ((@Zlength Int) (arr)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (lo <= pos)) (PreH19 : (pos <= hi)) (PreH20 : (PeriodsOK arr)) (PreH21 : (CellsShaped cells)) (PreH22 : (TreeStaleAt cells arr v lo hi pos)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (TreeStaleAt cells arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi pos) ”

noncomputable def update_partial_solve_wit_5_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (pos > (Z.quot (lo + hi) 2))) (PreH2 : (lo ≠ hi)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (hi <= n)) (PreH5 : (n = ((@Zlength Int) (arr)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (lo <= pos)) (PreH9 : (pos <= hi)) (PreH10 : (PeriodsOK arr)) (PreH11 : (CellsShaped cells)) (PreH12 : (TreeStaleAt cells arr v lo hi pos)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (NodeFits ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ” &&
  “ (hi <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((Z.quot (lo + hi) 2) + 1) <= pos) ” &&
  “ (pos <= hi) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cells) ” &&
  “ (TreeStaleAt cells arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi pos) ” &&
  “ (pos > (Z.quot (lo + hi) 2)) ” &&
  “ (lo ≠ hi) ” &&
  “ (NodeFits v lo hi) ” &&
  “ (hi <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (lo <= pos) ” &&
  “ (pos <= hi) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cells) ” &&
  “ (TreeStaleAt cells arr v lo hi pos) ”
  &&  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)

noncomputable def update_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  update_partial_solve_wit_5_pure (programVariables := programVariables) -> update_partial_solve_wit_5_aux (programVariables := programVariables)

noncomputable def update_partial_solve_wit_6_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cells2 : (List (List (Option Int)))) (mid : Int) ,
forall (PreH1 : (NodeFits v lo hi)) (PreH2 : (1 <= lo)) (PreH3 : (lo <= mid)) (PreH4 : (mid < hi)) (PreH5 : (hi <= n)) (PreH6 : (n = ((@Zlength Int) (arr)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (mid = (Z.quot (lo + hi) 2))) (PreH10 : (lo <= pos)) (PreH11 : (pos <= hi)) (PreH12 : (((2 * v) + 1) < 400020)) (PreH13 : (PeriodsOK arr)) (PreH14 : (CellsShaped cells2)) (PreH15 : (TreeOK cells2 arr (2 * v) lo mid)) (PreH16 : (TreeOK cells2 arr ((2 * v) + 1) (mid + 1) hi)) (PreH17 : (CellsAgreeOutside v lo hi cells cells2)) ,
  ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells2)
|--
  “ (RowIs cells2 ((2 * v) + 1) (NodeSlice (arr) (((Z.quot (lo + hi) 2) + 1)) (hi))) ” &&
  “ (RowIs cells2 (2 * v) (NodeSlice (arr) (lo) ((Z.quot (lo + hi) 2)))) ” &&
  “ (1 <= v) ”
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cells2 : (List (List (Option Int)))) (mid : Int) ,
forall (PreH1 : (mid <= INT_MAX)) (PreH2 : (pos <= INT_MAX)) (PreH3 : (hi <= INT_MAX)) (PreH4 : (lo <= INT_MAX)) (PreH5 : (v <= INT_MAX)) (PreH6 : (mid >= INT_MIN)) (PreH7 : (pos >= INT_MIN)) (PreH8 : (hi >= INT_MIN)) (PreH9 : (lo >= INT_MIN)) (PreH10 : (v >= INT_MIN)) (PreH11 : (NodeFits v lo hi)) (PreH12 : (1 <= lo)) (PreH13 : (lo <= mid)) (PreH14 : (mid < hi)) (PreH15 : (hi <= n)) (PreH16 : (n = ((@Zlength Int) (arr)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (mid = (Z.quot (lo + hi) 2))) (PreH20 : (lo <= pos)) (PreH21 : (pos <= hi)) (PreH22 : (((2 * v) + 1) < 400020)) (PreH23 : (PeriodsOK arr)) (PreH24 : (CellsShaped cells2)) (PreH25 : (TreeOK cells2 arr (2 * v) lo mid)) (PreH26 : (TreeOK cells2 arr ((2 * v) + 1) (mid + 1) hi)) (PreH27 : (CellsAgreeOutside v lo hi cells cells2)) ,
  ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells2)
|--
  “ (1 <= v) ” &&
  “ (RowIs cells2 (2 * v) (NodeSlice (arr) (lo) ((Z.quot (lo + hi) 2)))) ” &&
  “ (RowIs cells2 ((2 * v) + 1) (NodeSlice (arr) (((Z.quot (lo + hi) 2) + 1)) (hi))) ”
)

noncomputable def update_partial_solve_wit_6_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cells2 : (List (List (Option Int)))) (mid : Int) ,
forall (PreH1 : (mid <= INT_MAX)) (PreH2 : (pos <= INT_MAX)) (PreH3 : (hi <= INT_MAX)) (PreH4 : (lo <= INT_MAX)) (PreH5 : (v <= INT_MAX)) (PreH6 : (mid >= INT_MIN)) (PreH7 : (pos >= INT_MIN)) (PreH8 : (hi >= INT_MIN)) (PreH9 : (lo >= INT_MIN)) (PreH10 : (v >= INT_MIN)) (PreH11 : (NodeFits v lo hi)) (PreH12 : (1 <= lo)) (PreH13 : (lo <= mid)) (PreH14 : (mid < hi)) (PreH15 : (hi <= n)) (PreH16 : (n = ((@Zlength Int) (arr)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (mid = (Z.quot (lo + hi) 2))) (PreH20 : (lo <= pos)) (PreH21 : (pos <= hi)) (PreH22 : (((2 * v) + 1) < 400020)) (PreH23 : (PeriodsOK arr)) (PreH24 : (CellsShaped cells2)) (PreH25 : (TreeOK cells2 arr (2 * v) lo mid)) (PreH26 : (TreeOK cells2 arr ((2 * v) + 1) (mid + 1) hi)) (PreH27 : (CellsAgreeOutside v lo hi cells cells2)) ,
  ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells2)
|--
  “ (1 <= v) ”

noncomputable def update_partial_solve_wit_6_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cells2 : (List (List (Option Int)))) (mid : Int) ,
forall (PreH1 : (mid <= INT_MAX)) (PreH2 : (pos <= INT_MAX)) (PreH3 : (hi <= INT_MAX)) (PreH4 : (lo <= INT_MAX)) (PreH5 : (v <= INT_MAX)) (PreH6 : (mid >= INT_MIN)) (PreH7 : (pos >= INT_MIN)) (PreH8 : (hi >= INT_MIN)) (PreH9 : (lo >= INT_MIN)) (PreH10 : (v >= INT_MIN)) (PreH11 : (NodeFits v lo hi)) (PreH12 : (1 <= lo)) (PreH13 : (lo <= mid)) (PreH14 : (mid < hi)) (PreH15 : (hi <= n)) (PreH16 : (n = ((@Zlength Int) (arr)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (mid = (Z.quot (lo + hi) 2))) (PreH20 : (lo <= pos)) (PreH21 : (pos <= hi)) (PreH22 : (((2 * v) + 1) < 400020)) (PreH23 : (PeriodsOK arr)) (PreH24 : (CellsShaped cells2)) (PreH25 : (TreeOK cells2 arr (2 * v) lo mid)) (PreH26 : (TreeOK cells2 arr ((2 * v) + 1) (mid + 1) hi)) (PreH27 : (CellsAgreeOutside v lo hi cells cells2)) ,
  ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells2)
|--
  “ (RowIs cells2 (2 * v) (NodeSlice (arr) (lo) ((Z.quot (lo + hi) 2)))) ”

noncomputable def update_partial_solve_wit_6_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cells2 : (List (List (Option Int)))) (mid : Int) ,
forall (PreH1 : (mid <= INT_MAX)) (PreH2 : (pos <= INT_MAX)) (PreH3 : (hi <= INT_MAX)) (PreH4 : (lo <= INT_MAX)) (PreH5 : (v <= INT_MAX)) (PreH6 : (mid >= INT_MIN)) (PreH7 : (pos >= INT_MIN)) (PreH8 : (hi >= INT_MIN)) (PreH9 : (lo >= INT_MIN)) (PreH10 : (v >= INT_MIN)) (PreH11 : (NodeFits v lo hi)) (PreH12 : (1 <= lo)) (PreH13 : (lo <= mid)) (PreH14 : (mid < hi)) (PreH15 : (hi <= n)) (PreH16 : (n = ((@Zlength Int) (arr)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (mid = (Z.quot (lo + hi) 2))) (PreH20 : (lo <= pos)) (PreH21 : (pos <= hi)) (PreH22 : (((2 * v) + 1) < 400020)) (PreH23 : (PeriodsOK arr)) (PreH24 : (CellsShaped cells2)) (PreH25 : (TreeOK cells2 arr (2 * v) lo mid)) (PreH26 : (TreeOK cells2 arr ((2 * v) + 1) (mid + 1) hi)) (PreH27 : (CellsAgreeOutside v lo hi cells cells2)) ,
  ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells2)
|--
  “ (RowIs cells2 ((2 * v) + 1) (NodeSlice (arr) (((Z.quot (lo + hi) 2) + 1)) (hi))) ”

noncomputable def update_partial_solve_wit_6_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cells2 : (List (List (Option Int)))) (mid : Int) ,
forall (PreH1 : (NodeFits v lo hi)) (PreH2 : (1 <= lo)) (PreH3 : (lo <= mid)) (PreH4 : (mid < hi)) (PreH5 : (hi <= n)) (PreH6 : (n = ((@Zlength Int) (arr)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (mid = (Z.quot (lo + hi) 2))) (PreH10 : (lo <= pos)) (PreH11 : (pos <= hi)) (PreH12 : (((2 * v) + 1) < 400020)) (PreH13 : (PeriodsOK arr)) (PreH14 : (CellsShaped cells2)) (PreH15 : (TreeOK cells2 arr (2 * v) lo mid)) (PreH16 : (TreeOK cells2 arr ((2 * v) + 1) (mid + 1) hi)) (PreH17 : (CellsAgreeOutside v lo hi cells cells2)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells2)
|--
  “ (1 <= v) ” &&
  “ (((2 * v) + 1) < 400020) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= mid) ” &&
  “ (mid < hi) ” &&
  “ (hi <= ((@Zlength Int) (arr))) ” &&
  “ (((@Zlength Int) (arr)) <= 100000) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cells2) ” &&
  “ (RowIs cells2 (2 * v) (NodeSlice (arr) (lo) (mid))) ” &&
  “ (RowIs cells2 ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi))) ” &&
  “ (NodeFits v lo hi) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= mid) ” &&
  “ (mid < hi) ” &&
  “ (hi <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (mid = (Z.quot (lo + hi) 2)) ” &&
  “ (lo <= pos) ” &&
  “ (pos <= hi) ” &&
  “ (((2 * v) + 1) < 400020) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cells2) ” &&
  “ (TreeOK cells2 arr (2 * v) lo mid) ” &&
  “ (TreeOK cells2 arr ((2 * v) + 1) (mid + 1) hi) ” &&
  “ (CellsAgreeOutside v lo hi cells cells2) ”
  &&  (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells2)
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)

noncomputable def update_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  update_partial_solve_wit_6_pure (programVariables := programVariables) -> update_partial_solve_wit_6_aux (programVariables := programVariables)

noncomputable def query_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (hi <= qr)) (PreH2 : (ql <= lo)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Int) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= ql)) (PreH13 : (ql <= qr)) (PreH14 : (qr <= n)) (PreH15 : (lo <= qr)) (PreH16 : (ql <= hi)) (PreH17 : ((0 : Int) <= t)) (PreH18 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH19 : ((0 : Int) <= (Z.rem t 60))) (PreH20 : ((Z.rem t 60) < 60)) (PreH21 : (PeriodsOK arr)) (PreH22 : (CellsShaped cells)) (PreH23 : (TreeOK cells arr v lo hi)) ,
  (intArray2.mixed_full ( &( "seg" ) ) 400020 60 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) ((Z.rem t 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth v cells __default)) ((Z.rem t 60)))))) ((Znth v cells __default)))) (cells)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
|--
  “ ((t + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth v cells __default)) ((Z.rem t 60)))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (t + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth v cells __default)) ((Z.rem t 60))))) ”
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (hi <= qr)) (PreH2 : (ql <= lo)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Int) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= ql)) (PreH13 : (ql <= qr)) (PreH14 : (qr <= n)) (PreH15 : (lo <= qr)) (PreH16 : (ql <= hi)) (PreH17 : ((0 : Int) <= t)) (PreH18 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH19 : ((0 : Int) <= (Z.rem t 60))) (PreH20 : ((Z.rem t 60) < 60)) (PreH21 : (PeriodsOK arr)) (PreH22 : (CellsShaped cells)) (PreH23 : (TreeOK cells arr v lo hi)) ,
  (intArray2.mixed_full ( &( "seg" ) ) 400020 60 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) ((Z.rem t 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth v cells __default)) ((Z.rem t 60)))))) ((Znth v cells __default)))) (cells)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
|--
  “ ((t + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth v cells __default)) ((Z.rem t 60)))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (t + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth v cells __default)) ((Z.rem t 60))))) ”
)

noncomputable def query_safety_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (hi <= qr)) (PreH2 : (ql <= lo)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Int) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= ql)) (PreH13 : (ql <= qr)) (PreH14 : (qr <= n)) (PreH15 : (lo <= qr)) (PreH16 : (ql <= hi)) (PreH17 : ((0 : Int) <= t)) (PreH18 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH19 : ((0 : Int) <= (Z.rem t 60))) (PreH20 : ((Z.rem t 60) < 60)) (PreH21 : (PeriodsOK arr)) (PreH22 : (CellsShaped cells)) (PreH23 : (TreeOK cells arr v lo hi)) ,
  (intArray2.mixed_full ( &( "seg" ) ) 400020 60 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) ((Z.rem t 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth v cells __default)) ((Z.rem t 60)))))) ((Znth v cells __default)))) (cells)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
|--
  “ ((t + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth v cells __default)) ((Z.rem t 60)))) <= INT_MAX) ”

noncomputable def query_safety_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (hi <= qr)) (PreH2 : (ql <= lo)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Int) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= ql)) (PreH13 : (ql <= qr)) (PreH14 : (qr <= n)) (PreH15 : (lo <= qr)) (PreH16 : (ql <= hi)) (PreH17 : ((0 : Int) <= t)) (PreH18 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH19 : ((0 : Int) <= (Z.rem t 60))) (PreH20 : ((Z.rem t 60) < 60)) (PreH21 : (PeriodsOK arr)) (PreH22 : (CellsShaped cells)) (PreH23 : (TreeOK cells arr v lo hi)) ,
  (intArray2.mixed_full ( &( "seg" ) ) 400020 60 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) ((Z.rem t 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth v cells __default)) ((Z.rem t 60)))))) ((Znth v cells __default)))) (cells)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
|--
  “ ((INT_MIN) <= (t + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth v cells __default)) ((Z.rem t 60))))) ”

noncomputable def query_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (hi <= qr)) (PreH2 : (ql <= lo)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Int) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= ql)) (PreH13 : (ql <= qr)) (PreH14 : (qr <= n)) (PreH15 : (lo <= qr)) (PreH16 : (ql <= hi)) (PreH17 : ((0 : Int) <= t)) (PreH18 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH19 : ((0 : Int) <= (Z.rem t 60))) (PreH20 : ((Z.rem t 60) < 60)) (PreH21 : (PeriodsOK arr)) (PreH22 : (CellsShaped cells)) (PreH23 : (TreeOK cells arr v lo hi)) ,
  ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((t ≠ (INT_MIN)) ∨ (60 ≠ (-1))) ” &&
  “ (60 ≠ (0 : Int)) ”

noncomputable def query_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (hi <= qr)) (PreH2 : (ql <= lo)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Int) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= ql)) (PreH13 : (ql <= qr)) (PreH14 : (qr <= n)) (PreH15 : (lo <= qr)) (PreH16 : (ql <= hi)) (PreH17 : ((0 : Int) <= t)) (PreH18 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH19 : ((0 : Int) <= (Z.rem t 60))) (PreH20 : ((Z.rem t 60) < 60)) (PreH21 : (PeriodsOK arr)) (PreH22 : (CellsShaped cells)) (PreH23 : (TreeOK cells arr v lo hi)) ,
  ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (60 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 60) ”

noncomputable def query_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (ql > lo)) (PreH2 : (NodeFits v lo hi)) (PreH3 : (1 <= v)) (PreH4 : (v < 400020)) (PreH5 : (1 <= lo)) (PreH6 : (lo <= hi)) (PreH7 : (hi <= n)) (PreH8 : (n = ((@Zlength Int) (arr)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (1 <= ql)) (PreH12 : (ql <= qr)) (PreH13 : (qr <= n)) (PreH14 : (lo <= qr)) (PreH15 : (ql <= hi)) (PreH16 : ((0 : Int) <= t)) (PreH17 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH18 : ((0 : Int) <= (Z.rem t 60))) (PreH19 : ((Z.rem t 60) < 60)) (PreH20 : (PeriodsOK arr)) (PreH21 : (CellsShaped cells)) (PreH22 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (((lo + hi) ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def query_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (ql > lo)) (PreH2 : (NodeFits v lo hi)) (PreH3 : (1 <= v)) (PreH4 : (v < 400020)) (PreH5 : (1 <= lo)) (PreH6 : (lo <= hi)) (PreH7 : (hi <= n)) (PreH8 : (n = ((@Zlength Int) (arr)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (1 <= ql)) (PreH12 : (ql <= qr)) (PreH13 : (qr <= n)) (PreH14 : (lo <= qr)) (PreH15 : (ql <= hi)) (PreH16 : ((0 : Int) <= t)) (PreH17 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH18 : ((0 : Int) <= (Z.rem t 60))) (PreH19 : ((Z.rem t 60) < 60)) (PreH20 : (PeriodsOK arr)) (PreH21 : (CellsShaped cells)) (PreH22 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((lo + hi) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (lo + hi)) ”

noncomputable def query_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (ql > lo)) (PreH2 : (NodeFits v lo hi)) (PreH3 : (1 <= v)) (PreH4 : (v < 400020)) (PreH5 : (1 <= lo)) (PreH6 : (lo <= hi)) (PreH7 : (hi <= n)) (PreH8 : (n = ((@Zlength Int) (arr)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (1 <= ql)) (PreH12 : (ql <= qr)) (PreH13 : (qr <= n)) (PreH14 : (lo <= qr)) (PreH15 : (ql <= hi)) (PreH16 : ((0 : Int) <= t)) (PreH17 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH18 : ((0 : Int) <= (Z.rem t 60))) (PreH19 : ((Z.rem t 60) < 60)) (PreH20 : (PeriodsOK arr)) (PreH21 : (CellsShaped cells)) (PreH22 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def query_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (hi > qr)) (PreH2 : (ql <= lo)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Int) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= ql)) (PreH13 : (ql <= qr)) (PreH14 : (qr <= n)) (PreH15 : (lo <= qr)) (PreH16 : (ql <= hi)) (PreH17 : ((0 : Int) <= t)) (PreH18 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH19 : ((0 : Int) <= (Z.rem t 60))) (PreH20 : ((Z.rem t 60) < 60)) (PreH21 : (PeriodsOK arr)) (PreH22 : (CellsShaped cells)) (PreH23 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (((lo + hi) ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def query_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (hi > qr)) (PreH2 : (ql <= lo)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Int) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= ql)) (PreH13 : (ql <= qr)) (PreH14 : (qr <= n)) (PreH15 : (lo <= qr)) (PreH16 : (ql <= hi)) (PreH17 : ((0 : Int) <= t)) (PreH18 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH19 : ((0 : Int) <= (Z.rem t 60))) (PreH20 : ((Z.rem t 60) < 60)) (PreH21 : (PeriodsOK arr)) (PreH22 : (CellsShaped cells)) (PreH23 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((lo + hi) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (lo + hi)) ”

noncomputable def query_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (hi > qr)) (PreH2 : (ql <= lo)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Int) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= ql)) (PreH13 : (ql <= qr)) (PreH14 : (qr <= n)) (PreH15 : (lo <= qr)) (PreH16 : (ql <= hi)) (PreH17 : ((0 : Int) <= t)) (PreH18 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH19 : ((0 : Int) <= (Z.rem t 60))) (PreH20 : ((Z.rem t 60) < 60)) (PreH21 : (PeriodsOK arr)) (PreH22 : (CellsShaped cells)) (PreH23 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def query_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (qr <= (Z.quot (lo + hi) 2))) (PreH2 : (ql > lo)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Int) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= ql)) (PreH13 : (ql <= qr)) (PreH14 : (qr <= n)) (PreH15 : (lo <= qr)) (PreH16 : (ql <= hi)) (PreH17 : ((0 : Int) <= t)) (PreH18 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH19 : ((0 : Int) <= (Z.rem t 60))) (PreH20 : ((Z.rem t 60) < 60)) (PreH21 : (PeriodsOK arr)) (PreH22 : (CellsShaped cells)) (PreH23 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((2 * v) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * v)) ”

noncomputable def query_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (qr <= (Z.quot (lo + hi) 2))) (PreH2 : (ql > lo)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Int) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= ql)) (PreH13 : (ql <= qr)) (PreH14 : (qr <= n)) (PreH15 : (lo <= qr)) (PreH16 : (ql <= hi)) (PreH17 : ((0 : Int) <= t)) (PreH18 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH19 : ((0 : Int) <= (Z.rem t 60))) (PreH20 : ((Z.rem t 60) < 60)) (PreH21 : (PeriodsOK arr)) (PreH22 : (CellsShaped cells)) (PreH23 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def query_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (qr <= (Z.quot (lo + hi) 2))) (PreH2 : (hi > qr)) (PreH3 : (ql <= lo)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= hi)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= ql)) (PreH14 : (ql <= qr)) (PreH15 : (qr <= n)) (PreH16 : (lo <= qr)) (PreH17 : (ql <= hi)) (PreH18 : ((0 : Int) <= t)) (PreH19 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH20 : ((0 : Int) <= (Z.rem t 60))) (PreH21 : ((Z.rem t 60) < 60)) (PreH22 : (PeriodsOK arr)) (PreH23 : (CellsShaped cells)) (PreH24 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((2 * v) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * v)) ”

noncomputable def query_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (qr <= (Z.quot (lo + hi) 2))) (PreH2 : (hi > qr)) (PreH3 : (ql <= lo)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= hi)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= ql)) (PreH14 : (ql <= qr)) (PreH15 : (qr <= n)) (PreH16 : (lo <= qr)) (PreH17 : (ql <= hi)) (PreH18 : ((0 : Int) <= t)) (PreH19 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH20 : ((0 : Int) <= (Z.rem t 60))) (PreH21 : ((Z.rem t 60) < 60)) (PreH22 : (PeriodsOK arr)) (PreH23 : (CellsShaped cells)) (PreH24 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def query_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (ql > (Z.quot (lo + hi) 2))) (PreH2 : (qr > (Z.quot (lo + hi) 2))) (PreH3 : (ql > lo)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= hi)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= ql)) (PreH14 : (ql <= qr)) (PreH15 : (qr <= n)) (PreH16 : (lo <= qr)) (PreH17 : (ql <= hi)) (PreH18 : ((0 : Int) <= t)) (PreH19 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH20 : ((0 : Int) <= (Z.rem t 60))) (PreH21 : ((Z.rem t 60) < 60)) (PreH22 : (PeriodsOK arr)) (PreH23 : (CellsShaped cells)) (PreH24 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (((Z.quot (lo + hi) 2) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot (lo + hi) 2) + 1)) ”

noncomputable def query_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (ql > (Z.quot (lo + hi) 2))) (PreH2 : (qr > (Z.quot (lo + hi) 2))) (PreH3 : (ql > lo)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= hi)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= ql)) (PreH14 : (ql <= qr)) (PreH15 : (qr <= n)) (PreH16 : (lo <= qr)) (PreH17 : (ql <= hi)) (PreH18 : ((0 : Int) <= t)) (PreH19 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH20 : ((0 : Int) <= (Z.rem t 60))) (PreH21 : ((Z.rem t 60) < 60)) (PreH22 : (PeriodsOK arr)) (PreH23 : (CellsShaped cells)) (PreH24 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (((2 * v) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * v) + 1)) ”

noncomputable def query_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (ql > (Z.quot (lo + hi) 2))) (PreH2 : (qr > (Z.quot (lo + hi) 2))) (PreH3 : (ql > lo)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= hi)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= ql)) (PreH14 : (ql <= qr)) (PreH15 : (qr <= n)) (PreH16 : (lo <= qr)) (PreH17 : (ql <= hi)) (PreH18 : ((0 : Int) <= t)) (PreH19 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH20 : ((0 : Int) <= (Z.rem t 60))) (PreH21 : ((Z.rem t 60) < 60)) (PreH22 : (PeriodsOK arr)) (PreH23 : (CellsShaped cells)) (PreH24 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((2 * v) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * v)) ”

noncomputable def query_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (ql > (Z.quot (lo + hi) 2))) (PreH2 : (qr > (Z.quot (lo + hi) 2))) (PreH3 : (ql > lo)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= hi)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= ql)) (PreH14 : (ql <= qr)) (PreH15 : (qr <= n)) (PreH16 : (lo <= qr)) (PreH17 : (ql <= hi)) (PreH18 : ((0 : Int) <= t)) (PreH19 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH20 : ((0 : Int) <= (Z.rem t 60))) (PreH21 : ((Z.rem t 60) < 60)) (PreH22 : (PeriodsOK arr)) (PreH23 : (CellsShaped cells)) (PreH24 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def query_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (ql > (Z.quot (lo + hi) 2))) (PreH2 : (qr > (Z.quot (lo + hi) 2))) (PreH3 : (ql > lo)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= hi)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= ql)) (PreH14 : (ql <= qr)) (PreH15 : (qr <= n)) (PreH16 : (lo <= qr)) (PreH17 : (ql <= hi)) (PreH18 : ((0 : Int) <= t)) (PreH19 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH20 : ((0 : Int) <= (Z.rem t 60))) (PreH21 : ((Z.rem t 60) < 60)) (PreH22 : (PeriodsOK arr)) (PreH23 : (CellsShaped cells)) (PreH24 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def query_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (ql > (Z.quot (lo + hi) 2))) (PreH2 : (qr > (Z.quot (lo + hi) 2))) (PreH3 : (ql > lo)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= hi)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= ql)) (PreH14 : (ql <= qr)) (PreH15 : (qr <= n)) (PreH16 : (lo <= qr)) (PreH17 : (ql <= hi)) (PreH18 : ((0 : Int) <= t)) (PreH19 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH20 : ((0 : Int) <= (Z.rem t 60))) (PreH21 : ((Z.rem t 60) < 60)) (PreH22 : (PeriodsOK arr)) (PreH23 : (CellsShaped cells)) (PreH24 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def query_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (ql > (Z.quot (lo + hi) 2))) (PreH2 : (qr > (Z.quot (lo + hi) 2))) (PreH3 : (hi > qr)) (PreH4 : (ql <= lo)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= hi)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Int) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (1 <= ql)) (PreH15 : (ql <= qr)) (PreH16 : (qr <= n)) (PreH17 : (lo <= qr)) (PreH18 : (ql <= hi)) (PreH19 : ((0 : Int) <= t)) (PreH20 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH21 : ((0 : Int) <= (Z.rem t 60))) (PreH22 : ((Z.rem t 60) < 60)) (PreH23 : (PeriodsOK arr)) (PreH24 : (CellsShaped cells)) (PreH25 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (((Z.quot (lo + hi) 2) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot (lo + hi) 2) + 1)) ”

noncomputable def query_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (ql > (Z.quot (lo + hi) 2))) (PreH2 : (qr > (Z.quot (lo + hi) 2))) (PreH3 : (hi > qr)) (PreH4 : (ql <= lo)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= hi)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Int) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (1 <= ql)) (PreH15 : (ql <= qr)) (PreH16 : (qr <= n)) (PreH17 : (lo <= qr)) (PreH18 : (ql <= hi)) (PreH19 : ((0 : Int) <= t)) (PreH20 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH21 : ((0 : Int) <= (Z.rem t 60))) (PreH22 : ((Z.rem t 60) < 60)) (PreH23 : (PeriodsOK arr)) (PreH24 : (CellsShaped cells)) (PreH25 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (((2 * v) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * v) + 1)) ”

noncomputable def query_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (ql > (Z.quot (lo + hi) 2))) (PreH2 : (qr > (Z.quot (lo + hi) 2))) (PreH3 : (hi > qr)) (PreH4 : (ql <= lo)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= hi)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Int) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (1 <= ql)) (PreH15 : (ql <= qr)) (PreH16 : (qr <= n)) (PreH17 : (lo <= qr)) (PreH18 : (ql <= hi)) (PreH19 : ((0 : Int) <= t)) (PreH20 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH21 : ((0 : Int) <= (Z.rem t 60))) (PreH22 : ((Z.rem t 60) < 60)) (PreH23 : (PeriodsOK arr)) (PreH24 : (CellsShaped cells)) (PreH25 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((2 * v) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * v)) ”

noncomputable def query_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (ql > (Z.quot (lo + hi) 2))) (PreH2 : (qr > (Z.quot (lo + hi) 2))) (PreH3 : (hi > qr)) (PreH4 : (ql <= lo)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= hi)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Int) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (1 <= ql)) (PreH15 : (ql <= qr)) (PreH16 : (qr <= n)) (PreH17 : (lo <= qr)) (PreH18 : (ql <= hi)) (PreH19 : ((0 : Int) <= t)) (PreH20 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH21 : ((0 : Int) <= (Z.rem t 60))) (PreH22 : ((Z.rem t 60) < 60)) (PreH23 : (PeriodsOK arr)) (PreH24 : (CellsShaped cells)) (PreH25 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def query_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (ql > (Z.quot (lo + hi) 2))) (PreH2 : (qr > (Z.quot (lo + hi) 2))) (PreH3 : (hi > qr)) (PreH4 : (ql <= lo)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= hi)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Int) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (1 <= ql)) (PreH15 : (ql <= qr)) (PreH16 : (qr <= n)) (PreH17 : (lo <= qr)) (PreH18 : (ql <= hi)) (PreH19 : ((0 : Int) <= t)) (PreH20 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH21 : ((0 : Int) <= (Z.rem t 60))) (PreH22 : ((Z.rem t 60) < 60)) (PreH23 : (PeriodsOK arr)) (PreH24 : (CellsShaped cells)) (PreH25 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def query_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (ql > (Z.quot (lo + hi) 2))) (PreH2 : (qr > (Z.quot (lo + hi) 2))) (PreH3 : (hi > qr)) (PreH4 : (ql <= lo)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= hi)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Int) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (1 <= ql)) (PreH15 : (ql <= qr)) (PreH16 : (qr <= n)) (PreH17 : (lo <= qr)) (PreH18 : (ql <= hi)) (PreH19 : ((0 : Int) <= t)) (PreH20 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH21 : ((0 : Int) <= (Z.rem t 60))) (PreH22 : ((Z.rem t 60) < 60)) (PreH23 : (PeriodsOK arr)) (PreH24 : (CellsShaped cells)) (PreH25 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def query_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (ql <= (Z.quot (lo + hi) 2))) (PreH2 : (qr > (Z.quot (lo + hi) 2))) (PreH3 : (ql > lo)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= hi)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= ql)) (PreH14 : (ql <= qr)) (PreH15 : (qr <= n)) (PreH16 : (lo <= qr)) (PreH17 : (ql <= hi)) (PreH18 : ((0 : Int) <= t)) (PreH19 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH20 : ((0 : Int) <= (Z.rem t 60))) (PreH21 : ((Z.rem t 60) < 60)) (PreH22 : (PeriodsOK arr)) (PreH23 : (CellsShaped cells)) (PreH24 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mt" ) )) # Int |->_)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((2 * v) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * v)) ”

noncomputable def query_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (ql <= (Z.quot (lo + hi) 2))) (PreH2 : (qr > (Z.quot (lo + hi) 2))) (PreH3 : (ql > lo)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= hi)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= ql)) (PreH14 : (ql <= qr)) (PreH15 : (qr <= n)) (PreH16 : (lo <= qr)) (PreH17 : (ql <= hi)) (PreH18 : ((0 : Int) <= t)) (PreH19 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH20 : ((0 : Int) <= (Z.rem t 60))) (PreH21 : ((Z.rem t 60) < 60)) (PreH22 : (PeriodsOK arr)) (PreH23 : (CellsShaped cells)) (PreH24 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mt" ) )) # Int |->_)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def query_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (ql <= (Z.quot (lo + hi) 2))) (PreH2 : (qr > (Z.quot (lo + hi) 2))) (PreH3 : (hi > qr)) (PreH4 : (ql <= lo)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= hi)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Int) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (1 <= ql)) (PreH15 : (ql <= qr)) (PreH16 : (qr <= n)) (PreH17 : (lo <= qr)) (PreH18 : (ql <= hi)) (PreH19 : ((0 : Int) <= t)) (PreH20 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH21 : ((0 : Int) <= (Z.rem t 60))) (PreH22 : ((Z.rem t 60) < 60)) (PreH23 : (PeriodsOK arr)) (PreH24 : (CellsShaped cells)) (PreH25 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mt" ) )) # Int |->_)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((2 * v) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * v)) ”

noncomputable def query_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (ql <= (Z.quot (lo + hi) 2))) (PreH2 : (qr > (Z.quot (lo + hi) 2))) (PreH3 : (hi > qr)) (PreH4 : (ql <= lo)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= hi)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Int) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (1 <= ql)) (PreH15 : (ql <= qr)) (PreH16 : (qr <= n)) (PreH17 : (lo <= qr)) (PreH18 : (ql <= hi)) (PreH19 : ((0 : Int) <= t)) (PreH20 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH21 : ((0 : Int) <= (Z.rem t 60))) (PreH22 : ((Z.rem t 60) < 60)) (PreH23 : (PeriodsOK arr)) (PreH24 : (CellsShaped cells)) (PreH25 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mt" ) )) # Int |->_)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def query_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (lo) ((Z.quot (lo + hi) 2)) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))))) (PreH4 : (ql <= (Z.quot (lo + hi) 2))) (PreH5 : (qr > (Z.quot (lo + hi) 2))) (PreH6 : (ql > lo)) (PreH7 : (NodeFits v lo hi)) (PreH8 : (1 <= v)) (PreH9 : (v < 400020)) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : (n = ((@Zlength Int) (arr)))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (1 <= ql)) (PreH17 : (ql <= qr)) (PreH18 : (qr <= n)) (PreH19 : (lo <= qr)) (PreH20 : (ql <= hi)) (PreH21 : ((0 : Int) <= t)) (PreH22 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH23 : ((0 : Int) <= (Z.rem t 60))) (PreH24 : ((Z.rem t 60) < 60)) (PreH25 : (PeriodsOK arr)) (PreH26 : (CellsShaped cells)) (PreH27 : (TreeOK cells arr v lo hi)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
  ** ((( &( "mt" ) )) # Int |-> (retval))
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
|--
  “ (((Z.quot (lo + hi) 2) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot (lo + hi) 2) + 1)) ”

noncomputable def query_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (lo) ((Z.quot (lo + hi) 2)) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))))) (PreH4 : (ql <= (Z.quot (lo + hi) 2))) (PreH5 : (qr > (Z.quot (lo + hi) 2))) (PreH6 : (ql > lo)) (PreH7 : (NodeFits v lo hi)) (PreH8 : (1 <= v)) (PreH9 : (v < 400020)) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : (n = ((@Zlength Int) (arr)))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (1 <= ql)) (PreH17 : (ql <= qr)) (PreH18 : (qr <= n)) (PreH19 : (lo <= qr)) (PreH20 : (ql <= hi)) (PreH21 : ((0 : Int) <= t)) (PreH22 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH23 : ((0 : Int) <= (Z.rem t 60))) (PreH24 : ((Z.rem t 60) < 60)) (PreH25 : (PeriodsOK arr)) (PreH26 : (CellsShaped cells)) (PreH27 : (TreeOK cells arr v lo hi)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
  ** ((( &( "mt" ) )) # Int |-> (retval))
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
|--
  “ (((2 * v) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * v) + 1)) ”

noncomputable def query_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (lo) ((Z.quot (lo + hi) 2)) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))))) (PreH4 : (ql <= (Z.quot (lo + hi) 2))) (PreH5 : (qr > (Z.quot (lo + hi) 2))) (PreH6 : (ql > lo)) (PreH7 : (NodeFits v lo hi)) (PreH8 : (1 <= v)) (PreH9 : (v < 400020)) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : (n = ((@Zlength Int) (arr)))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (1 <= ql)) (PreH17 : (ql <= qr)) (PreH18 : (qr <= n)) (PreH19 : (lo <= qr)) (PreH20 : (ql <= hi)) (PreH21 : ((0 : Int) <= t)) (PreH22 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH23 : ((0 : Int) <= (Z.rem t 60))) (PreH24 : ((Z.rem t 60) < 60)) (PreH25 : (PeriodsOK arr)) (PreH26 : (CellsShaped cells)) (PreH27 : (TreeOK cells arr v lo hi)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
  ** ((( &( "mt" ) )) # Int |-> (retval))
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
|--
  “ ((2 * v) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * v)) ”

noncomputable def query_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (lo) ((Z.quot (lo + hi) 2)) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))))) (PreH4 : (ql <= (Z.quot (lo + hi) 2))) (PreH5 : (qr > (Z.quot (lo + hi) 2))) (PreH6 : (ql > lo)) (PreH7 : (NodeFits v lo hi)) (PreH8 : (1 <= v)) (PreH9 : (v < 400020)) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : (n = ((@Zlength Int) (arr)))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (1 <= ql)) (PreH17 : (ql <= qr)) (PreH18 : (qr <= n)) (PreH19 : (lo <= qr)) (PreH20 : (ql <= hi)) (PreH21 : ((0 : Int) <= t)) (PreH22 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH23 : ((0 : Int) <= (Z.rem t 60))) (PreH24 : ((Z.rem t 60) < 60)) (PreH25 : (PeriodsOK arr)) (PreH26 : (CellsShaped cells)) (PreH27 : (TreeOK cells arr v lo hi)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
  ** ((( &( "mt" ) )) # Int |-> (retval))
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def query_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (lo) ((Z.quot (lo + hi) 2)) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))))) (PreH4 : (ql <= (Z.quot (lo + hi) 2))) (PreH5 : (qr > (Z.quot (lo + hi) 2))) (PreH6 : (ql > lo)) (PreH7 : (NodeFits v lo hi)) (PreH8 : (1 <= v)) (PreH9 : (v < 400020)) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : (n = ((@Zlength Int) (arr)))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (1 <= ql)) (PreH17 : (ql <= qr)) (PreH18 : (qr <= n)) (PreH19 : (lo <= qr)) (PreH20 : (ql <= hi)) (PreH21 : ((0 : Int) <= t)) (PreH22 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH23 : ((0 : Int) <= (Z.rem t 60))) (PreH24 : ((Z.rem t 60) < 60)) (PreH25 : (PeriodsOK arr)) (PreH26 : (CellsShaped cells)) (PreH27 : (TreeOK cells arr v lo hi)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
  ** ((( &( "mt" ) )) # Int |-> (retval))
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def query_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (lo) ((Z.quot (lo + hi) 2)) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))))) (PreH4 : (ql <= (Z.quot (lo + hi) 2))) (PreH5 : (qr > (Z.quot (lo + hi) 2))) (PreH6 : (ql > lo)) (PreH7 : (NodeFits v lo hi)) (PreH8 : (1 <= v)) (PreH9 : (v < 400020)) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : (n = ((@Zlength Int) (arr)))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (1 <= ql)) (PreH17 : (ql <= qr)) (PreH18 : (qr <= n)) (PreH19 : (lo <= qr)) (PreH20 : (ql <= hi)) (PreH21 : ((0 : Int) <= t)) (PreH22 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH23 : ((0 : Int) <= (Z.rem t 60))) (PreH24 : ((Z.rem t 60) < 60)) (PreH25 : (PeriodsOK arr)) (PreH26 : (CellsShaped cells)) (PreH27 : (TreeOK cells arr v lo hi)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
  ** ((( &( "mt" ) )) # Int |-> (retval))
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def query_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (lo) ((Z.quot (lo + hi) 2)) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))))) (PreH4 : (ql <= (Z.quot (lo + hi) 2))) (PreH5 : (qr > (Z.quot (lo + hi) 2))) (PreH6 : (hi > qr)) (PreH7 : (ql <= lo)) (PreH8 : (NodeFits v lo hi)) (PreH9 : (1 <= v)) (PreH10 : (v < 400020)) (PreH11 : (1 <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi <= n)) (PreH14 : (n = ((@Zlength Int) (arr)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (1 <= ql)) (PreH18 : (ql <= qr)) (PreH19 : (qr <= n)) (PreH20 : (lo <= qr)) (PreH21 : (ql <= hi)) (PreH22 : ((0 : Int) <= t)) (PreH23 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH24 : ((0 : Int) <= (Z.rem t 60))) (PreH25 : ((Z.rem t 60) < 60)) (PreH26 : (PeriodsOK arr)) (PreH27 : (CellsShaped cells)) (PreH28 : (TreeOK cells arr v lo hi)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
  ** ((( &( "mt" ) )) # Int |-> (retval))
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
|--
  “ (((Z.quot (lo + hi) 2) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot (lo + hi) 2) + 1)) ”

noncomputable def query_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (lo) ((Z.quot (lo + hi) 2)) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))))) (PreH4 : (ql <= (Z.quot (lo + hi) 2))) (PreH5 : (qr > (Z.quot (lo + hi) 2))) (PreH6 : (hi > qr)) (PreH7 : (ql <= lo)) (PreH8 : (NodeFits v lo hi)) (PreH9 : (1 <= v)) (PreH10 : (v < 400020)) (PreH11 : (1 <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi <= n)) (PreH14 : (n = ((@Zlength Int) (arr)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (1 <= ql)) (PreH18 : (ql <= qr)) (PreH19 : (qr <= n)) (PreH20 : (lo <= qr)) (PreH21 : (ql <= hi)) (PreH22 : ((0 : Int) <= t)) (PreH23 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH24 : ((0 : Int) <= (Z.rem t 60))) (PreH25 : ((Z.rem t 60) < 60)) (PreH26 : (PeriodsOK arr)) (PreH27 : (CellsShaped cells)) (PreH28 : (TreeOK cells arr v lo hi)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
  ** ((( &( "mt" ) )) # Int |-> (retval))
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
|--
  “ (((2 * v) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * v) + 1)) ”

noncomputable def query_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (lo) ((Z.quot (lo + hi) 2)) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))))) (PreH4 : (ql <= (Z.quot (lo + hi) 2))) (PreH5 : (qr > (Z.quot (lo + hi) 2))) (PreH6 : (hi > qr)) (PreH7 : (ql <= lo)) (PreH8 : (NodeFits v lo hi)) (PreH9 : (1 <= v)) (PreH10 : (v < 400020)) (PreH11 : (1 <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi <= n)) (PreH14 : (n = ((@Zlength Int) (arr)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (1 <= ql)) (PreH18 : (ql <= qr)) (PreH19 : (qr <= n)) (PreH20 : (lo <= qr)) (PreH21 : (ql <= hi)) (PreH22 : ((0 : Int) <= t)) (PreH23 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH24 : ((0 : Int) <= (Z.rem t 60))) (PreH25 : ((Z.rem t 60) < 60)) (PreH26 : (PeriodsOK arr)) (PreH27 : (CellsShaped cells)) (PreH28 : (TreeOK cells arr v lo hi)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
  ** ((( &( "mt" ) )) # Int |-> (retval))
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
|--
  “ ((2 * v) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * v)) ”

noncomputable def query_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (lo) ((Z.quot (lo + hi) 2)) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))))) (PreH4 : (ql <= (Z.quot (lo + hi) 2))) (PreH5 : (qr > (Z.quot (lo + hi) 2))) (PreH6 : (hi > qr)) (PreH7 : (ql <= lo)) (PreH8 : (NodeFits v lo hi)) (PreH9 : (1 <= v)) (PreH10 : (v < 400020)) (PreH11 : (1 <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi <= n)) (PreH14 : (n = ((@Zlength Int) (arr)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (1 <= ql)) (PreH18 : (ql <= qr)) (PreH19 : (qr <= n)) (PreH20 : (lo <= qr)) (PreH21 : (ql <= hi)) (PreH22 : ((0 : Int) <= t)) (PreH23 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH24 : ((0 : Int) <= (Z.rem t 60))) (PreH25 : ((Z.rem t 60) < 60)) (PreH26 : (PeriodsOK arr)) (PreH27 : (CellsShaped cells)) (PreH28 : (TreeOK cells arr v lo hi)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
  ** ((( &( "mt" ) )) # Int |-> (retval))
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def query_safety_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (lo) ((Z.quot (lo + hi) 2)) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))))) (PreH4 : (ql <= (Z.quot (lo + hi) 2))) (PreH5 : (qr > (Z.quot (lo + hi) 2))) (PreH6 : (hi > qr)) (PreH7 : (ql <= lo)) (PreH8 : (NodeFits v lo hi)) (PreH9 : (1 <= v)) (PreH10 : (v < 400020)) (PreH11 : (1 <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi <= n)) (PreH14 : (n = ((@Zlength Int) (arr)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (1 <= ql)) (PreH18 : (ql <= qr)) (PreH19 : (qr <= n)) (PreH20 : (lo <= qr)) (PreH21 : (ql <= hi)) (PreH22 : ((0 : Int) <= t)) (PreH23 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH24 : ((0 : Int) <= (Z.rem t 60))) (PreH25 : ((Z.rem t 60) < 60)) (PreH26 : (PeriodsOK arr)) (PreH27 : (CellsShaped cells)) (PreH28 : (TreeOK cells arr v lo hi)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
  ** ((( &( "mt" ) )) # Int |-> (retval))
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def query_safety_wit_41 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (lo) ((Z.quot (lo + hi) 2)) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))))) (PreH4 : (ql <= (Z.quot (lo + hi) 2))) (PreH5 : (qr > (Z.quot (lo + hi) 2))) (PreH6 : (hi > qr)) (PreH7 : (ql <= lo)) (PreH8 : (NodeFits v lo hi)) (PreH9 : (1 <= v)) (PreH10 : (v < 400020)) (PreH11 : (1 <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi <= n)) (PreH14 : (n = ((@Zlength Int) (arr)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (1 <= ql)) (PreH18 : (ql <= qr)) (PreH19 : (qr <= n)) (PreH20 : (lo <= qr)) (PreH21 : (ql <= hi)) (PreH22 : ((0 : Int) <= t)) (PreH23 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH24 : ((0 : Int) <= (Z.rem t 60))) (PreH25 : ((Z.rem t 60) < 60)) (PreH26 : (PeriodsOK arr)) (PreH27 : (CellsShaped cells)) (PreH28 : (TreeOK cells arr v lo hi)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
  ** ((( &( "mt" ) )) # Int |-> (retval))
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def query_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (NodeFits v lo hi)) (PreH2 : (hi <= n)) (PreH3 : (n = ((@Zlength Int) (arr)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= ql)) (PreH7 : (ql <= qr)) (PreH8 : (qr <= n)) (PreH9 : (lo <= qr)) (PreH10 : (ql <= hi)) (PreH11 : ((0 : Int) <= t)) (PreH12 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH13 : (PeriodsOK arr)) (PreH14 : (CellsShaped cells)) (PreH15 : (TreeOK cells arr v lo hi)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (NodeFits v lo hi) ” &&
  “ (1 <= v) ” &&
  “ (v < 400020) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= ql) ” &&
  “ (ql <= qr) ” &&
  “ (qr <= n) ” &&
  “ (lo <= qr) ” &&
  “ (ql <= hi) ” &&
  “ ((0 : Int) <= t) ” &&
  “ ((t + (2 * ((hi - lo) + 1))) <= 400000) ” &&
  “ ((0 : Int) <= (Z.rem t 60)) ” &&
  “ ((Z.rem t 60) < 60) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cells) ” &&
  “ (TreeOK cells arr v lo hi) ”
  &&  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (NodeFits v lo hi)) (PreH2 : (hi <= n)) (PreH3 : (n = ((@Zlength Int) (arr)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= ql)) (PreH7 : (ql <= qr)) (PreH8 : (qr <= n)) (PreH9 : (lo <= qr)) (PreH10 : (ql <= hi)) (PreH11 : ((0 : Int) <= t)) (PreH12 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH13 : (PeriodsOK arr)) (PreH14 : (CellsShaped cells)) (PreH15 : (TreeOK cells arr v lo hi)) ,
  TT && emp 
|--
  “ ((Z.rem t 60) < 60) ” &&
  “ ((0 : Int) <= (Z.rem t 60)) ” &&
  “ (lo <= hi) ” &&
  “ (1 <= lo) ” &&
  “ (v < 400020) ” &&
  “ (1 <= v) ”
  &&  emp
)

noncomputable def query_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (NodeFits v lo hi)) (PreH2 : (hi <= n)) (PreH3 : (n = ((@Zlength Int) (arr)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= ql)) (PreH7 : (ql <= qr)) (PreH8 : (qr <= n)) (PreH9 : (lo <= qr)) (PreH10 : (ql <= hi)) (PreH11 : ((0 : Int) <= t)) (PreH12 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH13 : (PeriodsOK arr)) (PreH14 : (CellsShaped cells)) (PreH15 : (TreeOK cells arr v lo hi)) ,
  ((Z.rem t 60) < 60)

noncomputable def query_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (NodeFits v lo hi)) (PreH2 : (hi <= n)) (PreH3 : (n = ((@Zlength Int) (arr)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= ql)) (PreH7 : (ql <= qr)) (PreH8 : (qr <= n)) (PreH9 : (lo <= qr)) (PreH10 : (ql <= hi)) (PreH11 : ((0 : Int) <= t)) (PreH12 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH13 : (PeriodsOK arr)) (PreH14 : (CellsShaped cells)) (PreH15 : (TreeOK cells arr v lo hi)) ,
  ((0 : Int) <= (Z.rem t 60))

noncomputable def query_entail_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (NodeFits v lo hi)) (PreH2 : (hi <= n)) (PreH3 : (n = ((@Zlength Int) (arr)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= ql)) (PreH7 : (ql <= qr)) (PreH8 : (qr <= n)) (PreH9 : (lo <= qr)) (PreH10 : (ql <= hi)) (PreH11 : ((0 : Int) <= t)) (PreH12 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH13 : (PeriodsOK arr)) (PreH14 : (CellsShaped cells)) (PreH15 : (TreeOK cells arr v lo hi)) ,
  (lo <= hi)

noncomputable def query_entail_wit_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (NodeFits v lo hi)) (PreH2 : (hi <= n)) (PreH3 : (n = ((@Zlength Int) (arr)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= ql)) (PreH7 : (ql <= qr)) (PreH8 : (qr <= n)) (PreH9 : (lo <= qr)) (PreH10 : (ql <= hi)) (PreH11 : ((0 : Int) <= t)) (PreH12 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH13 : (PeriodsOK arr)) (PreH14 : (CellsShaped cells)) (PreH15 : (TreeOK cells arr v lo hi)) ,
  (1 <= lo)

noncomputable def query_entail_wit_1_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (NodeFits v lo hi)) (PreH2 : (hi <= n)) (PreH3 : (n = ((@Zlength Int) (arr)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= ql)) (PreH7 : (ql <= qr)) (PreH8 : (qr <= n)) (PreH9 : (lo <= qr)) (PreH10 : (ql <= hi)) (PreH11 : ((0 : Int) <= t)) (PreH12 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH13 : (PeriodsOK arr)) (PreH14 : (CellsShaped cells)) (PreH15 : (TreeOK cells arr v lo hi)) ,
  (v < 400020)

noncomputable def query_entail_wit_1_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (NodeFits v lo hi)) (PreH2 : (hi <= n)) (PreH3 : (n = ((@Zlength Int) (arr)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= ql)) (PreH7 : (ql <= qr)) (PreH8 : (qr <= n)) (PreH9 : (lo <= qr)) (PreH10 : (ql <= hi)) (PreH11 : ((0 : Int) <= t)) (PreH12 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH13 : (PeriodsOK arr)) (PreH14 : (CellsShaped cells)) (PreH15 : (TreeOK cells arr v lo hi)) ,
  (1 <= v)

noncomputable def query_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (cross ((QuerySlice (arr) (((Z.quot (lo + hi) 2) + 1)) (hi) (ql) (qr))) (retval)))) (PreH2 : (retval <= retval_2)) (PreH3 : (retval_2 <= (retval + (2 * ((hi - ((Z.quot (lo + hi) 2) + 1)) + 1))))) (PreH4 : (retval = (cross ((QuerySlice (arr) (lo) ((Z.quot (lo + hi) 2)) (ql) (qr))) (t)))) (PreH5 : (t <= retval)) (PreH6 : (retval <= (t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))))) (PreH7 : (ql <= (Z.quot (lo + hi) 2))) (PreH8 : (qr > (Z.quot (lo + hi) 2))) (PreH9 : (ql > lo)) (PreH10 : (NodeFits v lo hi)) (PreH11 : (1 <= v)) (PreH12 : (v < 400020)) (PreH13 : (1 <= lo)) (PreH14 : (lo <= hi)) (PreH15 : (hi <= n)) (PreH16 : (n = ((@Zlength Int) (arr)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (1 <= ql)) (PreH20 : (ql <= qr)) (PreH21 : (qr <= n)) (PreH22 : (lo <= qr)) (PreH23 : (ql <= hi)) (PreH24 : ((0 : Int) <= t)) (PreH25 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH26 : ((0 : Int) <= (Z.rem t 60))) (PreH27 : ((Z.rem t 60) < 60)) (PreH28 : (PeriodsOK arr)) (PreH29 : (CellsShaped cells)) (PreH30 : (TreeOK cells arr v lo hi)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (retval_2 = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t))) ” &&
  “ (t <= retval_2) ” &&
  “ (retval_2 <= (t + (2 * ((hi - lo) + 1)))) ”
  &&  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (cross ((QuerySlice (arr) (((Z.quot (lo + hi) 2) + 1)) (hi) (ql) (qr))) (retval)))) (PreH2 : (retval <= retval_2)) (PreH3 : (retval_2 <= (retval + (2 * ((hi - ((Z.quot (lo + hi) 2) + 1)) + 1))))) (PreH4 : (retval = (cross ((QuerySlice (arr) (lo) ((Z.quot (lo + hi) 2)) (ql) (qr))) (t)))) (PreH5 : (t <= retval)) (PreH6 : (retval <= (t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))))) (PreH7 : (ql <= (Z.quot (lo + hi) 2))) (PreH8 : (qr > (Z.quot (lo + hi) 2))) (PreH9 : (ql > lo)) (PreH10 : (NodeFits v lo hi)) (PreH11 : (1 <= v)) (PreH12 : (v < 400020)) (PreH13 : (1 <= lo)) (PreH14 : (lo <= hi)) (PreH15 : (hi <= n)) (PreH16 : (n = ((@Zlength Int) (arr)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (1 <= ql)) (PreH20 : (ql <= qr)) (PreH21 : (qr <= n)) (PreH22 : (lo <= qr)) (PreH23 : (ql <= hi)) (PreH24 : ((0 : Int) <= t)) (PreH25 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH26 : ((0 : Int) <= (Z.rem t 60))) (PreH27 : ((Z.rem t 60) < 60)) (PreH28 : (PeriodsOK arr)) (PreH29 : (CellsShaped cells)) (PreH30 : (TreeOK cells arr v lo hi)) ,
  TT && emp 
|--
  “ ((cross ((QuerySlice (arr) (((Z.quot (lo + hi) 2) + 1)) (hi) (ql) (qr))) (retval)) <= (t + (2 * ((hi - lo) + 1)))) ” &&
  “ (t <= (cross ((QuerySlice (arr) (((Z.quot (lo + hi) 2) + 1)) (hi) (ql) (qr))) (retval))) ” &&
  “ ((cross ((QuerySlice (arr) (((Z.quot (lo + hi) 2) + 1)) (hi) (ql) (qr))) (retval)) = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t))) ”
  &&  emp
)

noncomputable def query_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (cross ((QuerySlice (arr) (((Z.quot (lo + hi) 2) + 1)) (hi) (ql) (qr))) (retval)))) (PreH2 : (retval <= retval_2)) (PreH3 : (retval_2 <= (retval + (2 * ((hi - ((Z.quot (lo + hi) 2) + 1)) + 1))))) (PreH4 : (retval = (cross ((QuerySlice (arr) (lo) ((Z.quot (lo + hi) 2)) (ql) (qr))) (t)))) (PreH5 : (t <= retval)) (PreH6 : (retval <= (t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))))) (PreH7 : (ql <= (Z.quot (lo + hi) 2))) (PreH8 : (qr > (Z.quot (lo + hi) 2))) (PreH9 : (ql > lo)) (PreH10 : (NodeFits v lo hi)) (PreH11 : (1 <= v)) (PreH12 : (v < 400020)) (PreH13 : (1 <= lo)) (PreH14 : (lo <= hi)) (PreH15 : (hi <= n)) (PreH16 : (n = ((@Zlength Int) (arr)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (1 <= ql)) (PreH20 : (ql <= qr)) (PreH21 : (qr <= n)) (PreH22 : (lo <= qr)) (PreH23 : (ql <= hi)) (PreH24 : ((0 : Int) <= t)) (PreH25 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH26 : ((0 : Int) <= (Z.rem t 60))) (PreH27 : ((Z.rem t 60) < 60)) (PreH28 : (PeriodsOK arr)) (PreH29 : (CellsShaped cells)) (PreH30 : (TreeOK cells arr v lo hi)) ,
  ((cross ((QuerySlice (arr) (((Z.quot (lo + hi) 2) + 1)) (hi) (ql) (qr))) (retval)) <= (t + (2 * ((hi - lo) + 1))))

noncomputable def query_return_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (cross ((QuerySlice (arr) (((Z.quot (lo + hi) 2) + 1)) (hi) (ql) (qr))) (retval)))) (PreH2 : (retval <= retval_2)) (PreH3 : (retval_2 <= (retval + (2 * ((hi - ((Z.quot (lo + hi) 2) + 1)) + 1))))) (PreH4 : (retval = (cross ((QuerySlice (arr) (lo) ((Z.quot (lo + hi) 2)) (ql) (qr))) (t)))) (PreH5 : (t <= retval)) (PreH6 : (retval <= (t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))))) (PreH7 : (ql <= (Z.quot (lo + hi) 2))) (PreH8 : (qr > (Z.quot (lo + hi) 2))) (PreH9 : (ql > lo)) (PreH10 : (NodeFits v lo hi)) (PreH11 : (1 <= v)) (PreH12 : (v < 400020)) (PreH13 : (1 <= lo)) (PreH14 : (lo <= hi)) (PreH15 : (hi <= n)) (PreH16 : (n = ((@Zlength Int) (arr)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (1 <= ql)) (PreH20 : (ql <= qr)) (PreH21 : (qr <= n)) (PreH22 : (lo <= qr)) (PreH23 : (ql <= hi)) (PreH24 : ((0 : Int) <= t)) (PreH25 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH26 : ((0 : Int) <= (Z.rem t 60))) (PreH27 : ((Z.rem t 60) < 60)) (PreH28 : (PeriodsOK arr)) (PreH29 : (CellsShaped cells)) (PreH30 : (TreeOK cells arr v lo hi)) ,
  (t <= (cross ((QuerySlice (arr) (((Z.quot (lo + hi) 2) + 1)) (hi) (ql) (qr))) (retval)))

noncomputable def query_return_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (cross ((QuerySlice (arr) (((Z.quot (lo + hi) 2) + 1)) (hi) (ql) (qr))) (retval)))) (PreH2 : (retval <= retval_2)) (PreH3 : (retval_2 <= (retval + (2 * ((hi - ((Z.quot (lo + hi) 2) + 1)) + 1))))) (PreH4 : (retval = (cross ((QuerySlice (arr) (lo) ((Z.quot (lo + hi) 2)) (ql) (qr))) (t)))) (PreH5 : (t <= retval)) (PreH6 : (retval <= (t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))))) (PreH7 : (ql <= (Z.quot (lo + hi) 2))) (PreH8 : (qr > (Z.quot (lo + hi) 2))) (PreH9 : (ql > lo)) (PreH10 : (NodeFits v lo hi)) (PreH11 : (1 <= v)) (PreH12 : (v < 400020)) (PreH13 : (1 <= lo)) (PreH14 : (lo <= hi)) (PreH15 : (hi <= n)) (PreH16 : (n = ((@Zlength Int) (arr)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (1 <= ql)) (PreH20 : (ql <= qr)) (PreH21 : (qr <= n)) (PreH22 : (lo <= qr)) (PreH23 : (ql <= hi)) (PreH24 : ((0 : Int) <= t)) (PreH25 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH26 : ((0 : Int) <= (Z.rem t 60))) (PreH27 : ((Z.rem t 60) < 60)) (PreH28 : (PeriodsOK arr)) (PreH29 : (CellsShaped cells)) (PreH30 : (TreeOK cells arr v lo hi)) ,
  ((cross ((QuerySlice (arr) (((Z.quot (lo + hi) 2) + 1)) (hi) (ql) (qr))) (retval)) = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t)))

noncomputable def query_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (cross ((QuerySlice (arr) (((Z.quot (lo + hi) 2) + 1)) (hi) (ql) (qr))) (retval)))) (PreH2 : (retval <= retval_2)) (PreH3 : (retval_2 <= (retval + (2 * ((hi - ((Z.quot (lo + hi) 2) + 1)) + 1))))) (PreH4 : (retval = (cross ((QuerySlice (arr) (lo) ((Z.quot (lo + hi) 2)) (ql) (qr))) (t)))) (PreH5 : (t <= retval)) (PreH6 : (retval <= (t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))))) (PreH7 : (ql <= (Z.quot (lo + hi) 2))) (PreH8 : (qr > (Z.quot (lo + hi) 2))) (PreH9 : (hi > qr)) (PreH10 : (ql <= lo)) (PreH11 : (NodeFits v lo hi)) (PreH12 : (1 <= v)) (PreH13 : (v < 400020)) (PreH14 : (1 <= lo)) (PreH15 : (lo <= hi)) (PreH16 : (hi <= n)) (PreH17 : (n = ((@Zlength Int) (arr)))) (PreH18 : (1 <= n)) (PreH19 : (n <= 100000)) (PreH20 : (1 <= ql)) (PreH21 : (ql <= qr)) (PreH22 : (qr <= n)) (PreH23 : (lo <= qr)) (PreH24 : (ql <= hi)) (PreH25 : ((0 : Int) <= t)) (PreH26 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH27 : ((0 : Int) <= (Z.rem t 60))) (PreH28 : ((Z.rem t 60) < 60)) (PreH29 : (PeriodsOK arr)) (PreH30 : (CellsShaped cells)) (PreH31 : (TreeOK cells arr v lo hi)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (retval_2 = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t))) ” &&
  “ (t <= retval_2) ” &&
  “ (retval_2 <= (t + (2 * ((hi - lo) + 1)))) ”
  &&  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (cross ((QuerySlice (arr) (((Z.quot (lo + hi) 2) + 1)) (hi) (ql) (qr))) (retval)))) (PreH2 : (retval <= retval_2)) (PreH3 : (retval_2 <= (retval + (2 * ((hi - ((Z.quot (lo + hi) 2) + 1)) + 1))))) (PreH4 : (retval = (cross ((QuerySlice (arr) (lo) ((Z.quot (lo + hi) 2)) (ql) (qr))) (t)))) (PreH5 : (t <= retval)) (PreH6 : (retval <= (t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))))) (PreH7 : (ql <= (Z.quot (lo + hi) 2))) (PreH8 : (qr > (Z.quot (lo + hi) 2))) (PreH9 : (hi > qr)) (PreH10 : (ql <= lo)) (PreH11 : (NodeFits v lo hi)) (PreH12 : (1 <= v)) (PreH13 : (v < 400020)) (PreH14 : (1 <= lo)) (PreH15 : (lo <= hi)) (PreH16 : (hi <= n)) (PreH17 : (n = ((@Zlength Int) (arr)))) (PreH18 : (1 <= n)) (PreH19 : (n <= 100000)) (PreH20 : (1 <= ql)) (PreH21 : (ql <= qr)) (PreH22 : (qr <= n)) (PreH23 : (lo <= qr)) (PreH24 : (ql <= hi)) (PreH25 : ((0 : Int) <= t)) (PreH26 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH27 : ((0 : Int) <= (Z.rem t 60))) (PreH28 : ((Z.rem t 60) < 60)) (PreH29 : (PeriodsOK arr)) (PreH30 : (CellsShaped cells)) (PreH31 : (TreeOK cells arr v lo hi)) ,
  TT && emp 
|--
  “ ((cross ((QuerySlice (arr) (((Z.quot (lo + hi) 2) + 1)) (hi) (ql) (qr))) (retval)) <= (t + (2 * ((hi - lo) + 1)))) ” &&
  “ (t <= (cross ((QuerySlice (arr) (((Z.quot (lo + hi) 2) + 1)) (hi) (ql) (qr))) (retval))) ” &&
  “ ((cross ((QuerySlice (arr) (((Z.quot (lo + hi) 2) + 1)) (hi) (ql) (qr))) (retval)) = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t))) ”
  &&  emp
)

noncomputable def query_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (cross ((QuerySlice (arr) (((Z.quot (lo + hi) 2) + 1)) (hi) (ql) (qr))) (retval)))) (PreH2 : (retval <= retval_2)) (PreH3 : (retval_2 <= (retval + (2 * ((hi - ((Z.quot (lo + hi) 2) + 1)) + 1))))) (PreH4 : (retval = (cross ((QuerySlice (arr) (lo) ((Z.quot (lo + hi) 2)) (ql) (qr))) (t)))) (PreH5 : (t <= retval)) (PreH6 : (retval <= (t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))))) (PreH7 : (ql <= (Z.quot (lo + hi) 2))) (PreH8 : (qr > (Z.quot (lo + hi) 2))) (PreH9 : (hi > qr)) (PreH10 : (ql <= lo)) (PreH11 : (NodeFits v lo hi)) (PreH12 : (1 <= v)) (PreH13 : (v < 400020)) (PreH14 : (1 <= lo)) (PreH15 : (lo <= hi)) (PreH16 : (hi <= n)) (PreH17 : (n = ((@Zlength Int) (arr)))) (PreH18 : (1 <= n)) (PreH19 : (n <= 100000)) (PreH20 : (1 <= ql)) (PreH21 : (ql <= qr)) (PreH22 : (qr <= n)) (PreH23 : (lo <= qr)) (PreH24 : (ql <= hi)) (PreH25 : ((0 : Int) <= t)) (PreH26 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH27 : ((0 : Int) <= (Z.rem t 60))) (PreH28 : ((Z.rem t 60) < 60)) (PreH29 : (PeriodsOK arr)) (PreH30 : (CellsShaped cells)) (PreH31 : (TreeOK cells arr v lo hi)) ,
  ((cross ((QuerySlice (arr) (((Z.quot (lo + hi) 2) + 1)) (hi) (ql) (qr))) (retval)) <= (t + (2 * ((hi - lo) + 1))))

noncomputable def query_return_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (cross ((QuerySlice (arr) (((Z.quot (lo + hi) 2) + 1)) (hi) (ql) (qr))) (retval)))) (PreH2 : (retval <= retval_2)) (PreH3 : (retval_2 <= (retval + (2 * ((hi - ((Z.quot (lo + hi) 2) + 1)) + 1))))) (PreH4 : (retval = (cross ((QuerySlice (arr) (lo) ((Z.quot (lo + hi) 2)) (ql) (qr))) (t)))) (PreH5 : (t <= retval)) (PreH6 : (retval <= (t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))))) (PreH7 : (ql <= (Z.quot (lo + hi) 2))) (PreH8 : (qr > (Z.quot (lo + hi) 2))) (PreH9 : (hi > qr)) (PreH10 : (ql <= lo)) (PreH11 : (NodeFits v lo hi)) (PreH12 : (1 <= v)) (PreH13 : (v < 400020)) (PreH14 : (1 <= lo)) (PreH15 : (lo <= hi)) (PreH16 : (hi <= n)) (PreH17 : (n = ((@Zlength Int) (arr)))) (PreH18 : (1 <= n)) (PreH19 : (n <= 100000)) (PreH20 : (1 <= ql)) (PreH21 : (ql <= qr)) (PreH22 : (qr <= n)) (PreH23 : (lo <= qr)) (PreH24 : (ql <= hi)) (PreH25 : ((0 : Int) <= t)) (PreH26 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH27 : ((0 : Int) <= (Z.rem t 60))) (PreH28 : ((Z.rem t 60) < 60)) (PreH29 : (PeriodsOK arr)) (PreH30 : (CellsShaped cells)) (PreH31 : (TreeOK cells arr v lo hi)) ,
  (t <= (cross ((QuerySlice (arr) (((Z.quot (lo + hi) 2) + 1)) (hi) (ql) (qr))) (retval)))

noncomputable def query_return_wit_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (cross ((QuerySlice (arr) (((Z.quot (lo + hi) 2) + 1)) (hi) (ql) (qr))) (retval)))) (PreH2 : (retval <= retval_2)) (PreH3 : (retval_2 <= (retval + (2 * ((hi - ((Z.quot (lo + hi) 2) + 1)) + 1))))) (PreH4 : (retval = (cross ((QuerySlice (arr) (lo) ((Z.quot (lo + hi) 2)) (ql) (qr))) (t)))) (PreH5 : (t <= retval)) (PreH6 : (retval <= (t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))))) (PreH7 : (ql <= (Z.quot (lo + hi) 2))) (PreH8 : (qr > (Z.quot (lo + hi) 2))) (PreH9 : (hi > qr)) (PreH10 : (ql <= lo)) (PreH11 : (NodeFits v lo hi)) (PreH12 : (1 <= v)) (PreH13 : (v < 400020)) (PreH14 : (1 <= lo)) (PreH15 : (lo <= hi)) (PreH16 : (hi <= n)) (PreH17 : (n = ((@Zlength Int) (arr)))) (PreH18 : (1 <= n)) (PreH19 : (n <= 100000)) (PreH20 : (1 <= ql)) (PreH21 : (ql <= qr)) (PreH22 : (qr <= n)) (PreH23 : (lo <= qr)) (PreH24 : (ql <= hi)) (PreH25 : ((0 : Int) <= t)) (PreH26 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH27 : ((0 : Int) <= (Z.rem t 60))) (PreH28 : ((Z.rem t 60) < 60)) (PreH29 : (PeriodsOK arr)) (PreH30 : (CellsShaped cells)) (PreH31 : (TreeOK cells arr v lo hi)) ,
  ((cross ((QuerySlice (arr) (((Z.quot (lo + hi) 2) + 1)) (hi) (ql) (qr))) (retval)) = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t)))

noncomputable def query_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (((Z.quot (lo + hi) 2) + 1)) (hi) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * ((hi - ((Z.quot (lo + hi) 2) + 1)) + 1))))) (PreH4 : (ql > (Z.quot (lo + hi) 2))) (PreH5 : (qr > (Z.quot (lo + hi) 2))) (PreH6 : (ql > lo)) (PreH7 : (NodeFits v lo hi)) (PreH8 : (1 <= v)) (PreH9 : (v < 400020)) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : (n = ((@Zlength Int) (arr)))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (1 <= ql)) (PreH17 : (ql <= qr)) (PreH18 : (qr <= n)) (PreH19 : (lo <= qr)) (PreH20 : (ql <= hi)) (PreH21 : ((0 : Int) <= t)) (PreH22 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH23 : ((0 : Int) <= (Z.rem t 60))) (PreH24 : ((Z.rem t 60) < 60)) (PreH25 : (PeriodsOK arr)) (PreH26 : (CellsShaped cells)) (PreH27 : (TreeOK cells arr v lo hi)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (retval = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t))) ” &&
  “ (t <= retval) ” &&
  “ (retval <= (t + (2 * ((hi - lo) + 1)))) ”
  &&  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (((Z.quot (lo + hi) 2) + 1)) (hi) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * ((hi - ((Z.quot (lo + hi) 2) + 1)) + 1))))) (PreH4 : (ql > (Z.quot (lo + hi) 2))) (PreH5 : (qr > (Z.quot (lo + hi) 2))) (PreH6 : (ql > lo)) (PreH7 : (NodeFits v lo hi)) (PreH8 : (1 <= v)) (PreH9 : (v < 400020)) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : (n = ((@Zlength Int) (arr)))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (1 <= ql)) (PreH17 : (ql <= qr)) (PreH18 : (qr <= n)) (PreH19 : (lo <= qr)) (PreH20 : (ql <= hi)) (PreH21 : ((0 : Int) <= t)) (PreH22 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH23 : ((0 : Int) <= (Z.rem t 60))) (PreH24 : ((Z.rem t 60) < 60)) (PreH25 : (PeriodsOK arr)) (PreH26 : (CellsShaped cells)) (PreH27 : (TreeOK cells arr v lo hi)) ,
  TT && emp 
|--
  “ (retval <= (t + (2 * ((hi - lo) + 1)))) ” &&
  “ (retval = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t))) ”
  &&  emp
)

noncomputable def query_return_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (((Z.quot (lo + hi) 2) + 1)) (hi) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * ((hi - ((Z.quot (lo + hi) 2) + 1)) + 1))))) (PreH4 : (ql > (Z.quot (lo + hi) 2))) (PreH5 : (qr > (Z.quot (lo + hi) 2))) (PreH6 : (ql > lo)) (PreH7 : (NodeFits v lo hi)) (PreH8 : (1 <= v)) (PreH9 : (v < 400020)) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : (n = ((@Zlength Int) (arr)))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (1 <= ql)) (PreH17 : (ql <= qr)) (PreH18 : (qr <= n)) (PreH19 : (lo <= qr)) (PreH20 : (ql <= hi)) (PreH21 : ((0 : Int) <= t)) (PreH22 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH23 : ((0 : Int) <= (Z.rem t 60))) (PreH24 : ((Z.rem t 60) < 60)) (PreH25 : (PeriodsOK arr)) (PreH26 : (CellsShaped cells)) (PreH27 : (TreeOK cells arr v lo hi)) ,
  (retval <= (t + (2 * ((hi - lo) + 1))))

noncomputable def query_return_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (((Z.quot (lo + hi) 2) + 1)) (hi) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * ((hi - ((Z.quot (lo + hi) 2) + 1)) + 1))))) (PreH4 : (ql > (Z.quot (lo + hi) 2))) (PreH5 : (qr > (Z.quot (lo + hi) 2))) (PreH6 : (ql > lo)) (PreH7 : (NodeFits v lo hi)) (PreH8 : (1 <= v)) (PreH9 : (v < 400020)) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : (n = ((@Zlength Int) (arr)))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (1 <= ql)) (PreH17 : (ql <= qr)) (PreH18 : (qr <= n)) (PreH19 : (lo <= qr)) (PreH20 : (ql <= hi)) (PreH21 : ((0 : Int) <= t)) (PreH22 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH23 : ((0 : Int) <= (Z.rem t 60))) (PreH24 : ((Z.rem t 60) < 60)) (PreH25 : (PeriodsOK arr)) (PreH26 : (CellsShaped cells)) (PreH27 : (TreeOK cells arr v lo hi)) ,
  (retval = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t)))

noncomputable def query_return_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (((Z.quot (lo + hi) 2) + 1)) (hi) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * ((hi - ((Z.quot (lo + hi) 2) + 1)) + 1))))) (PreH4 : (ql > (Z.quot (lo + hi) 2))) (PreH5 : (qr > (Z.quot (lo + hi) 2))) (PreH6 : (hi > qr)) (PreH7 : (ql <= lo)) (PreH8 : (NodeFits v lo hi)) (PreH9 : (1 <= v)) (PreH10 : (v < 400020)) (PreH11 : (1 <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi <= n)) (PreH14 : (n = ((@Zlength Int) (arr)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (1 <= ql)) (PreH18 : (ql <= qr)) (PreH19 : (qr <= n)) (PreH20 : (lo <= qr)) (PreH21 : (ql <= hi)) (PreH22 : ((0 : Int) <= t)) (PreH23 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH24 : ((0 : Int) <= (Z.rem t 60))) (PreH25 : ((Z.rem t 60) < 60)) (PreH26 : (PeriodsOK arr)) (PreH27 : (CellsShaped cells)) (PreH28 : (TreeOK cells arr v lo hi)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (retval = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t))) ” &&
  “ (t <= retval) ” &&
  “ (retval <= (t + (2 * ((hi - lo) + 1)))) ”
  &&  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (((Z.quot (lo + hi) 2) + 1)) (hi) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * ((hi - ((Z.quot (lo + hi) 2) + 1)) + 1))))) (PreH4 : (ql > (Z.quot (lo + hi) 2))) (PreH5 : (qr > (Z.quot (lo + hi) 2))) (PreH6 : (hi > qr)) (PreH7 : (ql <= lo)) (PreH8 : (NodeFits v lo hi)) (PreH9 : (1 <= v)) (PreH10 : (v < 400020)) (PreH11 : (1 <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi <= n)) (PreH14 : (n = ((@Zlength Int) (arr)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (1 <= ql)) (PreH18 : (ql <= qr)) (PreH19 : (qr <= n)) (PreH20 : (lo <= qr)) (PreH21 : (ql <= hi)) (PreH22 : ((0 : Int) <= t)) (PreH23 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH24 : ((0 : Int) <= (Z.rem t 60))) (PreH25 : ((Z.rem t 60) < 60)) (PreH26 : (PeriodsOK arr)) (PreH27 : (CellsShaped cells)) (PreH28 : (TreeOK cells arr v lo hi)) ,
  TT && emp 
|--
  “ (retval <= (t + (2 * ((hi - lo) + 1)))) ” &&
  “ (retval = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t))) ”
  &&  emp
)

noncomputable def query_return_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (((Z.quot (lo + hi) 2) + 1)) (hi) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * ((hi - ((Z.quot (lo + hi) 2) + 1)) + 1))))) (PreH4 : (ql > (Z.quot (lo + hi) 2))) (PreH5 : (qr > (Z.quot (lo + hi) 2))) (PreH6 : (hi > qr)) (PreH7 : (ql <= lo)) (PreH8 : (NodeFits v lo hi)) (PreH9 : (1 <= v)) (PreH10 : (v < 400020)) (PreH11 : (1 <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi <= n)) (PreH14 : (n = ((@Zlength Int) (arr)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (1 <= ql)) (PreH18 : (ql <= qr)) (PreH19 : (qr <= n)) (PreH20 : (lo <= qr)) (PreH21 : (ql <= hi)) (PreH22 : ((0 : Int) <= t)) (PreH23 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH24 : ((0 : Int) <= (Z.rem t 60))) (PreH25 : ((Z.rem t 60) < 60)) (PreH26 : (PeriodsOK arr)) (PreH27 : (CellsShaped cells)) (PreH28 : (TreeOK cells arr v lo hi)) ,
  (retval <= (t + (2 * ((hi - lo) + 1))))

noncomputable def query_return_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (((Z.quot (lo + hi) 2) + 1)) (hi) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * ((hi - ((Z.quot (lo + hi) 2) + 1)) + 1))))) (PreH4 : (ql > (Z.quot (lo + hi) 2))) (PreH5 : (qr > (Z.quot (lo + hi) 2))) (PreH6 : (hi > qr)) (PreH7 : (ql <= lo)) (PreH8 : (NodeFits v lo hi)) (PreH9 : (1 <= v)) (PreH10 : (v < 400020)) (PreH11 : (1 <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi <= n)) (PreH14 : (n = ((@Zlength Int) (arr)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (1 <= ql)) (PreH18 : (ql <= qr)) (PreH19 : (qr <= n)) (PreH20 : (lo <= qr)) (PreH21 : (ql <= hi)) (PreH22 : ((0 : Int) <= t)) (PreH23 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH24 : ((0 : Int) <= (Z.rem t 60))) (PreH25 : ((Z.rem t 60) < 60)) (PreH26 : (PeriodsOK arr)) (PreH27 : (CellsShaped cells)) (PreH28 : (TreeOK cells arr v lo hi)) ,
  (retval = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t)))

noncomputable def query_return_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (lo) ((Z.quot (lo + hi) 2)) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))))) (PreH4 : (qr <= (Z.quot (lo + hi) 2))) (PreH5 : (ql > lo)) (PreH6 : (NodeFits v lo hi)) (PreH7 : (1 <= v)) (PreH8 : (v < 400020)) (PreH9 : (1 <= lo)) (PreH10 : (lo <= hi)) (PreH11 : (hi <= n)) (PreH12 : (n = ((@Zlength Int) (arr)))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100000)) (PreH15 : (1 <= ql)) (PreH16 : (ql <= qr)) (PreH17 : (qr <= n)) (PreH18 : (lo <= qr)) (PreH19 : (ql <= hi)) (PreH20 : ((0 : Int) <= t)) (PreH21 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH22 : ((0 : Int) <= (Z.rem t 60))) (PreH23 : ((Z.rem t 60) < 60)) (PreH24 : (PeriodsOK arr)) (PreH25 : (CellsShaped cells)) (PreH26 : (TreeOK cells arr v lo hi)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (retval = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t))) ” &&
  “ (t <= retval) ” &&
  “ (retval <= (t + (2 * ((hi - lo) + 1)))) ”
  &&  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (lo) ((Z.quot (lo + hi) 2)) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))))) (PreH4 : (qr <= (Z.quot (lo + hi) 2))) (PreH5 : (ql > lo)) (PreH6 : (NodeFits v lo hi)) (PreH7 : (1 <= v)) (PreH8 : (v < 400020)) (PreH9 : (1 <= lo)) (PreH10 : (lo <= hi)) (PreH11 : (hi <= n)) (PreH12 : (n = ((@Zlength Int) (arr)))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100000)) (PreH15 : (1 <= ql)) (PreH16 : (ql <= qr)) (PreH17 : (qr <= n)) (PreH18 : (lo <= qr)) (PreH19 : (ql <= hi)) (PreH20 : ((0 : Int) <= t)) (PreH21 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH22 : ((0 : Int) <= (Z.rem t 60))) (PreH23 : ((Z.rem t 60) < 60)) (PreH24 : (PeriodsOK arr)) (PreH25 : (CellsShaped cells)) (PreH26 : (TreeOK cells arr v lo hi)) ,
  TT && emp 
|--
  “ (retval <= (t + (2 * ((hi - lo) + 1)))) ” &&
  “ (retval = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t))) ”
  &&  emp
)

noncomputable def query_return_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (lo) ((Z.quot (lo + hi) 2)) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))))) (PreH4 : (qr <= (Z.quot (lo + hi) 2))) (PreH5 : (ql > lo)) (PreH6 : (NodeFits v lo hi)) (PreH7 : (1 <= v)) (PreH8 : (v < 400020)) (PreH9 : (1 <= lo)) (PreH10 : (lo <= hi)) (PreH11 : (hi <= n)) (PreH12 : (n = ((@Zlength Int) (arr)))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100000)) (PreH15 : (1 <= ql)) (PreH16 : (ql <= qr)) (PreH17 : (qr <= n)) (PreH18 : (lo <= qr)) (PreH19 : (ql <= hi)) (PreH20 : ((0 : Int) <= t)) (PreH21 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH22 : ((0 : Int) <= (Z.rem t 60))) (PreH23 : ((Z.rem t 60) < 60)) (PreH24 : (PeriodsOK arr)) (PreH25 : (CellsShaped cells)) (PreH26 : (TreeOK cells arr v lo hi)) ,
  (retval <= (t + (2 * ((hi - lo) + 1))))

noncomputable def query_return_wit_5_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (lo) ((Z.quot (lo + hi) 2)) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))))) (PreH4 : (qr <= (Z.quot (lo + hi) 2))) (PreH5 : (ql > lo)) (PreH6 : (NodeFits v lo hi)) (PreH7 : (1 <= v)) (PreH8 : (v < 400020)) (PreH9 : (1 <= lo)) (PreH10 : (lo <= hi)) (PreH11 : (hi <= n)) (PreH12 : (n = ((@Zlength Int) (arr)))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100000)) (PreH15 : (1 <= ql)) (PreH16 : (ql <= qr)) (PreH17 : (qr <= n)) (PreH18 : (lo <= qr)) (PreH19 : (ql <= hi)) (PreH20 : ((0 : Int) <= t)) (PreH21 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH22 : ((0 : Int) <= (Z.rem t 60))) (PreH23 : ((Z.rem t 60) < 60)) (PreH24 : (PeriodsOK arr)) (PreH25 : (CellsShaped cells)) (PreH26 : (TreeOK cells arr v lo hi)) ,
  (retval = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t)))

noncomputable def query_return_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (lo) ((Z.quot (lo + hi) 2)) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))))) (PreH4 : (qr <= (Z.quot (lo + hi) 2))) (PreH5 : (hi > qr)) (PreH6 : (ql <= lo)) (PreH7 : (NodeFits v lo hi)) (PreH8 : (1 <= v)) (PreH9 : (v < 400020)) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : (n = ((@Zlength Int) (arr)))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (1 <= ql)) (PreH17 : (ql <= qr)) (PreH18 : (qr <= n)) (PreH19 : (lo <= qr)) (PreH20 : (ql <= hi)) (PreH21 : ((0 : Int) <= t)) (PreH22 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH23 : ((0 : Int) <= (Z.rem t 60))) (PreH24 : ((Z.rem t 60) < 60)) (PreH25 : (PeriodsOK arr)) (PreH26 : (CellsShaped cells)) (PreH27 : (TreeOK cells arr v lo hi)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (retval = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t))) ” &&
  “ (t <= retval) ” &&
  “ (retval <= (t + (2 * ((hi - lo) + 1)))) ”
  &&  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (lo) ((Z.quot (lo + hi) 2)) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))))) (PreH4 : (qr <= (Z.quot (lo + hi) 2))) (PreH5 : (hi > qr)) (PreH6 : (ql <= lo)) (PreH7 : (NodeFits v lo hi)) (PreH8 : (1 <= v)) (PreH9 : (v < 400020)) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : (n = ((@Zlength Int) (arr)))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (1 <= ql)) (PreH17 : (ql <= qr)) (PreH18 : (qr <= n)) (PreH19 : (lo <= qr)) (PreH20 : (ql <= hi)) (PreH21 : ((0 : Int) <= t)) (PreH22 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH23 : ((0 : Int) <= (Z.rem t 60))) (PreH24 : ((Z.rem t 60) < 60)) (PreH25 : (PeriodsOK arr)) (PreH26 : (CellsShaped cells)) (PreH27 : (TreeOK cells arr v lo hi)) ,
  TT && emp 
|--
  “ (retval <= (t + (2 * ((hi - lo) + 1)))) ” &&
  “ (retval = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t))) ”
  &&  emp
)

noncomputable def query_return_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (lo) ((Z.quot (lo + hi) 2)) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))))) (PreH4 : (qr <= (Z.quot (lo + hi) 2))) (PreH5 : (hi > qr)) (PreH6 : (ql <= lo)) (PreH7 : (NodeFits v lo hi)) (PreH8 : (1 <= v)) (PreH9 : (v < 400020)) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : (n = ((@Zlength Int) (arr)))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (1 <= ql)) (PreH17 : (ql <= qr)) (PreH18 : (qr <= n)) (PreH19 : (lo <= qr)) (PreH20 : (ql <= hi)) (PreH21 : ((0 : Int) <= t)) (PreH22 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH23 : ((0 : Int) <= (Z.rem t 60))) (PreH24 : ((Z.rem t 60) < 60)) (PreH25 : (PeriodsOK arr)) (PreH26 : (CellsShaped cells)) (PreH27 : (TreeOK cells arr v lo hi)) ,
  (retval <= (t + (2 * ((hi - lo) + 1))))

noncomputable def query_return_wit_6_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (lo) ((Z.quot (lo + hi) 2)) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))))) (PreH4 : (qr <= (Z.quot (lo + hi) 2))) (PreH5 : (hi > qr)) (PreH6 : (ql <= lo)) (PreH7 : (NodeFits v lo hi)) (PreH8 : (1 <= v)) (PreH9 : (v < 400020)) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : (n = ((@Zlength Int) (arr)))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (1 <= ql)) (PreH17 : (ql <= qr)) (PreH18 : (qr <= n)) (PreH19 : (lo <= qr)) (PreH20 : (ql <= hi)) (PreH21 : ((0 : Int) <= t)) (PreH22 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH23 : ((0 : Int) <= (Z.rem t 60))) (PreH24 : ((Z.rem t 60) < 60)) (PreH25 : (PeriodsOK arr)) (PreH26 : (CellsShaped cells)) (PreH27 : (TreeOK cells arr v lo hi)) ,
  (retval = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t)))

noncomputable def query_return_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (hi <= qr)) (PreH2 : (ql <= lo)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Int) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= ql)) (PreH13 : (ql <= qr)) (PreH14 : (qr <= n)) (PreH15 : (lo <= qr)) (PreH16 : (ql <= hi)) (PreH17 : ((0 : Int) <= t)) (PreH18 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH19 : ((0 : Int) <= (Z.rem t 60))) (PreH20 : ((Z.rem t 60) < 60)) (PreH21 : (PeriodsOK arr)) (PreH22 : (CellsShaped cells)) (PreH23 : (TreeOK cells arr v lo hi)) ,
  (intArray2.mixed_full ( &( "seg" ) ) 400020 60 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) ((Z.rem t 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth v cells __default)) ((Z.rem t 60)))))) ((Znth v cells __default)))) (cells)))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
|--
  “ ((t + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth v cells __default)) ((Z.rem t 60)))) = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t))) ” &&
  “ (t <= (t + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth v cells __default)) ((Z.rem t 60))))) ” &&
  “ ((t + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth v cells __default)) ((Z.rem t 60)))) <= (t + (2 * ((hi - lo) + 1)))) ”
  &&  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (hi <= qr)) (PreH2 : (ql <= lo)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Int) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= ql)) (PreH13 : (ql <= qr)) (PreH14 : (qr <= n)) (PreH15 : (lo <= qr)) (PreH16 : (ql <= hi)) (PreH17 : ((0 : Int) <= t)) (PreH18 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH19 : ((0 : Int) <= (Z.rem t 60))) (PreH20 : ((Z.rem t 60) < 60)) (PreH21 : (PeriodsOK arr)) (PreH22 : (CellsShaped cells)) (PreH23 : (TreeOK cells arr v lo hi)) ,
  (intArray2.mixed_full ( &( "seg" ) ) 400020 60 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) ((Z.rem t 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth v cells __default)) ((Z.rem t 60)))))) ((Znth v cells __default)))) (cells)))
|--
  “ ((t + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth v cells __default)) ((Z.rem t 60)))) <= (t + (2 * ((hi - lo) + 1)))) ” &&
  “ (t <= (t + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth v cells __default)) ((Z.rem t 60))))) ” &&
  “ ((t + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth v cells __default)) ((Z.rem t 60)))) = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t))) ”
  &&  (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
)

noncomputable def query_return_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (hi <= qr)) (PreH2 : (ql <= lo)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Int) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= ql)) (PreH13 : (ql <= qr)) (PreH14 : (qr <= n)) (PreH15 : (lo <= qr)) (PreH16 : (ql <= hi)) (PreH17 : ((0 : Int) <= t)) (PreH18 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH19 : ((0 : Int) <= (Z.rem t 60))) (PreH20 : ((Z.rem t 60) < 60)) (PreH21 : (PeriodsOK arr)) (PreH22 : (CellsShaped cells)) (PreH23 : (TreeOK cells arr v lo hi)) ,
  (intArray2.mixed_full ( &( "seg" ) ) 400020 60 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) ((Z.rem t 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth v cells __default)) ((Z.rem t 60)))))) ((Znth v cells __default)))) (cells)))
|--
  “ ((t + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth v cells __default)) ((Z.rem t 60)))) <= (t + (2 * ((hi - lo) + 1)))) ”

noncomputable def query_return_wit_7_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (hi <= qr)) (PreH2 : (ql <= lo)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Int) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= ql)) (PreH13 : (ql <= qr)) (PreH14 : (qr <= n)) (PreH15 : (lo <= qr)) (PreH16 : (ql <= hi)) (PreH17 : ((0 : Int) <= t)) (PreH18 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH19 : ((0 : Int) <= (Z.rem t 60))) (PreH20 : ((Z.rem t 60) < 60)) (PreH21 : (PeriodsOK arr)) (PreH22 : (CellsShaped cells)) (PreH23 : (TreeOK cells arr v lo hi)) ,
  (intArray2.mixed_full ( &( "seg" ) ) 400020 60 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) ((Z.rem t 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth v cells __default)) ((Z.rem t 60)))))) ((Znth v cells __default)))) (cells)))
|--
  “ (t <= (t + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth v cells __default)) ((Z.rem t 60))))) ”

noncomputable def query_return_wit_7_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (hi <= qr)) (PreH2 : (ql <= lo)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Int) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= ql)) (PreH13 : (ql <= qr)) (PreH14 : (qr <= n)) (PreH15 : (lo <= qr)) (PreH16 : (ql <= hi)) (PreH17 : ((0 : Int) <= t)) (PreH18 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH19 : ((0 : Int) <= (Z.rem t 60))) (PreH20 : ((Z.rem t 60) < 60)) (PreH21 : (PeriodsOK arr)) (PreH22 : (CellsShaped cells)) (PreH23 : (TreeOK cells arr v lo hi)) ,
  (intArray2.mixed_full ( &( "seg" ) ) 400020 60 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) ((Z.rem t 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth v cells __default)) ((Z.rem t 60)))))) ((Znth v cells __default)))) (cells)))
|--
  “ ((t + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth v cells __default)) ((Z.rem t 60)))) = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t))) ”

noncomputable def query_return_wit_7_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (hi <= qr)) (PreH2 : (ql <= lo)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Int) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= ql)) (PreH13 : (ql <= qr)) (PreH14 : (qr <= n)) (PreH15 : (lo <= qr)) (PreH16 : (ql <= hi)) (PreH17 : ((0 : Int) <= t)) (PreH18 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH19 : ((0 : Int) <= (Z.rem t 60))) (PreH20 : ((Z.rem t 60) < 60)) (PreH21 : (PeriodsOK arr)) (PreH22 : (CellsShaped cells)) (PreH23 : (TreeOK cells arr v lo hi)) ,
  (intArray2.mixed_full ( &( "seg" ) ) 400020 60 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) ((Z.rem t 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth v cells __default)) ((Z.rem t 60)))))) ((Znth v cells __default)))) (cells)))
|--
  (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)

noncomputable def query_partial_solve_wit_1_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (hi <= qr)) (PreH2 : (ql <= lo)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Int) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= ql)) (PreH13 : (ql <= qr)) (PreH14 : (qr <= n)) (PreH15 : (lo <= qr)) (PreH16 : (ql <= hi)) (PreH17 : ((0 : Int) <= t)) (PreH18 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH19 : ((0 : Int) <= (Z.rem t 60))) (PreH20 : ((Z.rem t 60) < 60)) (PreH21 : (PeriodsOK arr)) (PreH22 : (CellsShaped cells)) (PreH23 : (TreeOK cells arr v lo hi)) ,
  ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_def  (Znth v cells __default) (Z.rem t 60)) ”
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (t >= INT_MIN)) (PreH8 : (qr >= INT_MIN)) (PreH9 : (ql >= INT_MIN)) (PreH10 : (hi >= INT_MIN)) (PreH11 : (lo >= INT_MIN)) (PreH12 : (v >= INT_MIN)) (PreH13 : (hi <= qr)) (PreH14 : (ql <= lo)) (PreH15 : (NodeFits v lo hi)) (PreH16 : (1 <= v)) (PreH17 : (v < 400020)) (PreH18 : (1 <= lo)) (PreH19 : (lo <= hi)) (PreH20 : (hi <= n)) (PreH21 : (n = ((@Zlength Int) (arr)))) (PreH22 : (1 <= n)) (PreH23 : (n <= 100000)) (PreH24 : (1 <= ql)) (PreH25 : (ql <= qr)) (PreH26 : (qr <= n)) (PreH27 : (lo <= qr)) (PreH28 : (ql <= hi)) (PreH29 : ((0 : Int) <= t)) (PreH30 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH31 : ((0 : Int) <= (Z.rem t 60))) (PreH32 : ((Z.rem t 60) < 60)) (PreH33 : (PeriodsOK arr)) (PreH34 : (CellsShaped cells)) (PreH35 : (TreeOK cells arr v lo hi)) ,
  ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_def  (Znth v cells __default) (Z.rem t 60)) ”
)

noncomputable def query_partial_solve_wit_1_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (t >= INT_MIN)) (PreH8 : (qr >= INT_MIN)) (PreH9 : (ql >= INT_MIN)) (PreH10 : (hi >= INT_MIN)) (PreH11 : (lo >= INT_MIN)) (PreH12 : (v >= INT_MIN)) (PreH13 : (hi <= qr)) (PreH14 : (ql <= lo)) (PreH15 : (NodeFits v lo hi)) (PreH16 : (1 <= v)) (PreH17 : (v < 400020)) (PreH18 : (1 <= lo)) (PreH19 : (lo <= hi)) (PreH20 : (hi <= n)) (PreH21 : (n = ((@Zlength Int) (arr)))) (PreH22 : (1 <= n)) (PreH23 : (n <= 100000)) (PreH24 : (1 <= ql)) (PreH25 : (ql <= qr)) (PreH26 : (qr <= n)) (PreH27 : (lo <= qr)) (PreH28 : (ql <= hi)) (PreH29 : ((0 : Int) <= t)) (PreH30 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH31 : ((0 : Int) <= (Z.rem t 60))) (PreH32 : ((Z.rem t 60) < 60)) (PreH33 : (PeriodsOK arr)) (PreH34 : (CellsShaped cells)) (PreH35 : (TreeOK cells arr v lo hi)) ,
  ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_def  (Znth v cells __default) (Z.rem t 60)) ”

noncomputable def query_partial_solve_wit_1_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (hi <= qr)) (PreH2 : (ql <= lo)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Int) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= ql)) (PreH13 : (ql <= qr)) (PreH14 : (qr <= n)) (PreH15 : (lo <= qr)) (PreH16 : (ql <= hi)) (PreH17 : ((0 : Int) <= t)) (PreH18 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH19 : ((0 : Int) <= (Z.rem t 60))) (PreH20 : ((Z.rem t 60) < 60)) (PreH21 : (PeriodsOK arr)) (PreH22 : (CellsShaped cells)) (PreH23 : (TreeOK cells arr v lo hi)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (hi <= qr) ” &&
  “ (ql <= lo) ” &&
  “ (NodeFits v lo hi) ” &&
  “ (1 <= v) ” &&
  “ (v < 400020) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= ql) ” &&
  “ (ql <= qr) ” &&
  “ (qr <= n) ” &&
  “ (lo <= qr) ” &&
  “ (ql <= hi) ” &&
  “ ((0 : Int) <= t) ” &&
  “ ((t + (2 * ((hi - lo) + 1))) <= 400000) ” &&
  “ ((0 : Int) <= (Z.rem t 60)) ” &&
  “ ((Z.rem t 60) < 60) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cells) ” &&
  “ (TreeOK cells arr v lo hi) ”
  &&  ((((( &( "seg" ) ) + (v * (sizeof(INT) * 60))) + ((Z.rem t 60) * sizeof(INT)))) # Int |-> (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth v cells __default)) ((Z.rem t 60)))))
  ** (intArray.mixed_missing_i (( &( "seg" ) ) + (v * (sizeof(INT) * 60))) (Z.rem t 60) (0 : Int) 60 (Znth v cells __default))
  ** (intArray2.mixed_missing_i ( &( "seg" ) ) v (0 : Int) 400020 60 cells)
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)

noncomputable def query_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  query_partial_solve_wit_1_pure (programVariables := programVariables) -> query_partial_solve_wit_1_aux (programVariables := programVariables)

noncomputable def query_partial_solve_wit_2_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (qr <= (Z.quot (lo + hi) 2))) (PreH2 : (ql > lo)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Int) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= ql)) (PreH13 : (ql <= qr)) (PreH14 : (qr <= n)) (PreH15 : (lo <= qr)) (PreH16 : (ql <= hi)) (PreH17 : ((0 : Int) <= t)) (PreH18 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH19 : ((0 : Int) <= (Z.rem t 60))) (PreH20 : ((Z.rem t 60) < 60)) (PreH21 : (PeriodsOK arr)) (PreH22 : (CellsShaped cells)) (PreH23 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (TreeOK cells arr (2 * v) lo (Z.quot (lo + hi) 2)) ” &&
  “ ((t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))) <= 400000) ” &&
  “ ((Z.quot (lo + hi) 2) <= n) ” &&
  “ (NodeFits (2 * v) lo (Z.quot (lo + hi) 2)) ”
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH8 : (t >= INT_MIN)) (PreH9 : (qr >= INT_MIN)) (PreH10 : (ql >= INT_MIN)) (PreH11 : (hi >= INT_MIN)) (PreH12 : (lo >= INT_MIN)) (PreH13 : (v >= INT_MIN)) (PreH14 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH15 : (qr <= (Z.quot (lo + hi) 2))) (PreH16 : (ql > lo)) (PreH17 : (NodeFits v lo hi)) (PreH18 : (1 <= v)) (PreH19 : (v < 400020)) (PreH20 : (1 <= lo)) (PreH21 : (lo <= hi)) (PreH22 : (hi <= n)) (PreH23 : (n = ((@Zlength Int) (arr)))) (PreH24 : (1 <= n)) (PreH25 : (n <= 100000)) (PreH26 : (1 <= ql)) (PreH27 : (ql <= qr)) (PreH28 : (qr <= n)) (PreH29 : (lo <= qr)) (PreH30 : (ql <= hi)) (PreH31 : ((0 : Int) <= t)) (PreH32 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH33 : ((0 : Int) <= (Z.rem t 60))) (PreH34 : ((Z.rem t 60) < 60)) (PreH35 : (PeriodsOK arr)) (PreH36 : (CellsShaped cells)) (PreH37 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (NodeFits (2 * v) lo (Z.quot (lo + hi) 2)) ” &&
  “ ((Z.quot (lo + hi) 2) <= n) ” &&
  “ ((t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))) <= 400000) ” &&
  “ (TreeOK cells arr (2 * v) lo (Z.quot (lo + hi) 2)) ”
)

noncomputable def query_partial_solve_wit_2_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH8 : (t >= INT_MIN)) (PreH9 : (qr >= INT_MIN)) (PreH10 : (ql >= INT_MIN)) (PreH11 : (hi >= INT_MIN)) (PreH12 : (lo >= INT_MIN)) (PreH13 : (v >= INT_MIN)) (PreH14 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH15 : (qr <= (Z.quot (lo + hi) 2))) (PreH16 : (ql > lo)) (PreH17 : (NodeFits v lo hi)) (PreH18 : (1 <= v)) (PreH19 : (v < 400020)) (PreH20 : (1 <= lo)) (PreH21 : (lo <= hi)) (PreH22 : (hi <= n)) (PreH23 : (n = ((@Zlength Int) (arr)))) (PreH24 : (1 <= n)) (PreH25 : (n <= 100000)) (PreH26 : (1 <= ql)) (PreH27 : (ql <= qr)) (PreH28 : (qr <= n)) (PreH29 : (lo <= qr)) (PreH30 : (ql <= hi)) (PreH31 : ((0 : Int) <= t)) (PreH32 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH33 : ((0 : Int) <= (Z.rem t 60))) (PreH34 : ((Z.rem t 60) < 60)) (PreH35 : (PeriodsOK arr)) (PreH36 : (CellsShaped cells)) (PreH37 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (NodeFits (2 * v) lo (Z.quot (lo + hi) 2)) ”

noncomputable def query_partial_solve_wit_2_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH8 : (t >= INT_MIN)) (PreH9 : (qr >= INT_MIN)) (PreH10 : (ql >= INT_MIN)) (PreH11 : (hi >= INT_MIN)) (PreH12 : (lo >= INT_MIN)) (PreH13 : (v >= INT_MIN)) (PreH14 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH15 : (qr <= (Z.quot (lo + hi) 2))) (PreH16 : (ql > lo)) (PreH17 : (NodeFits v lo hi)) (PreH18 : (1 <= v)) (PreH19 : (v < 400020)) (PreH20 : (1 <= lo)) (PreH21 : (lo <= hi)) (PreH22 : (hi <= n)) (PreH23 : (n = ((@Zlength Int) (arr)))) (PreH24 : (1 <= n)) (PreH25 : (n <= 100000)) (PreH26 : (1 <= ql)) (PreH27 : (ql <= qr)) (PreH28 : (qr <= n)) (PreH29 : (lo <= qr)) (PreH30 : (ql <= hi)) (PreH31 : ((0 : Int) <= t)) (PreH32 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH33 : ((0 : Int) <= (Z.rem t 60))) (PreH34 : ((Z.rem t 60) < 60)) (PreH35 : (PeriodsOK arr)) (PreH36 : (CellsShaped cells)) (PreH37 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((Z.quot (lo + hi) 2) <= n) ”

noncomputable def query_partial_solve_wit_2_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH8 : (t >= INT_MIN)) (PreH9 : (qr >= INT_MIN)) (PreH10 : (ql >= INT_MIN)) (PreH11 : (hi >= INT_MIN)) (PreH12 : (lo >= INT_MIN)) (PreH13 : (v >= INT_MIN)) (PreH14 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH15 : (qr <= (Z.quot (lo + hi) 2))) (PreH16 : (ql > lo)) (PreH17 : (NodeFits v lo hi)) (PreH18 : (1 <= v)) (PreH19 : (v < 400020)) (PreH20 : (1 <= lo)) (PreH21 : (lo <= hi)) (PreH22 : (hi <= n)) (PreH23 : (n = ((@Zlength Int) (arr)))) (PreH24 : (1 <= n)) (PreH25 : (n <= 100000)) (PreH26 : (1 <= ql)) (PreH27 : (ql <= qr)) (PreH28 : (qr <= n)) (PreH29 : (lo <= qr)) (PreH30 : (ql <= hi)) (PreH31 : ((0 : Int) <= t)) (PreH32 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH33 : ((0 : Int) <= (Z.rem t 60))) (PreH34 : ((Z.rem t 60) < 60)) (PreH35 : (PeriodsOK arr)) (PreH36 : (CellsShaped cells)) (PreH37 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))) <= 400000) ”

noncomputable def query_partial_solve_wit_2_pure_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH8 : (t >= INT_MIN)) (PreH9 : (qr >= INT_MIN)) (PreH10 : (ql >= INT_MIN)) (PreH11 : (hi >= INT_MIN)) (PreH12 : (lo >= INT_MIN)) (PreH13 : (v >= INT_MIN)) (PreH14 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH15 : (qr <= (Z.quot (lo + hi) 2))) (PreH16 : (ql > lo)) (PreH17 : (NodeFits v lo hi)) (PreH18 : (1 <= v)) (PreH19 : (v < 400020)) (PreH20 : (1 <= lo)) (PreH21 : (lo <= hi)) (PreH22 : (hi <= n)) (PreH23 : (n = ((@Zlength Int) (arr)))) (PreH24 : (1 <= n)) (PreH25 : (n <= 100000)) (PreH26 : (1 <= ql)) (PreH27 : (ql <= qr)) (PreH28 : (qr <= n)) (PreH29 : (lo <= qr)) (PreH30 : (ql <= hi)) (PreH31 : ((0 : Int) <= t)) (PreH32 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH33 : ((0 : Int) <= (Z.rem t 60))) (PreH34 : ((Z.rem t 60) < 60)) (PreH35 : (PeriodsOK arr)) (PreH36 : (CellsShaped cells)) (PreH37 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (TreeOK cells arr (2 * v) lo (Z.quot (lo + hi) 2)) ”

noncomputable def query_partial_solve_wit_2_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (qr <= (Z.quot (lo + hi) 2))) (PreH2 : (ql > lo)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Int) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= ql)) (PreH13 : (ql <= qr)) (PreH14 : (qr <= n)) (PreH15 : (lo <= qr)) (PreH16 : (ql <= hi)) (PreH17 : ((0 : Int) <= t)) (PreH18 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH19 : ((0 : Int) <= (Z.rem t 60))) (PreH20 : ((Z.rem t 60) < 60)) (PreH21 : (PeriodsOK arr)) (PreH22 : (CellsShaped cells)) (PreH23 : (TreeOK cells arr v lo hi)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (NodeFits (2 * v) lo (Z.quot (lo + hi) 2)) ” &&
  “ ((Z.quot (lo + hi) 2) <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= ql) ” &&
  “ (ql <= qr) ” &&
  “ (qr <= n) ” &&
  “ (lo <= qr) ” &&
  “ (ql <= (Z.quot (lo + hi) 2)) ” &&
  “ ((0 : Int) <= t) ” &&
  “ ((t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))) <= 400000) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cells) ” &&
  “ (TreeOK cells arr (2 * v) lo (Z.quot (lo + hi) 2)) ” &&
  “ (qr <= (Z.quot (lo + hi) 2)) ” &&
  “ (ql > lo) ” &&
  “ (NodeFits v lo hi) ” &&
  “ (1 <= v) ” &&
  “ (v < 400020) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= ql) ” &&
  “ (ql <= qr) ” &&
  “ (qr <= n) ” &&
  “ (lo <= qr) ” &&
  “ (ql <= hi) ” &&
  “ ((0 : Int) <= t) ” &&
  “ ((t + (2 * ((hi - lo) + 1))) <= 400000) ” &&
  “ ((0 : Int) <= (Z.rem t 60)) ” &&
  “ ((Z.rem t 60) < 60) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cells) ” &&
  “ (TreeOK cells arr v lo hi) ”
  &&  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)

noncomputable def query_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  query_partial_solve_wit_2_pure (programVariables := programVariables) -> query_partial_solve_wit_2_aux (programVariables := programVariables)

noncomputable def query_partial_solve_wit_3_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (qr <= (Z.quot (lo + hi) 2))) (PreH2 : (hi > qr)) (PreH3 : (ql <= lo)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= hi)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= ql)) (PreH14 : (ql <= qr)) (PreH15 : (qr <= n)) (PreH16 : (lo <= qr)) (PreH17 : (ql <= hi)) (PreH18 : ((0 : Int) <= t)) (PreH19 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH20 : ((0 : Int) <= (Z.rem t 60))) (PreH21 : ((Z.rem t 60) < 60)) (PreH22 : (PeriodsOK arr)) (PreH23 : (CellsShaped cells)) (PreH24 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (TreeOK cells arr (2 * v) lo (Z.quot (lo + hi) 2)) ” &&
  “ ((t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))) <= 400000) ” &&
  “ ((Z.quot (lo + hi) 2) <= n) ” &&
  “ (NodeFits (2 * v) lo (Z.quot (lo + hi) 2)) ”
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH8 : (t >= INT_MIN)) (PreH9 : (qr >= INT_MIN)) (PreH10 : (ql >= INT_MIN)) (PreH11 : (hi >= INT_MIN)) (PreH12 : (lo >= INT_MIN)) (PreH13 : (v >= INT_MIN)) (PreH14 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH15 : (qr <= (Z.quot (lo + hi) 2))) (PreH16 : (hi > qr)) (PreH17 : (ql <= lo)) (PreH18 : (NodeFits v lo hi)) (PreH19 : (1 <= v)) (PreH20 : (v < 400020)) (PreH21 : (1 <= lo)) (PreH22 : (lo <= hi)) (PreH23 : (hi <= n)) (PreH24 : (n = ((@Zlength Int) (arr)))) (PreH25 : (1 <= n)) (PreH26 : (n <= 100000)) (PreH27 : (1 <= ql)) (PreH28 : (ql <= qr)) (PreH29 : (qr <= n)) (PreH30 : (lo <= qr)) (PreH31 : (ql <= hi)) (PreH32 : ((0 : Int) <= t)) (PreH33 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH34 : ((0 : Int) <= (Z.rem t 60))) (PreH35 : ((Z.rem t 60) < 60)) (PreH36 : (PeriodsOK arr)) (PreH37 : (CellsShaped cells)) (PreH38 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (NodeFits (2 * v) lo (Z.quot (lo + hi) 2)) ” &&
  “ ((Z.quot (lo + hi) 2) <= n) ” &&
  “ ((t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))) <= 400000) ” &&
  “ (TreeOK cells arr (2 * v) lo (Z.quot (lo + hi) 2)) ”
)

noncomputable def query_partial_solve_wit_3_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH8 : (t >= INT_MIN)) (PreH9 : (qr >= INT_MIN)) (PreH10 : (ql >= INT_MIN)) (PreH11 : (hi >= INT_MIN)) (PreH12 : (lo >= INT_MIN)) (PreH13 : (v >= INT_MIN)) (PreH14 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH15 : (qr <= (Z.quot (lo + hi) 2))) (PreH16 : (hi > qr)) (PreH17 : (ql <= lo)) (PreH18 : (NodeFits v lo hi)) (PreH19 : (1 <= v)) (PreH20 : (v < 400020)) (PreH21 : (1 <= lo)) (PreH22 : (lo <= hi)) (PreH23 : (hi <= n)) (PreH24 : (n = ((@Zlength Int) (arr)))) (PreH25 : (1 <= n)) (PreH26 : (n <= 100000)) (PreH27 : (1 <= ql)) (PreH28 : (ql <= qr)) (PreH29 : (qr <= n)) (PreH30 : (lo <= qr)) (PreH31 : (ql <= hi)) (PreH32 : ((0 : Int) <= t)) (PreH33 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH34 : ((0 : Int) <= (Z.rem t 60))) (PreH35 : ((Z.rem t 60) < 60)) (PreH36 : (PeriodsOK arr)) (PreH37 : (CellsShaped cells)) (PreH38 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (NodeFits (2 * v) lo (Z.quot (lo + hi) 2)) ”

noncomputable def query_partial_solve_wit_3_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH8 : (t >= INT_MIN)) (PreH9 : (qr >= INT_MIN)) (PreH10 : (ql >= INT_MIN)) (PreH11 : (hi >= INT_MIN)) (PreH12 : (lo >= INT_MIN)) (PreH13 : (v >= INT_MIN)) (PreH14 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH15 : (qr <= (Z.quot (lo + hi) 2))) (PreH16 : (hi > qr)) (PreH17 : (ql <= lo)) (PreH18 : (NodeFits v lo hi)) (PreH19 : (1 <= v)) (PreH20 : (v < 400020)) (PreH21 : (1 <= lo)) (PreH22 : (lo <= hi)) (PreH23 : (hi <= n)) (PreH24 : (n = ((@Zlength Int) (arr)))) (PreH25 : (1 <= n)) (PreH26 : (n <= 100000)) (PreH27 : (1 <= ql)) (PreH28 : (ql <= qr)) (PreH29 : (qr <= n)) (PreH30 : (lo <= qr)) (PreH31 : (ql <= hi)) (PreH32 : ((0 : Int) <= t)) (PreH33 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH34 : ((0 : Int) <= (Z.rem t 60))) (PreH35 : ((Z.rem t 60) < 60)) (PreH36 : (PeriodsOK arr)) (PreH37 : (CellsShaped cells)) (PreH38 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((Z.quot (lo + hi) 2) <= n) ”

noncomputable def query_partial_solve_wit_3_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH8 : (t >= INT_MIN)) (PreH9 : (qr >= INT_MIN)) (PreH10 : (ql >= INT_MIN)) (PreH11 : (hi >= INT_MIN)) (PreH12 : (lo >= INT_MIN)) (PreH13 : (v >= INT_MIN)) (PreH14 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH15 : (qr <= (Z.quot (lo + hi) 2))) (PreH16 : (hi > qr)) (PreH17 : (ql <= lo)) (PreH18 : (NodeFits v lo hi)) (PreH19 : (1 <= v)) (PreH20 : (v < 400020)) (PreH21 : (1 <= lo)) (PreH22 : (lo <= hi)) (PreH23 : (hi <= n)) (PreH24 : (n = ((@Zlength Int) (arr)))) (PreH25 : (1 <= n)) (PreH26 : (n <= 100000)) (PreH27 : (1 <= ql)) (PreH28 : (ql <= qr)) (PreH29 : (qr <= n)) (PreH30 : (lo <= qr)) (PreH31 : (ql <= hi)) (PreH32 : ((0 : Int) <= t)) (PreH33 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH34 : ((0 : Int) <= (Z.rem t 60))) (PreH35 : ((Z.rem t 60) < 60)) (PreH36 : (PeriodsOK arr)) (PreH37 : (CellsShaped cells)) (PreH38 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))) <= 400000) ”

noncomputable def query_partial_solve_wit_3_pure_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH8 : (t >= INT_MIN)) (PreH9 : (qr >= INT_MIN)) (PreH10 : (ql >= INT_MIN)) (PreH11 : (hi >= INT_MIN)) (PreH12 : (lo >= INT_MIN)) (PreH13 : (v >= INT_MIN)) (PreH14 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH15 : (qr <= (Z.quot (lo + hi) 2))) (PreH16 : (hi > qr)) (PreH17 : (ql <= lo)) (PreH18 : (NodeFits v lo hi)) (PreH19 : (1 <= v)) (PreH20 : (v < 400020)) (PreH21 : (1 <= lo)) (PreH22 : (lo <= hi)) (PreH23 : (hi <= n)) (PreH24 : (n = ((@Zlength Int) (arr)))) (PreH25 : (1 <= n)) (PreH26 : (n <= 100000)) (PreH27 : (1 <= ql)) (PreH28 : (ql <= qr)) (PreH29 : (qr <= n)) (PreH30 : (lo <= qr)) (PreH31 : (ql <= hi)) (PreH32 : ((0 : Int) <= t)) (PreH33 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH34 : ((0 : Int) <= (Z.rem t 60))) (PreH35 : ((Z.rem t 60) < 60)) (PreH36 : (PeriodsOK arr)) (PreH37 : (CellsShaped cells)) (PreH38 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (TreeOK cells arr (2 * v) lo (Z.quot (lo + hi) 2)) ”

noncomputable def query_partial_solve_wit_3_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (qr <= (Z.quot (lo + hi) 2))) (PreH2 : (hi > qr)) (PreH3 : (ql <= lo)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= hi)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= ql)) (PreH14 : (ql <= qr)) (PreH15 : (qr <= n)) (PreH16 : (lo <= qr)) (PreH17 : (ql <= hi)) (PreH18 : ((0 : Int) <= t)) (PreH19 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH20 : ((0 : Int) <= (Z.rem t 60))) (PreH21 : ((Z.rem t 60) < 60)) (PreH22 : (PeriodsOK arr)) (PreH23 : (CellsShaped cells)) (PreH24 : (TreeOK cells arr v lo hi)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (NodeFits (2 * v) lo (Z.quot (lo + hi) 2)) ” &&
  “ ((Z.quot (lo + hi) 2) <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= ql) ” &&
  “ (ql <= qr) ” &&
  “ (qr <= n) ” &&
  “ (lo <= qr) ” &&
  “ (ql <= (Z.quot (lo + hi) 2)) ” &&
  “ ((0 : Int) <= t) ” &&
  “ ((t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))) <= 400000) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cells) ” &&
  “ (TreeOK cells arr (2 * v) lo (Z.quot (lo + hi) 2)) ” &&
  “ (qr <= (Z.quot (lo + hi) 2)) ” &&
  “ (hi > qr) ” &&
  “ (ql <= lo) ” &&
  “ (NodeFits v lo hi) ” &&
  “ (1 <= v) ” &&
  “ (v < 400020) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= ql) ” &&
  “ (ql <= qr) ” &&
  “ (qr <= n) ” &&
  “ (lo <= qr) ” &&
  “ (ql <= hi) ” &&
  “ ((0 : Int) <= t) ” &&
  “ ((t + (2 * ((hi - lo) + 1))) <= 400000) ” &&
  “ ((0 : Int) <= (Z.rem t 60)) ” &&
  “ ((Z.rem t 60) < 60) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cells) ” &&
  “ (TreeOK cells arr v lo hi) ”
  &&  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)

noncomputable def query_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  query_partial_solve_wit_3_pure (programVariables := programVariables) -> query_partial_solve_wit_3_aux (programVariables := programVariables)

noncomputable def query_partial_solve_wit_4_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (ql > (Z.quot (lo + hi) 2))) (PreH2 : (qr > (Z.quot (lo + hi) 2))) (PreH3 : (ql > lo)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= hi)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= ql)) (PreH14 : (ql <= qr)) (PreH15 : (qr <= n)) (PreH16 : (lo <= qr)) (PreH17 : (ql <= hi)) (PreH18 : ((0 : Int) <= t)) (PreH19 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH20 : ((0 : Int) <= (Z.rem t 60))) (PreH21 : ((Z.rem t 60) < 60)) (PreH22 : (PeriodsOK arr)) (PreH23 : (CellsShaped cells)) (PreH24 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (TreeOK cells arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ” &&
  “ ((t + (2 * ((hi - ((Z.quot (lo + hi) 2) + 1)) + 1))) <= 400000) ” &&
  “ (NodeFits ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ”
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH8 : (t >= INT_MIN)) (PreH9 : (qr >= INT_MIN)) (PreH10 : (ql >= INT_MIN)) (PreH11 : (hi >= INT_MIN)) (PreH12 : (lo >= INT_MIN)) (PreH13 : (v >= INT_MIN)) (PreH14 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH15 : (ql > (Z.quot (lo + hi) 2))) (PreH16 : (qr > (Z.quot (lo + hi) 2))) (PreH17 : (ql > lo)) (PreH18 : (NodeFits v lo hi)) (PreH19 : (1 <= v)) (PreH20 : (v < 400020)) (PreH21 : (1 <= lo)) (PreH22 : (lo <= hi)) (PreH23 : (hi <= n)) (PreH24 : (n = ((@Zlength Int) (arr)))) (PreH25 : (1 <= n)) (PreH26 : (n <= 100000)) (PreH27 : (1 <= ql)) (PreH28 : (ql <= qr)) (PreH29 : (qr <= n)) (PreH30 : (lo <= qr)) (PreH31 : (ql <= hi)) (PreH32 : ((0 : Int) <= t)) (PreH33 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH34 : ((0 : Int) <= (Z.rem t 60))) (PreH35 : ((Z.rem t 60) < 60)) (PreH36 : (PeriodsOK arr)) (PreH37 : (CellsShaped cells)) (PreH38 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (NodeFits ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ” &&
  “ ((t + (2 * ((hi - ((Z.quot (lo + hi) 2) + 1)) + 1))) <= 400000) ” &&
  “ (TreeOK cells arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ”
)

noncomputable def query_partial_solve_wit_4_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH8 : (t >= INT_MIN)) (PreH9 : (qr >= INT_MIN)) (PreH10 : (ql >= INT_MIN)) (PreH11 : (hi >= INT_MIN)) (PreH12 : (lo >= INT_MIN)) (PreH13 : (v >= INT_MIN)) (PreH14 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH15 : (ql > (Z.quot (lo + hi) 2))) (PreH16 : (qr > (Z.quot (lo + hi) 2))) (PreH17 : (ql > lo)) (PreH18 : (NodeFits v lo hi)) (PreH19 : (1 <= v)) (PreH20 : (v < 400020)) (PreH21 : (1 <= lo)) (PreH22 : (lo <= hi)) (PreH23 : (hi <= n)) (PreH24 : (n = ((@Zlength Int) (arr)))) (PreH25 : (1 <= n)) (PreH26 : (n <= 100000)) (PreH27 : (1 <= ql)) (PreH28 : (ql <= qr)) (PreH29 : (qr <= n)) (PreH30 : (lo <= qr)) (PreH31 : (ql <= hi)) (PreH32 : ((0 : Int) <= t)) (PreH33 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH34 : ((0 : Int) <= (Z.rem t 60))) (PreH35 : ((Z.rem t 60) < 60)) (PreH36 : (PeriodsOK arr)) (PreH37 : (CellsShaped cells)) (PreH38 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (NodeFits ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ”

noncomputable def query_partial_solve_wit_4_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH8 : (t >= INT_MIN)) (PreH9 : (qr >= INT_MIN)) (PreH10 : (ql >= INT_MIN)) (PreH11 : (hi >= INT_MIN)) (PreH12 : (lo >= INT_MIN)) (PreH13 : (v >= INT_MIN)) (PreH14 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH15 : (ql > (Z.quot (lo + hi) 2))) (PreH16 : (qr > (Z.quot (lo + hi) 2))) (PreH17 : (ql > lo)) (PreH18 : (NodeFits v lo hi)) (PreH19 : (1 <= v)) (PreH20 : (v < 400020)) (PreH21 : (1 <= lo)) (PreH22 : (lo <= hi)) (PreH23 : (hi <= n)) (PreH24 : (n = ((@Zlength Int) (arr)))) (PreH25 : (1 <= n)) (PreH26 : (n <= 100000)) (PreH27 : (1 <= ql)) (PreH28 : (ql <= qr)) (PreH29 : (qr <= n)) (PreH30 : (lo <= qr)) (PreH31 : (ql <= hi)) (PreH32 : ((0 : Int) <= t)) (PreH33 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH34 : ((0 : Int) <= (Z.rem t 60))) (PreH35 : ((Z.rem t 60) < 60)) (PreH36 : (PeriodsOK arr)) (PreH37 : (CellsShaped cells)) (PreH38 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((t + (2 * ((hi - ((Z.quot (lo + hi) 2) + 1)) + 1))) <= 400000) ”

noncomputable def query_partial_solve_wit_4_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH8 : (t >= INT_MIN)) (PreH9 : (qr >= INT_MIN)) (PreH10 : (ql >= INT_MIN)) (PreH11 : (hi >= INT_MIN)) (PreH12 : (lo >= INT_MIN)) (PreH13 : (v >= INT_MIN)) (PreH14 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH15 : (ql > (Z.quot (lo + hi) 2))) (PreH16 : (qr > (Z.quot (lo + hi) 2))) (PreH17 : (ql > lo)) (PreH18 : (NodeFits v lo hi)) (PreH19 : (1 <= v)) (PreH20 : (v < 400020)) (PreH21 : (1 <= lo)) (PreH22 : (lo <= hi)) (PreH23 : (hi <= n)) (PreH24 : (n = ((@Zlength Int) (arr)))) (PreH25 : (1 <= n)) (PreH26 : (n <= 100000)) (PreH27 : (1 <= ql)) (PreH28 : (ql <= qr)) (PreH29 : (qr <= n)) (PreH30 : (lo <= qr)) (PreH31 : (ql <= hi)) (PreH32 : ((0 : Int) <= t)) (PreH33 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH34 : ((0 : Int) <= (Z.rem t 60))) (PreH35 : ((Z.rem t 60) < 60)) (PreH36 : (PeriodsOK arr)) (PreH37 : (CellsShaped cells)) (PreH38 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (TreeOK cells arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ”

noncomputable def query_partial_solve_wit_4_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (ql > (Z.quot (lo + hi) 2))) (PreH2 : (qr > (Z.quot (lo + hi) 2))) (PreH3 : (ql > lo)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= hi)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= ql)) (PreH14 : (ql <= qr)) (PreH15 : (qr <= n)) (PreH16 : (lo <= qr)) (PreH17 : (ql <= hi)) (PreH18 : ((0 : Int) <= t)) (PreH19 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH20 : ((0 : Int) <= (Z.rem t 60))) (PreH21 : ((Z.rem t 60) < 60)) (PreH22 : (PeriodsOK arr)) (PreH23 : (CellsShaped cells)) (PreH24 : (TreeOK cells arr v lo hi)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (NodeFits ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ” &&
  “ (hi <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= ql) ” &&
  “ (ql <= qr) ” &&
  “ (qr <= n) ” &&
  “ (((Z.quot (lo + hi) 2) + 1) <= qr) ” &&
  “ (ql <= hi) ” &&
  “ ((0 : Int) <= t) ” &&
  “ ((t + (2 * ((hi - ((Z.quot (lo + hi) 2) + 1)) + 1))) <= 400000) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cells) ” &&
  “ (TreeOK cells arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ” &&
  “ (ql > (Z.quot (lo + hi) 2)) ” &&
  “ (qr > (Z.quot (lo + hi) 2)) ” &&
  “ (ql > lo) ” &&
  “ (NodeFits v lo hi) ” &&
  “ (1 <= v) ” &&
  “ (v < 400020) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= ql) ” &&
  “ (ql <= qr) ” &&
  “ (qr <= n) ” &&
  “ (lo <= qr) ” &&
  “ (ql <= hi) ” &&
  “ ((0 : Int) <= t) ” &&
  “ ((t + (2 * ((hi - lo) + 1))) <= 400000) ” &&
  “ ((0 : Int) <= (Z.rem t 60)) ” &&
  “ ((Z.rem t 60) < 60) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cells) ” &&
  “ (TreeOK cells arr v lo hi) ”
  &&  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)

noncomputable def query_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  query_partial_solve_wit_4_pure (programVariables := programVariables) -> query_partial_solve_wit_4_aux (programVariables := programVariables)

noncomputable def query_partial_solve_wit_5_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (ql > (Z.quot (lo + hi) 2))) (PreH2 : (qr > (Z.quot (lo + hi) 2))) (PreH3 : (hi > qr)) (PreH4 : (ql <= lo)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= hi)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Int) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (1 <= ql)) (PreH15 : (ql <= qr)) (PreH16 : (qr <= n)) (PreH17 : (lo <= qr)) (PreH18 : (ql <= hi)) (PreH19 : ((0 : Int) <= t)) (PreH20 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH21 : ((0 : Int) <= (Z.rem t 60))) (PreH22 : ((Z.rem t 60) < 60)) (PreH23 : (PeriodsOK arr)) (PreH24 : (CellsShaped cells)) (PreH25 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (TreeOK cells arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ” &&
  “ ((t + (2 * ((hi - ((Z.quot (lo + hi) 2) + 1)) + 1))) <= 400000) ” &&
  “ (NodeFits ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ”
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH8 : (t >= INT_MIN)) (PreH9 : (qr >= INT_MIN)) (PreH10 : (ql >= INT_MIN)) (PreH11 : (hi >= INT_MIN)) (PreH12 : (lo >= INT_MIN)) (PreH13 : (v >= INT_MIN)) (PreH14 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH15 : (ql > (Z.quot (lo + hi) 2))) (PreH16 : (qr > (Z.quot (lo + hi) 2))) (PreH17 : (hi > qr)) (PreH18 : (ql <= lo)) (PreH19 : (NodeFits v lo hi)) (PreH20 : (1 <= v)) (PreH21 : (v < 400020)) (PreH22 : (1 <= lo)) (PreH23 : (lo <= hi)) (PreH24 : (hi <= n)) (PreH25 : (n = ((@Zlength Int) (arr)))) (PreH26 : (1 <= n)) (PreH27 : (n <= 100000)) (PreH28 : (1 <= ql)) (PreH29 : (ql <= qr)) (PreH30 : (qr <= n)) (PreH31 : (lo <= qr)) (PreH32 : (ql <= hi)) (PreH33 : ((0 : Int) <= t)) (PreH34 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH35 : ((0 : Int) <= (Z.rem t 60))) (PreH36 : ((Z.rem t 60) < 60)) (PreH37 : (PeriodsOK arr)) (PreH38 : (CellsShaped cells)) (PreH39 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (NodeFits ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ” &&
  “ ((t + (2 * ((hi - ((Z.quot (lo + hi) 2) + 1)) + 1))) <= 400000) ” &&
  “ (TreeOK cells arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ”
)

noncomputable def query_partial_solve_wit_5_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH8 : (t >= INT_MIN)) (PreH9 : (qr >= INT_MIN)) (PreH10 : (ql >= INT_MIN)) (PreH11 : (hi >= INT_MIN)) (PreH12 : (lo >= INT_MIN)) (PreH13 : (v >= INT_MIN)) (PreH14 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH15 : (ql > (Z.quot (lo + hi) 2))) (PreH16 : (qr > (Z.quot (lo + hi) 2))) (PreH17 : (hi > qr)) (PreH18 : (ql <= lo)) (PreH19 : (NodeFits v lo hi)) (PreH20 : (1 <= v)) (PreH21 : (v < 400020)) (PreH22 : (1 <= lo)) (PreH23 : (lo <= hi)) (PreH24 : (hi <= n)) (PreH25 : (n = ((@Zlength Int) (arr)))) (PreH26 : (1 <= n)) (PreH27 : (n <= 100000)) (PreH28 : (1 <= ql)) (PreH29 : (ql <= qr)) (PreH30 : (qr <= n)) (PreH31 : (lo <= qr)) (PreH32 : (ql <= hi)) (PreH33 : ((0 : Int) <= t)) (PreH34 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH35 : ((0 : Int) <= (Z.rem t 60))) (PreH36 : ((Z.rem t 60) < 60)) (PreH37 : (PeriodsOK arr)) (PreH38 : (CellsShaped cells)) (PreH39 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (NodeFits ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ”

noncomputable def query_partial_solve_wit_5_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH8 : (t >= INT_MIN)) (PreH9 : (qr >= INT_MIN)) (PreH10 : (ql >= INT_MIN)) (PreH11 : (hi >= INT_MIN)) (PreH12 : (lo >= INT_MIN)) (PreH13 : (v >= INT_MIN)) (PreH14 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH15 : (ql > (Z.quot (lo + hi) 2))) (PreH16 : (qr > (Z.quot (lo + hi) 2))) (PreH17 : (hi > qr)) (PreH18 : (ql <= lo)) (PreH19 : (NodeFits v lo hi)) (PreH20 : (1 <= v)) (PreH21 : (v < 400020)) (PreH22 : (1 <= lo)) (PreH23 : (lo <= hi)) (PreH24 : (hi <= n)) (PreH25 : (n = ((@Zlength Int) (arr)))) (PreH26 : (1 <= n)) (PreH27 : (n <= 100000)) (PreH28 : (1 <= ql)) (PreH29 : (ql <= qr)) (PreH30 : (qr <= n)) (PreH31 : (lo <= qr)) (PreH32 : (ql <= hi)) (PreH33 : ((0 : Int) <= t)) (PreH34 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH35 : ((0 : Int) <= (Z.rem t 60))) (PreH36 : ((Z.rem t 60) < 60)) (PreH37 : (PeriodsOK arr)) (PreH38 : (CellsShaped cells)) (PreH39 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((t + (2 * ((hi - ((Z.quot (lo + hi) 2) + 1)) + 1))) <= 400000) ”

noncomputable def query_partial_solve_wit_5_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH8 : (t >= INT_MIN)) (PreH9 : (qr >= INT_MIN)) (PreH10 : (ql >= INT_MIN)) (PreH11 : (hi >= INT_MIN)) (PreH12 : (lo >= INT_MIN)) (PreH13 : (v >= INT_MIN)) (PreH14 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH15 : (ql > (Z.quot (lo + hi) 2))) (PreH16 : (qr > (Z.quot (lo + hi) 2))) (PreH17 : (hi > qr)) (PreH18 : (ql <= lo)) (PreH19 : (NodeFits v lo hi)) (PreH20 : (1 <= v)) (PreH21 : (v < 400020)) (PreH22 : (1 <= lo)) (PreH23 : (lo <= hi)) (PreH24 : (hi <= n)) (PreH25 : (n = ((@Zlength Int) (arr)))) (PreH26 : (1 <= n)) (PreH27 : (n <= 100000)) (PreH28 : (1 <= ql)) (PreH29 : (ql <= qr)) (PreH30 : (qr <= n)) (PreH31 : (lo <= qr)) (PreH32 : (ql <= hi)) (PreH33 : ((0 : Int) <= t)) (PreH34 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH35 : ((0 : Int) <= (Z.rem t 60))) (PreH36 : ((Z.rem t 60) < 60)) (PreH37 : (PeriodsOK arr)) (PreH38 : (CellsShaped cells)) (PreH39 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (TreeOK cells arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ”

noncomputable def query_partial_solve_wit_5_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (ql > (Z.quot (lo + hi) 2))) (PreH2 : (qr > (Z.quot (lo + hi) 2))) (PreH3 : (hi > qr)) (PreH4 : (ql <= lo)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= hi)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Int) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (1 <= ql)) (PreH15 : (ql <= qr)) (PreH16 : (qr <= n)) (PreH17 : (lo <= qr)) (PreH18 : (ql <= hi)) (PreH19 : ((0 : Int) <= t)) (PreH20 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH21 : ((0 : Int) <= (Z.rem t 60))) (PreH22 : ((Z.rem t 60) < 60)) (PreH23 : (PeriodsOK arr)) (PreH24 : (CellsShaped cells)) (PreH25 : (TreeOK cells arr v lo hi)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (NodeFits ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ” &&
  “ (hi <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= ql) ” &&
  “ (ql <= qr) ” &&
  “ (qr <= n) ” &&
  “ (((Z.quot (lo + hi) 2) + 1) <= qr) ” &&
  “ (ql <= hi) ” &&
  “ ((0 : Int) <= t) ” &&
  “ ((t + (2 * ((hi - ((Z.quot (lo + hi) 2) + 1)) + 1))) <= 400000) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cells) ” &&
  “ (TreeOK cells arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ” &&
  “ (ql > (Z.quot (lo + hi) 2)) ” &&
  “ (qr > (Z.quot (lo + hi) 2)) ” &&
  “ (hi > qr) ” &&
  “ (ql <= lo) ” &&
  “ (NodeFits v lo hi) ” &&
  “ (1 <= v) ” &&
  “ (v < 400020) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= ql) ” &&
  “ (ql <= qr) ” &&
  “ (qr <= n) ” &&
  “ (lo <= qr) ” &&
  “ (ql <= hi) ” &&
  “ ((0 : Int) <= t) ” &&
  “ ((t + (2 * ((hi - lo) + 1))) <= 400000) ” &&
  “ ((0 : Int) <= (Z.rem t 60)) ” &&
  “ ((Z.rem t 60) < 60) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cells) ” &&
  “ (TreeOK cells arr v lo hi) ”
  &&  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)

noncomputable def query_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  query_partial_solve_wit_5_pure (programVariables := programVariables) -> query_partial_solve_wit_5_aux (programVariables := programVariables)

noncomputable def query_partial_solve_wit_6_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (ql <= (Z.quot (lo + hi) 2))) (PreH2 : (qr > (Z.quot (lo + hi) 2))) (PreH3 : (ql > lo)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= hi)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= ql)) (PreH14 : (ql <= qr)) (PreH15 : (qr <= n)) (PreH16 : (lo <= qr)) (PreH17 : (ql <= hi)) (PreH18 : ((0 : Int) <= t)) (PreH19 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH20 : ((0 : Int) <= (Z.rem t 60))) (PreH21 : ((Z.rem t 60) < 60)) (PreH22 : (PeriodsOK arr)) (PreH23 : (CellsShaped cells)) (PreH24 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mt" ) )) # Int |->_)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (TreeOK cells arr (2 * v) lo (Z.quot (lo + hi) 2)) ” &&
  “ ((t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))) <= 400000) ” &&
  “ (NodeFits (2 * v) lo (Z.quot (lo + hi) 2)) ”
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH8 : (t >= INT_MIN)) (PreH9 : (qr >= INT_MIN)) (PreH10 : (ql >= INT_MIN)) (PreH11 : (hi >= INT_MIN)) (PreH12 : (lo >= INT_MIN)) (PreH13 : (v >= INT_MIN)) (PreH14 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH15 : (ql <= (Z.quot (lo + hi) 2))) (PreH16 : (qr > (Z.quot (lo + hi) 2))) (PreH17 : (ql > lo)) (PreH18 : (NodeFits v lo hi)) (PreH19 : (1 <= v)) (PreH20 : (v < 400020)) (PreH21 : (1 <= lo)) (PreH22 : (lo <= hi)) (PreH23 : (hi <= n)) (PreH24 : (n = ((@Zlength Int) (arr)))) (PreH25 : (1 <= n)) (PreH26 : (n <= 100000)) (PreH27 : (1 <= ql)) (PreH28 : (ql <= qr)) (PreH29 : (qr <= n)) (PreH30 : (lo <= qr)) (PreH31 : (ql <= hi)) (PreH32 : ((0 : Int) <= t)) (PreH33 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH34 : ((0 : Int) <= (Z.rem t 60))) (PreH35 : ((Z.rem t 60) < 60)) (PreH36 : (PeriodsOK arr)) (PreH37 : (CellsShaped cells)) (PreH38 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mt" ) )) # Int |->_)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (NodeFits (2 * v) lo (Z.quot (lo + hi) 2)) ” &&
  “ ((t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))) <= 400000) ” &&
  “ (TreeOK cells arr (2 * v) lo (Z.quot (lo + hi) 2)) ”
)

noncomputable def query_partial_solve_wit_6_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH8 : (t >= INT_MIN)) (PreH9 : (qr >= INT_MIN)) (PreH10 : (ql >= INT_MIN)) (PreH11 : (hi >= INT_MIN)) (PreH12 : (lo >= INT_MIN)) (PreH13 : (v >= INT_MIN)) (PreH14 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH15 : (ql <= (Z.quot (lo + hi) 2))) (PreH16 : (qr > (Z.quot (lo + hi) 2))) (PreH17 : (ql > lo)) (PreH18 : (NodeFits v lo hi)) (PreH19 : (1 <= v)) (PreH20 : (v < 400020)) (PreH21 : (1 <= lo)) (PreH22 : (lo <= hi)) (PreH23 : (hi <= n)) (PreH24 : (n = ((@Zlength Int) (arr)))) (PreH25 : (1 <= n)) (PreH26 : (n <= 100000)) (PreH27 : (1 <= ql)) (PreH28 : (ql <= qr)) (PreH29 : (qr <= n)) (PreH30 : (lo <= qr)) (PreH31 : (ql <= hi)) (PreH32 : ((0 : Int) <= t)) (PreH33 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH34 : ((0 : Int) <= (Z.rem t 60))) (PreH35 : ((Z.rem t 60) < 60)) (PreH36 : (PeriodsOK arr)) (PreH37 : (CellsShaped cells)) (PreH38 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mt" ) )) # Int |->_)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (NodeFits (2 * v) lo (Z.quot (lo + hi) 2)) ”

noncomputable def query_partial_solve_wit_6_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH8 : (t >= INT_MIN)) (PreH9 : (qr >= INT_MIN)) (PreH10 : (ql >= INT_MIN)) (PreH11 : (hi >= INT_MIN)) (PreH12 : (lo >= INT_MIN)) (PreH13 : (v >= INT_MIN)) (PreH14 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH15 : (ql <= (Z.quot (lo + hi) 2))) (PreH16 : (qr > (Z.quot (lo + hi) 2))) (PreH17 : (ql > lo)) (PreH18 : (NodeFits v lo hi)) (PreH19 : (1 <= v)) (PreH20 : (v < 400020)) (PreH21 : (1 <= lo)) (PreH22 : (lo <= hi)) (PreH23 : (hi <= n)) (PreH24 : (n = ((@Zlength Int) (arr)))) (PreH25 : (1 <= n)) (PreH26 : (n <= 100000)) (PreH27 : (1 <= ql)) (PreH28 : (ql <= qr)) (PreH29 : (qr <= n)) (PreH30 : (lo <= qr)) (PreH31 : (ql <= hi)) (PreH32 : ((0 : Int) <= t)) (PreH33 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH34 : ((0 : Int) <= (Z.rem t 60))) (PreH35 : ((Z.rem t 60) < 60)) (PreH36 : (PeriodsOK arr)) (PreH37 : (CellsShaped cells)) (PreH38 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mt" ) )) # Int |->_)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))) <= 400000) ”

noncomputable def query_partial_solve_wit_6_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH8 : (t >= INT_MIN)) (PreH9 : (qr >= INT_MIN)) (PreH10 : (ql >= INT_MIN)) (PreH11 : (hi >= INT_MIN)) (PreH12 : (lo >= INT_MIN)) (PreH13 : (v >= INT_MIN)) (PreH14 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH15 : (ql <= (Z.quot (lo + hi) 2))) (PreH16 : (qr > (Z.quot (lo + hi) 2))) (PreH17 : (ql > lo)) (PreH18 : (NodeFits v lo hi)) (PreH19 : (1 <= v)) (PreH20 : (v < 400020)) (PreH21 : (1 <= lo)) (PreH22 : (lo <= hi)) (PreH23 : (hi <= n)) (PreH24 : (n = ((@Zlength Int) (arr)))) (PreH25 : (1 <= n)) (PreH26 : (n <= 100000)) (PreH27 : (1 <= ql)) (PreH28 : (ql <= qr)) (PreH29 : (qr <= n)) (PreH30 : (lo <= qr)) (PreH31 : (ql <= hi)) (PreH32 : ((0 : Int) <= t)) (PreH33 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH34 : ((0 : Int) <= (Z.rem t 60))) (PreH35 : ((Z.rem t 60) < 60)) (PreH36 : (PeriodsOK arr)) (PreH37 : (CellsShaped cells)) (PreH38 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mt" ) )) # Int |->_)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (TreeOK cells arr (2 * v) lo (Z.quot (lo + hi) 2)) ”

noncomputable def query_partial_solve_wit_6_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (ql <= (Z.quot (lo + hi) 2))) (PreH2 : (qr > (Z.quot (lo + hi) 2))) (PreH3 : (ql > lo)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= hi)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= ql)) (PreH14 : (ql <= qr)) (PreH15 : (qr <= n)) (PreH16 : (lo <= qr)) (PreH17 : (ql <= hi)) (PreH18 : ((0 : Int) <= t)) (PreH19 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH20 : ((0 : Int) <= (Z.rem t 60))) (PreH21 : ((Z.rem t 60) < 60)) (PreH22 : (PeriodsOK arr)) (PreH23 : (CellsShaped cells)) (PreH24 : (TreeOK cells arr v lo hi)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (NodeFits (2 * v) lo (Z.quot (lo + hi) 2)) ” &&
  “ ((Z.quot (lo + hi) 2) <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= ql) ” &&
  “ (ql <= qr) ” &&
  “ (qr <= n) ” &&
  “ (lo <= qr) ” &&
  “ (ql <= (Z.quot (lo + hi) 2)) ” &&
  “ ((0 : Int) <= t) ” &&
  “ ((t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))) <= 400000) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cells) ” &&
  “ (TreeOK cells arr (2 * v) lo (Z.quot (lo + hi) 2)) ” &&
  “ (ql <= (Z.quot (lo + hi) 2)) ” &&
  “ (qr > (Z.quot (lo + hi) 2)) ” &&
  “ (ql > lo) ” &&
  “ (NodeFits v lo hi) ” &&
  “ (1 <= v) ” &&
  “ (v < 400020) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= ql) ” &&
  “ (ql <= qr) ” &&
  “ (qr <= n) ” &&
  “ (lo <= qr) ” &&
  “ (ql <= hi) ” &&
  “ ((0 : Int) <= t) ” &&
  “ ((t + (2 * ((hi - lo) + 1))) <= 400000) ” &&
  “ ((0 : Int) <= (Z.rem t 60)) ” &&
  “ ((Z.rem t 60) < 60) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cells) ” &&
  “ (TreeOK cells arr v lo hi) ”
  &&  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)

noncomputable def query_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  query_partial_solve_wit_6_pure (programVariables := programVariables) -> query_partial_solve_wit_6_aux (programVariables := programVariables)

noncomputable def query_partial_solve_wit_7_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (ql <= (Z.quot (lo + hi) 2))) (PreH2 : (qr > (Z.quot (lo + hi) 2))) (PreH3 : (hi > qr)) (PreH4 : (ql <= lo)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= hi)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Int) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (1 <= ql)) (PreH15 : (ql <= qr)) (PreH16 : (qr <= n)) (PreH17 : (lo <= qr)) (PreH18 : (ql <= hi)) (PreH19 : ((0 : Int) <= t)) (PreH20 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH21 : ((0 : Int) <= (Z.rem t 60))) (PreH22 : ((Z.rem t 60) < 60)) (PreH23 : (PeriodsOK arr)) (PreH24 : (CellsShaped cells)) (PreH25 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mt" ) )) # Int |->_)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (TreeOK cells arr (2 * v) lo (Z.quot (lo + hi) 2)) ” &&
  “ (NodeFits (2 * v) lo (Z.quot (lo + hi) 2)) ”
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH8 : (t >= INT_MIN)) (PreH9 : (qr >= INT_MIN)) (PreH10 : (ql >= INT_MIN)) (PreH11 : (hi >= INT_MIN)) (PreH12 : (lo >= INT_MIN)) (PreH13 : (v >= INT_MIN)) (PreH14 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH15 : (ql <= (Z.quot (lo + hi) 2))) (PreH16 : (qr > (Z.quot (lo + hi) 2))) (PreH17 : (hi > qr)) (PreH18 : (ql <= lo)) (PreH19 : (NodeFits v lo hi)) (PreH20 : (1 <= v)) (PreH21 : (v < 400020)) (PreH22 : (1 <= lo)) (PreH23 : (lo <= hi)) (PreH24 : (hi <= n)) (PreH25 : (n = ((@Zlength Int) (arr)))) (PreH26 : (1 <= n)) (PreH27 : (n <= 100000)) (PreH28 : (1 <= ql)) (PreH29 : (ql <= qr)) (PreH30 : (qr <= n)) (PreH31 : (lo <= qr)) (PreH32 : (ql <= hi)) (PreH33 : ((0 : Int) <= t)) (PreH34 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH35 : ((0 : Int) <= (Z.rem t 60))) (PreH36 : ((Z.rem t 60) < 60)) (PreH37 : (PeriodsOK arr)) (PreH38 : (CellsShaped cells)) (PreH39 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mt" ) )) # Int |->_)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (NodeFits (2 * v) lo (Z.quot (lo + hi) 2)) ” &&
  “ (TreeOK cells arr (2 * v) lo (Z.quot (lo + hi) 2)) ”
)

noncomputable def query_partial_solve_wit_7_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH8 : (t >= INT_MIN)) (PreH9 : (qr >= INT_MIN)) (PreH10 : (ql >= INT_MIN)) (PreH11 : (hi >= INT_MIN)) (PreH12 : (lo >= INT_MIN)) (PreH13 : (v >= INT_MIN)) (PreH14 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH15 : (ql <= (Z.quot (lo + hi) 2))) (PreH16 : (qr > (Z.quot (lo + hi) 2))) (PreH17 : (hi > qr)) (PreH18 : (ql <= lo)) (PreH19 : (NodeFits v lo hi)) (PreH20 : (1 <= v)) (PreH21 : (v < 400020)) (PreH22 : (1 <= lo)) (PreH23 : (lo <= hi)) (PreH24 : (hi <= n)) (PreH25 : (n = ((@Zlength Int) (arr)))) (PreH26 : (1 <= n)) (PreH27 : (n <= 100000)) (PreH28 : (1 <= ql)) (PreH29 : (ql <= qr)) (PreH30 : (qr <= n)) (PreH31 : (lo <= qr)) (PreH32 : (ql <= hi)) (PreH33 : ((0 : Int) <= t)) (PreH34 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH35 : ((0 : Int) <= (Z.rem t 60))) (PreH36 : ((Z.rem t 60) < 60)) (PreH37 : (PeriodsOK arr)) (PreH38 : (CellsShaped cells)) (PreH39 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mt" ) )) # Int |->_)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (NodeFits (2 * v) lo (Z.quot (lo + hi) 2)) ”

noncomputable def query_partial_solve_wit_7_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH8 : (t >= INT_MIN)) (PreH9 : (qr >= INT_MIN)) (PreH10 : (ql >= INT_MIN)) (PreH11 : (hi >= INT_MIN)) (PreH12 : (lo >= INT_MIN)) (PreH13 : (v >= INT_MIN)) (PreH14 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH15 : (ql <= (Z.quot (lo + hi) 2))) (PreH16 : (qr > (Z.quot (lo + hi) 2))) (PreH17 : (hi > qr)) (PreH18 : (ql <= lo)) (PreH19 : (NodeFits v lo hi)) (PreH20 : (1 <= v)) (PreH21 : (v < 400020)) (PreH22 : (1 <= lo)) (PreH23 : (lo <= hi)) (PreH24 : (hi <= n)) (PreH25 : (n = ((@Zlength Int) (arr)))) (PreH26 : (1 <= n)) (PreH27 : (n <= 100000)) (PreH28 : (1 <= ql)) (PreH29 : (ql <= qr)) (PreH30 : (qr <= n)) (PreH31 : (lo <= qr)) (PreH32 : (ql <= hi)) (PreH33 : ((0 : Int) <= t)) (PreH34 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH35 : ((0 : Int) <= (Z.rem t 60))) (PreH36 : ((Z.rem t 60) < 60)) (PreH37 : (PeriodsOK arr)) (PreH38 : (CellsShaped cells)) (PreH39 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mt" ) )) # Int |->_)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (TreeOK cells arr (2 * v) lo (Z.quot (lo + hi) 2)) ”

noncomputable def query_partial_solve_wit_7_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (ql <= (Z.quot (lo + hi) 2))) (PreH2 : (qr > (Z.quot (lo + hi) 2))) (PreH3 : (hi > qr)) (PreH4 : (ql <= lo)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= hi)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Int) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (1 <= ql)) (PreH15 : (ql <= qr)) (PreH16 : (qr <= n)) (PreH17 : (lo <= qr)) (PreH18 : (ql <= hi)) (PreH19 : ((0 : Int) <= t)) (PreH20 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH21 : ((0 : Int) <= (Z.rem t 60))) (PreH22 : ((Z.rem t 60) < 60)) (PreH23 : (PeriodsOK arr)) (PreH24 : (CellsShaped cells)) (PreH25 : (TreeOK cells arr v lo hi)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (NodeFits (2 * v) lo (Z.quot (lo + hi) 2)) ” &&
  “ ((Z.quot (lo + hi) 2) <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= ql) ” &&
  “ (ql <= qr) ” &&
  “ (qr <= n) ” &&
  “ (lo <= qr) ” &&
  “ (ql <= (Z.quot (lo + hi) 2)) ” &&
  “ ((0 : Int) <= t) ” &&
  “ ((t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))) <= 400000) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cells) ” &&
  “ (TreeOK cells arr (2 * v) lo (Z.quot (lo + hi) 2)) ” &&
  “ (ql <= (Z.quot (lo + hi) 2)) ” &&
  “ (qr > (Z.quot (lo + hi) 2)) ” &&
  “ (hi > qr) ” &&
  “ (ql <= lo) ” &&
  “ (NodeFits v lo hi) ” &&
  “ (1 <= v) ” &&
  “ (v < 400020) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= ql) ” &&
  “ (ql <= qr) ” &&
  “ (qr <= n) ” &&
  “ (lo <= qr) ” &&
  “ (ql <= hi) ” &&
  “ ((0 : Int) <= t) ” &&
  “ ((t + (2 * ((hi - lo) + 1))) <= 400000) ” &&
  “ ((0 : Int) <= (Z.rem t 60)) ” &&
  “ ((Z.rem t 60) < 60) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cells) ” &&
  “ (TreeOK cells arr v lo hi) ”
  &&  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)

noncomputable def query_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  query_partial_solve_wit_7_pure (programVariables := programVariables) -> query_partial_solve_wit_7_aux (programVariables := programVariables)

noncomputable def query_partial_solve_wit_8_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (lo) ((Z.quot (lo + hi) 2)) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))))) (PreH4 : (ql <= (Z.quot (lo + hi) 2))) (PreH5 : (qr > (Z.quot (lo + hi) 2))) (PreH6 : (ql > lo)) (PreH7 : (NodeFits v lo hi)) (PreH8 : (1 <= v)) (PreH9 : (v < 400020)) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : (n = ((@Zlength Int) (arr)))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (1 <= ql)) (PreH17 : (ql <= qr)) (PreH18 : (qr <= n)) (PreH19 : (lo <= qr)) (PreH20 : (ql <= hi)) (PreH21 : ((0 : Int) <= t)) (PreH22 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH23 : ((0 : Int) <= (Z.rem t 60))) (PreH24 : ((Z.rem t 60) < 60)) (PreH25 : (PeriodsOK arr)) (PreH26 : (CellsShaped cells)) (PreH27 : (TreeOK cells arr v lo hi)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
  ** ((( &( "mt" ) )) # Int |-> (retval))
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
|--
  “ (TreeOK cells arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ” &&
  “ (NodeFits ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ”
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) ,
forall (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH8 : (retval <= INT_MAX)) (PreH9 : (t >= INT_MIN)) (PreH10 : (qr >= INT_MIN)) (PreH11 : (ql >= INT_MIN)) (PreH12 : (hi >= INT_MIN)) (PreH13 : (lo >= INT_MIN)) (PreH14 : (v >= INT_MIN)) (PreH15 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH16 : (retval >= INT_MIN)) (PreH17 : (retval = (cross ((QuerySlice (arr) (lo) ((Z.quot (lo + hi) 2)) (ql) (qr))) (t)))) (PreH18 : (t <= retval)) (PreH19 : (retval <= (t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))))) (PreH20 : (ql <= (Z.quot (lo + hi) 2))) (PreH21 : (qr > (Z.quot (lo + hi) 2))) (PreH22 : (ql > lo)) (PreH23 : (NodeFits v lo hi)) (PreH24 : (1 <= v)) (PreH25 : (v < 400020)) (PreH26 : (1 <= lo)) (PreH27 : (lo <= hi)) (PreH28 : (hi <= n)) (PreH29 : (n = ((@Zlength Int) (arr)))) (PreH30 : (1 <= n)) (PreH31 : (n <= 100000)) (PreH32 : (1 <= ql)) (PreH33 : (ql <= qr)) (PreH34 : (qr <= n)) (PreH35 : (lo <= qr)) (PreH36 : (ql <= hi)) (PreH37 : ((0 : Int) <= t)) (PreH38 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH39 : ((0 : Int) <= (Z.rem t 60))) (PreH40 : ((Z.rem t 60) < 60)) (PreH41 : (PeriodsOK arr)) (PreH42 : (CellsShaped cells)) (PreH43 : (TreeOK cells arr v lo hi)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
  ** ((( &( "mt" ) )) # Int |-> (retval))
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
|--
  “ (NodeFits ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ” &&
  “ (TreeOK cells arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ”
)

noncomputable def query_partial_solve_wit_8_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) ,
forall (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH8 : (retval <= INT_MAX)) (PreH9 : (t >= INT_MIN)) (PreH10 : (qr >= INT_MIN)) (PreH11 : (ql >= INT_MIN)) (PreH12 : (hi >= INT_MIN)) (PreH13 : (lo >= INT_MIN)) (PreH14 : (v >= INT_MIN)) (PreH15 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH16 : (retval >= INT_MIN)) (PreH17 : (retval = (cross ((QuerySlice (arr) (lo) ((Z.quot (lo + hi) 2)) (ql) (qr))) (t)))) (PreH18 : (t <= retval)) (PreH19 : (retval <= (t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))))) (PreH20 : (ql <= (Z.quot (lo + hi) 2))) (PreH21 : (qr > (Z.quot (lo + hi) 2))) (PreH22 : (ql > lo)) (PreH23 : (NodeFits v lo hi)) (PreH24 : (1 <= v)) (PreH25 : (v < 400020)) (PreH26 : (1 <= lo)) (PreH27 : (lo <= hi)) (PreH28 : (hi <= n)) (PreH29 : (n = ((@Zlength Int) (arr)))) (PreH30 : (1 <= n)) (PreH31 : (n <= 100000)) (PreH32 : (1 <= ql)) (PreH33 : (ql <= qr)) (PreH34 : (qr <= n)) (PreH35 : (lo <= qr)) (PreH36 : (ql <= hi)) (PreH37 : ((0 : Int) <= t)) (PreH38 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH39 : ((0 : Int) <= (Z.rem t 60))) (PreH40 : ((Z.rem t 60) < 60)) (PreH41 : (PeriodsOK arr)) (PreH42 : (CellsShaped cells)) (PreH43 : (TreeOK cells arr v lo hi)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
  ** ((( &( "mt" ) )) # Int |-> (retval))
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
|--
  “ (NodeFits ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ”

noncomputable def query_partial_solve_wit_8_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) ,
forall (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH8 : (retval <= INT_MAX)) (PreH9 : (t >= INT_MIN)) (PreH10 : (qr >= INT_MIN)) (PreH11 : (ql >= INT_MIN)) (PreH12 : (hi >= INT_MIN)) (PreH13 : (lo >= INT_MIN)) (PreH14 : (v >= INT_MIN)) (PreH15 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH16 : (retval >= INT_MIN)) (PreH17 : (retval = (cross ((QuerySlice (arr) (lo) ((Z.quot (lo + hi) 2)) (ql) (qr))) (t)))) (PreH18 : (t <= retval)) (PreH19 : (retval <= (t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))))) (PreH20 : (ql <= (Z.quot (lo + hi) 2))) (PreH21 : (qr > (Z.quot (lo + hi) 2))) (PreH22 : (ql > lo)) (PreH23 : (NodeFits v lo hi)) (PreH24 : (1 <= v)) (PreH25 : (v < 400020)) (PreH26 : (1 <= lo)) (PreH27 : (lo <= hi)) (PreH28 : (hi <= n)) (PreH29 : (n = ((@Zlength Int) (arr)))) (PreH30 : (1 <= n)) (PreH31 : (n <= 100000)) (PreH32 : (1 <= ql)) (PreH33 : (ql <= qr)) (PreH34 : (qr <= n)) (PreH35 : (lo <= qr)) (PreH36 : (ql <= hi)) (PreH37 : ((0 : Int) <= t)) (PreH38 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH39 : ((0 : Int) <= (Z.rem t 60))) (PreH40 : ((Z.rem t 60) < 60)) (PreH41 : (PeriodsOK arr)) (PreH42 : (CellsShaped cells)) (PreH43 : (TreeOK cells arr v lo hi)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
  ** ((( &( "mt" ) )) # Int |-> (retval))
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
|--
  “ (TreeOK cells arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ”

noncomputable def query_partial_solve_wit_8_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (lo) ((Z.quot (lo + hi) 2)) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))))) (PreH4 : (ql <= (Z.quot (lo + hi) 2))) (PreH5 : (qr > (Z.quot (lo + hi) 2))) (PreH6 : (ql > lo)) (PreH7 : (NodeFits v lo hi)) (PreH8 : (1 <= v)) (PreH9 : (v < 400020)) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : (n = ((@Zlength Int) (arr)))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (1 <= ql)) (PreH17 : (ql <= qr)) (PreH18 : (qr <= n)) (PreH19 : (lo <= qr)) (PreH20 : (ql <= hi)) (PreH21 : ((0 : Int) <= t)) (PreH22 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH23 : ((0 : Int) <= (Z.rem t 60))) (PreH24 : ((Z.rem t 60) < 60)) (PreH25 : (PeriodsOK arr)) (PreH26 : (CellsShaped cells)) (PreH27 : (TreeOK cells arr v lo hi)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (NodeFits ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ” &&
  “ (hi <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= ql) ” &&
  “ (ql <= qr) ” &&
  “ (qr <= n) ” &&
  “ (((Z.quot (lo + hi) 2) + 1) <= qr) ” &&
  “ (ql <= hi) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ ((retval + (2 * ((hi - ((Z.quot (lo + hi) 2) + 1)) + 1))) <= 400000) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cells) ” &&
  “ (TreeOK cells arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ” &&
  “ (retval = (cross ((QuerySlice (arr) (lo) ((Z.quot (lo + hi) 2)) (ql) (qr))) (t))) ” &&
  “ (t <= retval) ” &&
  “ (retval <= (t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1)))) ” &&
  “ (ql <= (Z.quot (lo + hi) 2)) ” &&
  “ (qr > (Z.quot (lo + hi) 2)) ” &&
  “ (ql > lo) ” &&
  “ (NodeFits v lo hi) ” &&
  “ (1 <= v) ” &&
  “ (v < 400020) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= ql) ” &&
  “ (ql <= qr) ” &&
  “ (qr <= n) ” &&
  “ (lo <= qr) ” &&
  “ (ql <= hi) ” &&
  “ ((0 : Int) <= t) ” &&
  “ ((t + (2 * ((hi - lo) + 1))) <= 400000) ” &&
  “ ((0 : Int) <= (Z.rem t 60)) ” &&
  “ ((Z.rem t 60) < 60) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cells) ” &&
  “ (TreeOK cells arr v lo hi) ”
  &&  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)

noncomputable def query_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  query_partial_solve_wit_8_pure (programVariables := programVariables) -> query_partial_solve_wit_8_aux (programVariables := programVariables)

noncomputable def query_partial_solve_wit_9_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (lo) ((Z.quot (lo + hi) 2)) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))))) (PreH4 : (ql <= (Z.quot (lo + hi) 2))) (PreH5 : (qr > (Z.quot (lo + hi) 2))) (PreH6 : (hi > qr)) (PreH7 : (ql <= lo)) (PreH8 : (NodeFits v lo hi)) (PreH9 : (1 <= v)) (PreH10 : (v < 400020)) (PreH11 : (1 <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi <= n)) (PreH14 : (n = ((@Zlength Int) (arr)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (1 <= ql)) (PreH18 : (ql <= qr)) (PreH19 : (qr <= n)) (PreH20 : (lo <= qr)) (PreH21 : (ql <= hi)) (PreH22 : ((0 : Int) <= t)) (PreH23 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH24 : ((0 : Int) <= (Z.rem t 60))) (PreH25 : ((Z.rem t 60) < 60)) (PreH26 : (PeriodsOK arr)) (PreH27 : (CellsShaped cells)) (PreH28 : (TreeOK cells arr v lo hi)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
  ** ((( &( "mt" ) )) # Int |-> (retval))
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
|--
  “ (TreeOK cells arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ” &&
  “ (NodeFits ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ”
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) ,
forall (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH8 : (retval <= INT_MAX)) (PreH9 : (t >= INT_MIN)) (PreH10 : (qr >= INT_MIN)) (PreH11 : (ql >= INT_MIN)) (PreH12 : (hi >= INT_MIN)) (PreH13 : (lo >= INT_MIN)) (PreH14 : (v >= INT_MIN)) (PreH15 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH16 : (retval >= INT_MIN)) (PreH17 : (retval = (cross ((QuerySlice (arr) (lo) ((Z.quot (lo + hi) 2)) (ql) (qr))) (t)))) (PreH18 : (t <= retval)) (PreH19 : (retval <= (t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))))) (PreH20 : (ql <= (Z.quot (lo + hi) 2))) (PreH21 : (qr > (Z.quot (lo + hi) 2))) (PreH22 : (hi > qr)) (PreH23 : (ql <= lo)) (PreH24 : (NodeFits v lo hi)) (PreH25 : (1 <= v)) (PreH26 : (v < 400020)) (PreH27 : (1 <= lo)) (PreH28 : (lo <= hi)) (PreH29 : (hi <= n)) (PreH30 : (n = ((@Zlength Int) (arr)))) (PreH31 : (1 <= n)) (PreH32 : (n <= 100000)) (PreH33 : (1 <= ql)) (PreH34 : (ql <= qr)) (PreH35 : (qr <= n)) (PreH36 : (lo <= qr)) (PreH37 : (ql <= hi)) (PreH38 : ((0 : Int) <= t)) (PreH39 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH40 : ((0 : Int) <= (Z.rem t 60))) (PreH41 : ((Z.rem t 60) < 60)) (PreH42 : (PeriodsOK arr)) (PreH43 : (CellsShaped cells)) (PreH44 : (TreeOK cells arr v lo hi)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
  ** ((( &( "mt" ) )) # Int |-> (retval))
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
|--
  “ (NodeFits ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ” &&
  “ (TreeOK cells arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ”
)

noncomputable def query_partial_solve_wit_9_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) ,
forall (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH8 : (retval <= INT_MAX)) (PreH9 : (t >= INT_MIN)) (PreH10 : (qr >= INT_MIN)) (PreH11 : (ql >= INT_MIN)) (PreH12 : (hi >= INT_MIN)) (PreH13 : (lo >= INT_MIN)) (PreH14 : (v >= INT_MIN)) (PreH15 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH16 : (retval >= INT_MIN)) (PreH17 : (retval = (cross ((QuerySlice (arr) (lo) ((Z.quot (lo + hi) 2)) (ql) (qr))) (t)))) (PreH18 : (t <= retval)) (PreH19 : (retval <= (t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))))) (PreH20 : (ql <= (Z.quot (lo + hi) 2))) (PreH21 : (qr > (Z.quot (lo + hi) 2))) (PreH22 : (hi > qr)) (PreH23 : (ql <= lo)) (PreH24 : (NodeFits v lo hi)) (PreH25 : (1 <= v)) (PreH26 : (v < 400020)) (PreH27 : (1 <= lo)) (PreH28 : (lo <= hi)) (PreH29 : (hi <= n)) (PreH30 : (n = ((@Zlength Int) (arr)))) (PreH31 : (1 <= n)) (PreH32 : (n <= 100000)) (PreH33 : (1 <= ql)) (PreH34 : (ql <= qr)) (PreH35 : (qr <= n)) (PreH36 : (lo <= qr)) (PreH37 : (ql <= hi)) (PreH38 : ((0 : Int) <= t)) (PreH39 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH40 : ((0 : Int) <= (Z.rem t 60))) (PreH41 : ((Z.rem t 60) < 60)) (PreH42 : (PeriodsOK arr)) (PreH43 : (CellsShaped cells)) (PreH44 : (TreeOK cells arr v lo hi)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
  ** ((( &( "mt" ) )) # Int |-> (retval))
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
|--
  “ (NodeFits ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ”

noncomputable def query_partial_solve_wit_9_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) ,
forall (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH8 : (retval <= INT_MAX)) (PreH9 : (t >= INT_MIN)) (PreH10 : (qr >= INT_MIN)) (PreH11 : (ql >= INT_MIN)) (PreH12 : (hi >= INT_MIN)) (PreH13 : (lo >= INT_MIN)) (PreH14 : (v >= INT_MIN)) (PreH15 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH16 : (retval >= INT_MIN)) (PreH17 : (retval = (cross ((QuerySlice (arr) (lo) ((Z.quot (lo + hi) 2)) (ql) (qr))) (t)))) (PreH18 : (t <= retval)) (PreH19 : (retval <= (t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))))) (PreH20 : (ql <= (Z.quot (lo + hi) 2))) (PreH21 : (qr > (Z.quot (lo + hi) 2))) (PreH22 : (hi > qr)) (PreH23 : (ql <= lo)) (PreH24 : (NodeFits v lo hi)) (PreH25 : (1 <= v)) (PreH26 : (v < 400020)) (PreH27 : (1 <= lo)) (PreH28 : (lo <= hi)) (PreH29 : (hi <= n)) (PreH30 : (n = ((@Zlength Int) (arr)))) (PreH31 : (1 <= n)) (PreH32 : (n <= 100000)) (PreH33 : (1 <= ql)) (PreH34 : (ql <= qr)) (PreH35 : (qr <= n)) (PreH36 : (lo <= qr)) (PreH37 : (ql <= hi)) (PreH38 : ((0 : Int) <= t)) (PreH39 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH40 : ((0 : Int) <= (Z.rem t 60))) (PreH41 : ((Z.rem t 60) < 60)) (PreH42 : (PeriodsOK arr)) (PreH43 : (CellsShaped cells)) (PreH44 : (TreeOK cells arr v lo hi)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
  ** ((( &( "mt" ) )) # Int |-> (retval))
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
|--
  “ (TreeOK cells arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ”

noncomputable def query_partial_solve_wit_9_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (lo) ((Z.quot (lo + hi) 2)) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))))) (PreH4 : (ql <= (Z.quot (lo + hi) 2))) (PreH5 : (qr > (Z.quot (lo + hi) 2))) (PreH6 : (hi > qr)) (PreH7 : (ql <= lo)) (PreH8 : (NodeFits v lo hi)) (PreH9 : (1 <= v)) (PreH10 : (v < 400020)) (PreH11 : (1 <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi <= n)) (PreH14 : (n = ((@Zlength Int) (arr)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (1 <= ql)) (PreH18 : (ql <= qr)) (PreH19 : (qr <= n)) (PreH20 : (lo <= qr)) (PreH21 : (ql <= hi)) (PreH22 : ((0 : Int) <= t)) (PreH23 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH24 : ((0 : Int) <= (Z.rem t 60))) (PreH25 : ((Z.rem t 60) < 60)) (PreH26 : (PeriodsOK arr)) (PreH27 : (CellsShaped cells)) (PreH28 : (TreeOK cells arr v lo hi)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (NodeFits ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ” &&
  “ (hi <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= ql) ” &&
  “ (ql <= qr) ” &&
  “ (qr <= n) ” &&
  “ (((Z.quot (lo + hi) 2) + 1) <= qr) ” &&
  “ (ql <= hi) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ ((retval + (2 * ((hi - ((Z.quot (lo + hi) 2) + 1)) + 1))) <= 400000) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cells) ” &&
  “ (TreeOK cells arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ” &&
  “ (retval = (cross ((QuerySlice (arr) (lo) ((Z.quot (lo + hi) 2)) (ql) (qr))) (t))) ” &&
  “ (t <= retval) ” &&
  “ (retval <= (t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1)))) ” &&
  “ (ql <= (Z.quot (lo + hi) 2)) ” &&
  “ (qr > (Z.quot (lo + hi) 2)) ” &&
  “ (hi > qr) ” &&
  “ (ql <= lo) ” &&
  “ (NodeFits v lo hi) ” &&
  “ (1 <= v) ” &&
  “ (v < 400020) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= ql) ” &&
  “ (ql <= qr) ” &&
  “ (qr <= n) ” &&
  “ (lo <= qr) ” &&
  “ (ql <= hi) ” &&
  “ ((0 : Int) <= t) ” &&
  “ ((t + (2 * ((hi - lo) + 1))) <= 400000) ” &&
  “ ((0 : Int) <= (Z.rem t 60)) ” &&
  “ ((Z.rem t 60) < 60) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cells) ” &&
  “ (TreeOK cells arr v lo hi) ”
  &&  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)

noncomputable def query_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  query_partial_solve_wit_9_pure (programVariables := programVariables) -> query_partial_solve_wit_9_aux (programVariables := programVariables)

noncomputable def solver_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (cells0 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (periods)))) (PreH5 : (1 <= q)) (PreH6 : (q <= 100000)) (PreH7 : (q = ((@Zlength Int) (kinds)))) (PreH8 : (((@Zlength Int) (xs)) = q)) (PreH9 : (((@Zlength Int) (ys)) = q)) (PreH10 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((2 <= (Znth i periods (0 : Int))) ∧ ((Znth i periods (0 : Int)) <= 6)))) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < q)) -> (((@Znth ((Int × Int) × Int)) (i) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth i kinds (0 : Int))) ((Znth i xs (0 : Int))))) ((Znth i ys (0 : Int))))))) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < q)) -> ((((((Znth i kinds (0 : Int)) = 65) ∧ (1 <= (Znth i xs (0 : Int)))) ∧ ((Znth i xs (0 : Int)) < (Znth i ys (0 : Int)))) ∧ ((Znth i ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth i kinds (0 : Int)) = 67) ∧ (1 <= (Znth i xs (0 : Int)))) ∧ ((Znth i xs (0 : Int)) <= n)) ∧ (2 <= (Znth i ys (0 : Int)))) ∧ ((Znth i ys (0 : Int)) <= 6))))) ,
  ((( &( "i" ) )) # Int |->_)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "type" ) )) # Ptr |-> (type))
  ** ((( &( "qx" ) )) # Ptr |-> (qx))
  ** ((( &( "qy" ) )) # Ptr |-> (qy))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.seg a 1 (n + 1) periods)
  ** (charArray.full type q kinds)
  ** (intArray.full qx q xs)
  ** (intArray.full qy q ys)
  ** (intArray.undef_full out q)
  ** (intArray.undef_seg ( &( "a_" ) ) 1 (n + 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (copied : (List Int)) (cells0 : (List (List (Option Int)))) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= q)) (PreH5 : (q <= 100000)) (PreH6 : (((@Zlength Int) (periods)) = n)) (PreH7 : (((@Zlength Int) (kinds)) = q)) (PreH8 : (((@Zlength Int) (xs)) = q)) (PreH9 : (((@Zlength Int) (ys)) = q)) (PreH10 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH12 : (PeriodsOK periods)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1))) (PreH17 : (copied = (NodeSlice (periods) (1) ((i - 1))))) (PreH18 : (CellsShaped cells0)) ,
  (intArray.seg ( &( "a_" ) ) 1 (i + 1) (copied ++ ((Znth (i - 1) periods (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "a_" ) ) (i + 1) (n + 1))
  ** (intArray.seg a 1 (n + 1) periods)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "type" ) )) # Ptr |-> (type))
  ** ((( &( "qx" ) )) # Ptr |-> (qx))
  ** ((( &( "qy" ) )) # Ptr |-> (qy))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full type q kinds)
  ** (intArray.full qx q xs)
  ** (intArray.full qy q ys)
  ** (intArray.undef_full out q)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (copied : (List Int)) (cells0 : (List (List (Option Int)))) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= q)) (PreH5 : (q <= 100000)) (PreH6 : (((@Zlength Int) (periods)) = n)) (PreH7 : (((@Zlength Int) (kinds)) = q)) (PreH8 : (((@Zlength Int) (xs)) = q)) (PreH9 : (((@Zlength Int) (ys)) = q)) (PreH10 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH12 : (PeriodsOK periods)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1))) (PreH17 : (copied = (NodeSlice (periods) (1) ((i - 1))))) (PreH18 : (CellsShaped cells0)) ,
  (intArray.seg ( &( "a_" ) ) 1 (i + 1) (copied ++ ((Znth (i - 1) periods (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "a_" ) ) (i + 1) (n + 1))
  ** (intArray.seg a 1 (n + 1) periods)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "type" ) )) # Ptr |-> (type))
  ** ((( &( "qx" ) )) # Ptr |-> (qx))
  ** ((( &( "qy" ) )) # Ptr |-> (qy))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full type q kinds)
  ** (intArray.full qx q xs)
  ** (intArray.full qy q ys)
  ** (intArray.undef_full out q)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (cells0 : (List (List (Option Int)))) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= q)) (PreH4 : (q <= 100000)) (PreH5 : (((@Zlength Int) (periods)) = n)) (PreH6 : (((@Zlength Int) (kinds)) = q)) (PreH7 : (((@Zlength Int) (xs)) = q)) (PreH8 : (((@Zlength Int) (ys)) = q)) (PreH9 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH11 : (PeriodsOK periods)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH14 : (CellsShaped cells0)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "type" ) )) # Ptr |-> (type))
  ** ((( &( "qx" ) )) # Ptr |-> (qx))
  ** ((( &( "qy" ) )) # Ptr |-> (qy))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.seg a 1 (n + 1) periods)
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) periods)
  ** (charArray.full type q kinds)
  ** (intArray.full qx q xs)
  ** (intArray.full qy q ys)
  ** (intArray.undef_full out q)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (cells0 : (List (List (Option Int)))) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= q)) (PreH4 : (q <= 100000)) (PreH5 : (((@Zlength Int) (periods)) = n)) (PreH6 : (((@Zlength Int) (kinds)) = q)) (PreH7 : (((@Zlength Int) (xs)) = q)) (PreH8 : (((@Zlength Int) (ys)) = q)) (PreH9 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH11 : (PeriodsOK periods)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH14 : (CellsShaped cells0)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "type" ) )) # Ptr |-> (type))
  ** ((( &( "qx" ) )) # Ptr |-> (qx))
  ** ((( &( "qy" ) )) # Ptr |-> (qy))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.seg a 1 (n + 1) periods)
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) periods)
  ** (charArray.full type q kinds)
  ** (intArray.full qx q xs)
  ** (intArray.full qy q ys)
  ** (intArray.undef_full out q)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (cells0 : (List (List (Option Int)))) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 periods 1 1 n)) (PreH3 : (CellsAgreeOutside 1 1 n cells0 cells1)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 100000)) (PreH8 : (((@Zlength Int) (periods)) = n)) (PreH9 : (((@Zlength Int) (kinds)) = q)) (PreH10 : (((@Zlength Int) (xs)) = q)) (PreH11 : (((@Zlength Int) (ys)) = q)) (PreH12 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH14 : (PeriodsOK periods)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH17 : (CellsShaped cells0)) ,
  ((( &( "nout" ) )) # Int |->_)
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) periods)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "type" ) )) # Ptr |-> (type))
  ** ((( &( "qx" ) )) # Ptr |-> (qx))
  ** ((( &( "qy" ) )) # Ptr |-> (qy))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.seg a 1 (n + 1) periods)
  ** (charArray.full type q kinds)
  ** (intArray.full qx q xs)
  ** (intArray.full qy q ys)
  ** (intArray.undef_full out q)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (cells0 : (List (List (Option Int)))) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 periods 1 1 n)) (PreH3 : (CellsAgreeOutside 1 1 n cells0 cells1)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 100000)) (PreH8 : (((@Zlength Int) (periods)) = n)) (PreH9 : (((@Zlength Int) (kinds)) = q)) (PreH10 : (((@Zlength Int) (xs)) = q)) (PreH11 : (((@Zlength Int) (ys)) = q)) (PreH12 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH14 : (PeriodsOK periods)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH17 : (CellsShaped cells0)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "nout" ) )) # Int |-> ((0 : Int)))
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) periods)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "type" ) )) # Ptr |-> (type))
  ** ((( &( "qx" ) )) # Ptr |-> (qx))
  ** ((( &( "qy" ) )) # Ptr |-> (qy))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.seg a 1 (n + 1) periods)
  ** (charArray.full type q kinds)
  ** (intArray.full qx q xs)
  ** (intArray.full qy q ys)
  ** (intArray.undef_full out q)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= q)) (PreH5 : (q <= 100000)) (PreH6 : (((@Zlength Int) (periods)) = n)) (PreH7 : (((@Zlength Int) (kinds)) = q)) (PreH8 : (((@Zlength Int) (xs)) = q)) (PreH9 : (((@Zlength Int) (ys)) = q)) (PreH10 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH12 : (PeriodsOK periods)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= q)) (PreH17 : ((0 : Int) <= nout)) (PreH18 : (nout <= i)) (PreH19 : (nout = (AskCount (queries) (i)))) (PreH20 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH21 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH22 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH23 : (((@Zlength Int) (arr)) = n)) (PreH24 : (PeriodsOK arr)) (PreH25 : (((@Zlength Int) (answers)) = nout)) (PreH26 : (CellsShaped cells)) (PreH27 : (TreeOK cells arr 1 1 n)) (PreH28 : (QueryStepsOK queries states i)) (PreH29 : (AnswersOK queries states answers i)) ,
  (charArray.full type q kinds)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "type" ) )) # Ptr |-> (type))
  ** ((( &( "qx" ) )) # Ptr |-> (qx))
  ** ((( &( "qy" ) )) # Ptr |-> (qy))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "nout" ) )) # Int |-> (nout))
  ** (intArray.seg a 1 (n + 1) periods)
  ** (intArray.full qx q xs)
  ** (intArray.full qy q ys)
  ** (intArray.full out nout answers)
  ** (intArray.undef_seg out nout q)
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (67 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 67) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) ,
forall (PreH1 : ((Znth i kinds (0 : Int)) = 67)) (PreH2 : (i < q)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= q)) (PreH6 : (q <= 100000)) (PreH7 : (((@Zlength Int) (periods)) = n)) (PreH8 : (((@Zlength Int) (kinds)) = q)) (PreH9 : (((@Zlength Int) (xs)) = q)) (PreH10 : (((@Zlength Int) (ys)) = q)) (PreH11 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH13 : (PeriodsOK periods)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= q)) (PreH18 : ((0 : Int) <= nout)) (PreH19 : (nout <= i)) (PreH20 : (nout = (AskCount (queries) (i)))) (PreH21 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH22 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH23 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH24 : (((@Zlength Int) (arr)) = n)) (PreH25 : (PeriodsOK arr)) (PreH26 : (((@Zlength Int) (answers)) = nout)) (PreH27 : (CellsShaped cells)) (PreH28 : (TreeOK cells arr 1 1 n)) (PreH29 : (QueryStepsOK queries states i)) (PreH30 : (AnswersOK queries states answers i)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) ((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr)))
  ** (intArray.full qy q ys)
  ** (intArray.full qx q xs)
  ** (charArray.full type q kinds)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "type" ) )) # Ptr |-> (type))
  ** ((( &( "qx" ) )) # Ptr |-> (qx))
  ** ((( &( "qy" ) )) # Ptr |-> (qy))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "nout" ) )) # Int |-> (nout))
  ** (intArray.seg a 1 (n + 1) periods)
  ** (intArray.full out nout answers)
  ** (intArray.undef_seg out nout q)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) ,
forall (PreH1 : ((Znth i kinds (0 : Int)) = 67)) (PreH2 : (i < q)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= q)) (PreH6 : (q <= 100000)) (PreH7 : (((@Zlength Int) (periods)) = n)) (PreH8 : (((@Zlength Int) (kinds)) = q)) (PreH9 : (((@Zlength Int) (xs)) = q)) (PreH10 : (((@Zlength Int) (ys)) = q)) (PreH11 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH13 : (PeriodsOK periods)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= q)) (PreH18 : ((0 : Int) <= nout)) (PreH19 : (nout <= i)) (PreH20 : (nout = (AskCount (queries) (i)))) (PreH21 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH22 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH23 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH24 : (((@Zlength Int) (arr)) = n)) (PreH25 : (PeriodsOK arr)) (PreH26 : (((@Zlength Int) (answers)) = nout)) (PreH27 : (CellsShaped cells)) (PreH28 : (TreeOK cells arr 1 1 n)) (PreH29 : (QueryStepsOK queries states i)) (PreH30 : (AnswersOK queries states answers i)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) ((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr)))
  ** (intArray.full qy q ys)
  ** (intArray.full qx q xs)
  ** (charArray.full type q kinds)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "type" ) )) # Ptr |-> (type))
  ** ((( &( "qx" ) )) # Ptr |-> (qx))
  ** ((( &( "qy" ) )) # Ptr |-> (qy))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "nout" ) )) # Int |-> (nout))
  ** (intArray.seg a 1 (n + 1) periods)
  ** (intArray.full out nout answers)
  ** (intArray.undef_seg out nout q)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) ,
forall (PreH1 : ((Znth i kinds (0 : Int)) ≠ 67)) (PreH2 : (i < q)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= q)) (PreH6 : (q <= 100000)) (PreH7 : (((@Zlength Int) (periods)) = n)) (PreH8 : (((@Zlength Int) (kinds)) = q)) (PreH9 : (((@Zlength Int) (xs)) = q)) (PreH10 : (((@Zlength Int) (ys)) = q)) (PreH11 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH13 : (PeriodsOK periods)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= q)) (PreH18 : ((0 : Int) <= nout)) (PreH19 : (nout <= i)) (PreH20 : (nout = (AskCount (queries) (i)))) (PreH21 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH22 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH23 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH24 : (((@Zlength Int) (arr)) = n)) (PreH25 : (PeriodsOK arr)) (PreH26 : (((@Zlength Int) (answers)) = nout)) (PreH27 : (CellsShaped cells)) (PreH28 : (TreeOK cells arr 1 1 n)) (PreH29 : (QueryStepsOK queries states i)) (PreH30 : (AnswersOK queries states answers i)) ,
  (intArray.full qy q ys)
  ** (intArray.full qx q xs)
  ** (charArray.full type q kinds)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "type" ) )) # Ptr |-> (type))
  ** ((( &( "qx" ) )) # Ptr |-> (qx))
  ** ((( &( "qy" ) )) # Ptr |-> (qy))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "nout" ) )) # Int |-> (nout))
  ** (intArray.seg a 1 (n + 1) periods)
  ** (intArray.full out nout answers)
  ** (intArray.undef_seg out nout q)
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (((Znth i ys (0 : Int)) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i ys (0 : Int)) - 1)) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) ,
forall (PreH1 : ((Znth i kinds (0 : Int)) ≠ 67)) (PreH2 : (i < q)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= q)) (PreH6 : (q <= 100000)) (PreH7 : (((@Zlength Int) (periods)) = n)) (PreH8 : (((@Zlength Int) (kinds)) = q)) (PreH9 : (((@Zlength Int) (xs)) = q)) (PreH10 : (((@Zlength Int) (ys)) = q)) (PreH11 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH13 : (PeriodsOK periods)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= q)) (PreH18 : ((0 : Int) <= nout)) (PreH19 : (nout <= i)) (PreH20 : (nout = (AskCount (queries) (i)))) (PreH21 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH22 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH23 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH24 : (((@Zlength Int) (arr)) = n)) (PreH25 : (PeriodsOK arr)) (PreH26 : (((@Zlength Int) (answers)) = nout)) (PreH27 : (CellsShaped cells)) (PreH28 : (TreeOK cells arr 1 1 n)) (PreH29 : (QueryStepsOK queries states i)) (PreH30 : (AnswersOK queries states answers i)) ,
  (charArray.full type q kinds)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "type" ) )) # Ptr |-> (type))
  ** ((( &( "qx" ) )) # Ptr |-> (qx))
  ** ((( &( "qy" ) )) # Ptr |-> (qy))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "nout" ) )) # Int |-> (nout))
  ** (intArray.seg a 1 (n + 1) periods)
  ** (intArray.full qx q xs)
  ** (intArray.full qy q ys)
  ** (intArray.full out nout answers)
  ** (intArray.undef_seg out nout q)
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) ,
forall (PreH1 : ((Znth i kinds (0 : Int)) ≠ 67)) (PreH2 : (i < q)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= q)) (PreH6 : (q <= 100000)) (PreH7 : (((@Zlength Int) (periods)) = n)) (PreH8 : (((@Zlength Int) (kinds)) = q)) (PreH9 : (((@Zlength Int) (xs)) = q)) (PreH10 : (((@Zlength Int) (ys)) = q)) (PreH11 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH13 : (PeriodsOK periods)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= q)) (PreH18 : ((0 : Int) <= nout)) (PreH19 : (nout <= i)) (PreH20 : (nout = (AskCount (queries) (i)))) (PreH21 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH22 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH23 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH24 : (((@Zlength Int) (arr)) = n)) (PreH25 : (PeriodsOK arr)) (PreH26 : (((@Zlength Int) (answers)) = nout)) (PreH27 : (CellsShaped cells)) (PreH28 : (TreeOK cells arr 1 1 n)) (PreH29 : (QueryStepsOK queries states i)) (PreH30 : (AnswersOK queries states answers i)) ,
  (charArray.full type q kinds)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "type" ) )) # Ptr |-> (type))
  ** ((( &( "qx" ) )) # Ptr |-> (qx))
  ** ((( &( "qy" ) )) # Ptr |-> (qy))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "nout" ) )) # Int |-> (nout))
  ** (intArray.seg a 1 (n + 1) periods)
  ** (intArray.full qx q xs)
  ** (intArray.full qy q ys)
  ** (intArray.full out nout answers)
  ** (intArray.undef_seg out nout q)
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) ,
forall (PreH1 : ((Znth i kinds (0 : Int)) ≠ 67)) (PreH2 : (i < q)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= q)) (PreH6 : (q <= 100000)) (PreH7 : (((@Zlength Int) (periods)) = n)) (PreH8 : (((@Zlength Int) (kinds)) = q)) (PreH9 : (((@Zlength Int) (xs)) = q)) (PreH10 : (((@Zlength Int) (ys)) = q)) (PreH11 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH13 : (PeriodsOK periods)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= q)) (PreH18 : ((0 : Int) <= nout)) (PreH19 : (nout <= i)) (PreH20 : (nout = (AskCount (queries) (i)))) (PreH21 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH22 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH23 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH24 : (((@Zlength Int) (arr)) = n)) (PreH25 : (PeriodsOK arr)) (PreH26 : (((@Zlength Int) (answers)) = nout)) (PreH27 : (CellsShaped cells)) (PreH28 : (TreeOK cells arr 1 1 n)) (PreH29 : (QueryStepsOK queries states i)) (PreH30 : (AnswersOK queries states answers i)) ,
  (intArray.full qy q ys)
  ** (intArray.full qx q xs)
  ** (charArray.full type q kinds)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "type" ) )) # Ptr |-> (type))
  ** ((( &( "qx" ) )) # Ptr |-> (qx))
  ** ((( &( "qy" ) )) # Ptr |-> (qy))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "nout" ) )) # Int |-> (nout))
  ** (intArray.seg a 1 (n + 1) periods)
  ** (intArray.full out nout answers)
  ** (intArray.undef_seg out nout q)
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) ,
forall (PreH1 : ((Znth i kinds (0 : Int)) ≠ 67)) (PreH2 : (i < q)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= q)) (PreH6 : (q <= 100000)) (PreH7 : (((@Zlength Int) (periods)) = n)) (PreH8 : (((@Zlength Int) (kinds)) = q)) (PreH9 : (((@Zlength Int) (xs)) = q)) (PreH10 : (((@Zlength Int) (ys)) = q)) (PreH11 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH13 : (PeriodsOK periods)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= q)) (PreH18 : ((0 : Int) <= nout)) (PreH19 : (nout <= i)) (PreH20 : (nout = (AskCount (queries) (i)))) (PreH21 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH22 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH23 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH24 : (((@Zlength Int) (arr)) = n)) (PreH25 : (PeriodsOK arr)) (PreH26 : (((@Zlength Int) (answers)) = nout)) (PreH27 : (CellsShaped cells)) (PreH28 : (TreeOK cells arr 1 1 n)) (PreH29 : (QueryStepsOK queries states i)) (PreH30 : (AnswersOK queries states answers i)) ,
  (intArray.full qy q ys)
  ** (intArray.full qx q xs)
  ** (charArray.full type q kinds)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "type" ) )) # Ptr |-> (type))
  ** ((( &( "qx" ) )) # Ptr |-> (qx))
  ** ((( &( "qy" ) )) # Ptr |-> (qy))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "nout" ) )) # Int |-> (nout))
  ** (intArray.seg a 1 (n + 1) periods)
  ** (intArray.full out nout answers)
  ** (intArray.undef_seg out nout q)
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (1) (n) ((Znth i xs (0 : Int))) (((Znth i ys (0 : Int)) - 1)))) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= ((0 : Int) + (2 * ((n - 1) + 1))))) (PreH4 : ((Znth i kinds (0 : Int)) ≠ 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Int) (periods)) = n)) (PreH11 : (((@Zlength Int) (kinds)) = q)) (PreH12 : (((@Zlength Int) (xs)) = q)) (PreH13 : (((@Zlength Int) (ys)) = q)) (PreH14 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH16 : (PeriodsOK periods)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= q)) (PreH21 : ((0 : Int) <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH25 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH26 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH27 : (((@Zlength Int) (arr)) = n)) (PreH28 : (PeriodsOK arr)) (PreH29 : (((@Zlength Int) (answers)) = nout)) (PreH30 : (CellsShaped cells)) (PreH31 : (TreeOK cells arr 1 1 n)) (PreH32 : (QueryStepsOK queries states i)) (PreH33 : (AnswersOK queries states answers i)) ,
  (intArray.full out (nout + 1) (answers ++ (retval :: (@List.nil Int))))
  ** (intArray.undef_seg out (nout + 1) q)
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
  ** (intArray.full qy q ys)
  ** (intArray.full qx q xs)
  ** (charArray.full type q kinds)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "type" ) )) # Ptr |-> (type))
  ** ((( &( "qx" ) )) # Ptr |-> (qx))
  ** ((( &( "qy" ) )) # Ptr |-> (qy))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "nout" ) )) # Int |-> (nout))
  ** (intArray.seg a 1 (n + 1) periods)
|--
  “ ((nout + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (nout + 1)) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (1) (n) ((Znth i xs (0 : Int))) (((Znth i ys (0 : Int)) - 1)))) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= ((0 : Int) + (2 * ((n - 1) + 1))))) (PreH4 : ((Znth i kinds (0 : Int)) ≠ 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Int) (periods)) = n)) (PreH11 : (((@Zlength Int) (kinds)) = q)) (PreH12 : (((@Zlength Int) (xs)) = q)) (PreH13 : (((@Zlength Int) (ys)) = q)) (PreH14 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH16 : (PeriodsOK periods)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= q)) (PreH21 : ((0 : Int) <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH25 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH26 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH27 : (((@Zlength Int) (arr)) = n)) (PreH28 : (PeriodsOK arr)) (PreH29 : (((@Zlength Int) (answers)) = nout)) (PreH30 : (CellsShaped cells)) (PreH31 : (TreeOK cells arr 1 1 n)) (PreH32 : (QueryStepsOK queries states i)) (PreH33 : (AnswersOK queries states answers i)) ,
  (intArray.full out (nout + 1) (answers ++ (retval :: (@List.nil Int))))
  ** (intArray.undef_seg out (nout + 1) q)
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
  ** (intArray.full qy q ys)
  ** (intArray.full qx q xs)
  ** (charArray.full type q kinds)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "type" ) )) # Ptr |-> (type))
  ** ((( &( "qx" ) )) # Ptr |-> (qx))
  ** ((( &( "qy" ) )) # Ptr |-> (qy))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "nout" ) )) # Int |-> (nout))
  ** (intArray.seg a 1 (n + 1) periods)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 ((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr)) 1 1 n)) (PreH3 : (CellsAgreeOutside 1 1 n cells cells1)) (PreH4 : ((Znth i kinds (0 : Int)) = 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Int) (periods)) = n)) (PreH11 : (((@Zlength Int) (kinds)) = q)) (PreH12 : (((@Zlength Int) (xs)) = q)) (PreH13 : (((@Zlength Int) (ys)) = q)) (PreH14 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH16 : (PeriodsOK periods)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= q)) (PreH21 : ((0 : Int) <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH25 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH26 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH27 : (((@Zlength Int) (arr)) = n)) (PreH28 : (PeriodsOK arr)) (PreH29 : (((@Zlength Int) (answers)) = nout)) (PreH30 : (CellsShaped cells)) (PreH31 : (TreeOK cells arr 1 1 n)) (PreH32 : (QueryStepsOK queries states i)) (PreH33 : (AnswersOK queries states answers i)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) ((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr)))
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)
  ** (intArray.full qx q xs)
  ** (intArray.full qy q ys)
  ** (charArray.full type q kinds)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "type" ) )) # Ptr |-> (type))
  ** ((( &( "qx" ) )) # Ptr |-> (qx))
  ** ((( &( "qy" ) )) # Ptr |-> (qy))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "nout" ) )) # Int |-> (nout))
  ** (intArray.seg a 1 (n + 1) periods)
  ** (intArray.full out nout answers)
  ** (intArray.undef_seg out nout q)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 ((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr)) 1 1 n)) (PreH3 : (CellsAgreeOutside 1 1 n cells cells1)) (PreH4 : ((Znth i kinds (0 : Int)) = 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Int) (periods)) = n)) (PreH11 : (((@Zlength Int) (kinds)) = q)) (PreH12 : (((@Zlength Int) (xs)) = q)) (PreH13 : (((@Zlength Int) (ys)) = q)) (PreH14 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH16 : (PeriodsOK periods)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= q)) (PreH21 : ((0 : Int) <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH25 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH26 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH27 : (((@Zlength Int) (arr)) = n)) (PreH28 : (PeriodsOK arr)) (PreH29 : (((@Zlength Int) (answers)) = nout)) (PreH30 : (CellsShaped cells)) (PreH31 : (TreeOK cells arr 1 1 n)) (PreH32 : (QueryStepsOK queries states i)) (PreH33 : (AnswersOK queries states answers i)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) ((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr)))
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)
  ** (intArray.full qx q xs)
  ** (intArray.full qy q ys)
  ** (charArray.full type q kinds)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "type" ) )) # Ptr |-> (type))
  ** ((( &( "qx" ) )) # Ptr |-> (qx))
  ** ((( &( "qy" ) )) # Ptr |-> (qy))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "nout" ) )) # Int |-> (nout))
  ** (intArray.seg a 1 (n + 1) periods)
  ** (intArray.full out nout answers)
  ** (intArray.undef_seg out nout q)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (1) (n) ((Znth i xs (0 : Int))) (((Znth i ys (0 : Int)) - 1)))) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= ((0 : Int) + (2 * ((n - 1) + 1))))) (PreH4 : ((Znth i kinds (0 : Int)) ≠ 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Int) (periods)) = n)) (PreH11 : (((@Zlength Int) (kinds)) = q)) (PreH12 : (((@Zlength Int) (xs)) = q)) (PreH13 : (((@Zlength Int) (ys)) = q)) (PreH14 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH16 : (PeriodsOK periods)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= q)) (PreH21 : ((0 : Int) <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH25 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH26 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH27 : (((@Zlength Int) (arr)) = n)) (PreH28 : (PeriodsOK arr)) (PreH29 : (((@Zlength Int) (answers)) = nout)) (PreH30 : (CellsShaped cells)) (PreH31 : (TreeOK cells arr 1 1 n)) (PreH32 : (QueryStepsOK queries states i)) (PreH33 : (AnswersOK queries states answers i)) ,
  (intArray.full out (nout + 1) (answers ++ (retval :: (@List.nil Int))))
  ** (intArray.undef_seg out (nout + 1) q)
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
  ** (intArray.full qy q ys)
  ** (intArray.full qx q xs)
  ** (charArray.full type q kinds)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "type" ) )) # Ptr |-> (type))
  ** ((( &( "qx" ) )) # Ptr |-> (qx))
  ** ((( &( "qy" ) )) # Ptr |-> (qy))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "nout" ) )) # Int |-> ((nout + 1)))
  ** (intArray.seg a 1 (n + 1) periods)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (1) (n) ((Znth i xs (0 : Int))) (((Znth i ys (0 : Int)) - 1)))) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= ((0 : Int) + (2 * ((n - 1) + 1))))) (PreH4 : ((Znth i kinds (0 : Int)) ≠ 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Int) (periods)) = n)) (PreH11 : (((@Zlength Int) (kinds)) = q)) (PreH12 : (((@Zlength Int) (xs)) = q)) (PreH13 : (((@Zlength Int) (ys)) = q)) (PreH14 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH16 : (PeriodsOK periods)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= q)) (PreH21 : ((0 : Int) <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH25 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH26 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH27 : (((@Zlength Int) (arr)) = n)) (PreH28 : (PeriodsOK arr)) (PreH29 : (((@Zlength Int) (answers)) = nout)) (PreH30 : (CellsShaped cells)) (PreH31 : (TreeOK cells arr 1 1 n)) (PreH32 : (QueryStepsOK queries states i)) (PreH33 : (AnswersOK queries states answers i)) ,
  (intArray.full out (nout + 1) (answers ++ (retval :: (@List.nil Int))))
  ** (intArray.undef_seg out (nout + 1) q)
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
  ** (intArray.full qy q ys)
  ** (intArray.full qx q xs)
  ** (charArray.full type q kinds)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "type" ) )) # Ptr |-> (type))
  ** ((( &( "qx" ) )) # Ptr |-> (qx))
  ** ((( &( "qy" ) )) # Ptr |-> (qy))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "nout" ) )) # Int |-> ((nout + 1)))
  ** (intArray.seg a 1 (n + 1) periods)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (cells0 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (periods)))) (PreH5 : (1 <= q)) (PreH6 : (q <= 100000)) (PreH7 : (q = ((@Zlength Int) (kinds)))) (PreH8 : (((@Zlength Int) (xs)) = q)) (PreH9 : (((@Zlength Int) (ys)) = q)) (PreH10 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((2 <= (Znth i periods (0 : Int))) ∧ ((Znth i periods (0 : Int)) <= 6)))) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < q)) -> (((@Znth ((Int × Int) × Int)) (i) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth i kinds (0 : Int))) ((Znth i xs (0 : Int))))) ((Znth i ys (0 : Int))))))) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < q)) -> ((((((Znth i kinds (0 : Int)) = 65) ∧ (1 <= (Znth i xs (0 : Int)))) ∧ ((Znth i xs (0 : Int)) < (Znth i ys (0 : Int)))) ∧ ((Znth i ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth i kinds (0 : Int)) = 67) ∧ (1 <= (Znth i xs (0 : Int)))) ∧ ((Znth i xs (0 : Int)) <= n)) ∧ (2 <= (Znth i ys (0 : Int)))) ∧ ((Znth i ys (0 : Int)) <= 6))))) ,
  (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0)
  ** (intArray.seg a 1 (n + 1) periods)
  ** (charArray.full type q kinds)
  ** (intArray.full qx q xs)
  ** (intArray.full qy q ys)
  ** (intArray.undef_full out q)
  ** (intArray.undef_seg ( &( "a_" ) ) 1 (n + 1))
|--
  EX copied : (List Int), EX cells0_2 : (List (List (Option Int))),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 100000) ” &&
  “ (((@Zlength Int) (periods)) = n) ” &&
  “ (((@Zlength Int) (kinds)) = q) ” &&
  “ (((@Zlength Int) (xs)) = q) ” &&
  “ (((@Zlength Int) (ys)) = q) ” &&
  “ (((@Zlength ((Int × Int) × Int)) (queries)) = q) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6))) ” &&
  “ (PeriodsOK periods) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int)))))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6)))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (n + 1)) ” &&
  “ (copied = (NodeSlice (periods) (1) ((1 - 1)))) ” &&
  “ (CellsShaped cells0_2) ”
  &&  (intArray.seg a 1 (n + 1) periods)
  ** (intArray.seg ( &( "a_" ) ) 1 1 copied)
  ** (intArray.undef_seg ( &( "a_" ) ) 1 (n + 1))
  ** (charArray.full type q kinds)
  ** (intArray.full qx q xs)
  ** (intArray.full qy q ys)
  ** (intArray.undef_full out q)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0_2)
) ∨
(
forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (q : Int) (cells0 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (periods)))) (PreH5 : (1 <= q)) (PreH6 : (q <= 100000)) (PreH7 : (q = ((@Zlength Int) (kinds)))) (PreH8 : (((@Zlength Int) (xs)) = q)) (PreH9 : (((@Zlength Int) (ys)) = q)) (PreH10 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((2 <= (Znth i periods (0 : Int))) ∧ ((Znth i periods (0 : Int)) <= 6)))) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < q)) -> (((@Znth ((Int × Int) × Int)) (i) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth i kinds (0 : Int))) ((Znth i xs (0 : Int))))) ((Znth i ys (0 : Int))))))) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < q)) -> ((((((Znth i kinds (0 : Int)) = 65) ∧ (1 <= (Znth i xs (0 : Int)))) ∧ ((Znth i xs (0 : Int)) < (Znth i ys (0 : Int)))) ∧ ((Znth i ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth i kinds (0 : Int)) = 67) ∧ (1 <= (Znth i xs (0 : Int)))) ∧ ((Znth i xs (0 : Int)) <= n)) ∧ (2 <= (Znth i ys (0 : Int)))) ∧ ((Znth i ys (0 : Int)) <= 6))))) ,
  TT && emp 
|--
  “ ((@List.nil Int) = (NodeSlice (periods) (1) ((1 - 1)))) ” &&
  “ (PeriodsOK periods) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (q : Int) (cells0 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (periods)))) (PreH5 : (1 <= q)) (PreH6 : (q <= 100000)) (PreH7 : (q = ((@Zlength Int) (kinds)))) (PreH8 : (((@Zlength Int) (xs)) = q)) (PreH9 : (((@Zlength Int) (ys)) = q)) (PreH10 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((2 <= (Znth i periods (0 : Int))) ∧ ((Znth i periods (0 : Int)) <= 6)))) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < q)) -> (((@Znth ((Int × Int) × Int)) (i) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth i kinds (0 : Int))) ((Znth i xs (0 : Int))))) ((Znth i ys (0 : Int))))))) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < q)) -> ((((((Znth i kinds (0 : Int)) = 65) ∧ (1 <= (Znth i xs (0 : Int)))) ∧ ((Znth i xs (0 : Int)) < (Znth i ys (0 : Int)))) ∧ ((Znth i ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth i kinds (0 : Int)) = 67) ∧ (1 <= (Znth i xs (0 : Int)))) ∧ ((Znth i xs (0 : Int)) <= n)) ∧ (2 <= (Znth i ys (0 : Int)))) ∧ ((Znth i ys (0 : Int)) <= 6))))) ,
  ((@List.nil Int) = (NodeSlice (periods) (1) ((1 - 1))))

noncomputable def solver_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (q : Int) (cells0 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (periods)))) (PreH5 : (1 <= q)) (PreH6 : (q <= 100000)) (PreH7 : (q = ((@Zlength Int) (kinds)))) (PreH8 : (((@Zlength Int) (xs)) = q)) (PreH9 : (((@Zlength Int) (ys)) = q)) (PreH10 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((2 <= (Znth i periods (0 : Int))) ∧ ((Znth i periods (0 : Int)) <= 6)))) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < q)) -> (((@Znth ((Int × Int) × Int)) (i) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth i kinds (0 : Int))) ((Znth i xs (0 : Int))))) ((Znth i ys (0 : Int))))))) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < q)) -> ((((((Znth i kinds (0 : Int)) = 65) ∧ (1 <= (Znth i xs (0 : Int)))) ∧ ((Znth i xs (0 : Int)) < (Znth i ys (0 : Int)))) ∧ ((Znth i ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth i kinds (0 : Int)) = 67) ∧ (1 <= (Znth i xs (0 : Int)))) ∧ ((Znth i xs (0 : Int)) <= n)) ∧ (2 <= (Znth i ys (0 : Int)))) ∧ ((Znth i ys (0 : Int)) <= 6))))) ,
  (PeriodsOK periods)

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (copied : (List Int)) (cells0 : (List (List (Option Int)))) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= q)) (PreH5 : (q <= 100000)) (PreH6 : (((@Zlength Int) (periods)) = n)) (PreH7 : (((@Zlength Int) (kinds)) = q)) (PreH8 : (((@Zlength Int) (xs)) = q)) (PreH9 : (((@Zlength Int) (ys)) = q)) (PreH10 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH12 : (PeriodsOK periods)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1))) (PreH17 : (copied = (NodeSlice (periods) (1) ((i - 1))))) (PreH18 : (CellsShaped cells0)) ,
  (intArray.seg ( &( "a_" ) ) 1 (i + 1) (copied ++ ((Znth (i - 1) periods (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "a_" ) ) (i + 1) (n + 1))
  ** (intArray.seg a 1 (n + 1) periods)
  ** (charArray.full type q kinds)
  ** (intArray.full qx q xs)
  ** (intArray.full qy q ys)
  ** (intArray.undef_full out q)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0)
|--
  EX copied_2 : (List Int), EX cells0_2 : (List (List (Option Int))),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 100000) ” &&
  “ (((@Zlength Int) (periods)) = n) ” &&
  “ (((@Zlength Int) (kinds)) = q) ” &&
  “ (((@Zlength Int) (xs)) = q) ” &&
  “ (((@Zlength Int) (ys)) = q) ” &&
  “ (((@Zlength ((Int × Int) × Int)) (queries)) = q) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6))) ” &&
  “ (PeriodsOK periods) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int)))))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6)))) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= (n + 1)) ” &&
  “ (copied_2 = (NodeSlice (periods) (1) (((i + 1) - 1)))) ” &&
  “ (CellsShaped cells0_2) ”
  &&  (intArray.seg a 1 (n + 1) periods)
  ** (intArray.seg ( &( "a_" ) ) 1 (i + 1) copied_2)
  ** (intArray.undef_seg ( &( "a_" ) ) (i + 1) (n + 1))
  ** (charArray.full type q kinds)
  ** (intArray.full qx q xs)
  ** (intArray.full qy q ys)
  ** (intArray.undef_full out q)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0_2)
) ∨
(
forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (q : Int) (copied : (List Int)) (cells0 : (List (List (Option Int)))) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= q)) (PreH5 : (q <= 100000)) (PreH6 : (((@Zlength Int) (periods)) = n)) (PreH7 : (((@Zlength Int) (kinds)) = q)) (PreH8 : (((@Zlength Int) (xs)) = q)) (PreH9 : (((@Zlength Int) (ys)) = q)) (PreH10 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH12 : (PeriodsOK periods)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1))) (PreH17 : (copied = (NodeSlice (periods) (1) ((i - 1))))) (PreH18 : (CellsShaped cells0)) ,
  TT && emp 
|--
  “ ((copied ++ ((Znth (i - 1) periods (0 : Int)) :: (@List.nil Int))) = (NodeSlice (periods) (1) (((i + 1) - 1)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (q : Int) (copied : (List Int)) (cells0 : (List (List (Option Int)))) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= q)) (PreH5 : (q <= 100000)) (PreH6 : (((@Zlength Int) (periods)) = n)) (PreH7 : (((@Zlength Int) (kinds)) = q)) (PreH8 : (((@Zlength Int) (xs)) = q)) (PreH9 : (((@Zlength Int) (ys)) = q)) (PreH10 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH12 : (PeriodsOK periods)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1))) (PreH17 : (copied = (NodeSlice (periods) (1) ((i - 1))))) (PreH18 : (CellsShaped cells0)) ,
  ((copied ++ ((Znth (i - 1) periods (0 : Int)) :: (@List.nil Int))) = (NodeSlice (periods) (1) (((i + 1) - 1))))

noncomputable def solver_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (copied : (List Int)) (cells0 : (List (List (Option Int)))) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= q)) (PreH5 : (q <= 100000)) (PreH6 : (((@Zlength Int) (periods)) = n)) (PreH7 : (((@Zlength Int) (kinds)) = q)) (PreH8 : (((@Zlength Int) (xs)) = q)) (PreH9 : (((@Zlength Int) (ys)) = q)) (PreH10 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH12 : (PeriodsOK periods)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1))) (PreH17 : (copied = (NodeSlice (periods) (1) ((i - 1))))) (PreH18 : (CellsShaped cells0)) ,
  (intArray.seg a 1 (n + 1) periods)
  ** (intArray.seg ( &( "a_" ) ) 1 i copied)
  ** (intArray.undef_seg ( &( "a_" ) ) i (n + 1))
  ** (charArray.full type q kinds)
  ** (intArray.full qx q xs)
  ** (intArray.full qy q ys)
  ** (intArray.undef_full out q)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0)
|--
  EX cells0_2 : (List (List (Option Int))),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 100000) ” &&
  “ (((@Zlength Int) (periods)) = n) ” &&
  “ (((@Zlength Int) (kinds)) = q) ” &&
  “ (((@Zlength Int) (xs)) = q) ” &&
  “ (((@Zlength Int) (ys)) = q) ” &&
  “ (((@Zlength ((Int × Int) × Int)) (queries)) = q) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6))) ” &&
  “ (PeriodsOK periods) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int)))))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6)))) ” &&
  “ (CellsShaped cells0_2) ”
  &&  (intArray.seg a 1 (n + 1) periods)
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) periods)
  ** (charArray.full type q kinds)
  ** (intArray.full qx q xs)
  ** (intArray.full qy q ys)
  ** (intArray.undef_full out q)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0_2)
) ∨
(
forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (q : Int) (copied : (List Int)) (cells0 : (List (List (Option Int)))) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= q)) (PreH5 : (q <= 100000)) (PreH6 : (((@Zlength Int) (periods)) = n)) (PreH7 : (((@Zlength Int) (kinds)) = q)) (PreH8 : (((@Zlength Int) (xs)) = q)) (PreH9 : (((@Zlength Int) (ys)) = q)) (PreH10 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH12 : (PeriodsOK periods)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1))) (PreH17 : (copied = (NodeSlice (periods) (1) ((i - 1))))) (PreH18 : (CellsShaped cells0)) ,
  (intArray.seg ( &( "a_" ) ) 1 i copied)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0)
|--
  EX cells0_2 : (List (List (Option Int))),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 100000) ” &&
  “ (((@Zlength Int) (periods)) = n) ” &&
  “ (((@Zlength Int) (kinds)) = q) ” &&
  “ (((@Zlength Int) (xs)) = q) ” &&
  “ (((@Zlength Int) (ys)) = q) ” &&
  “ (((@Zlength ((Int × Int) × Int)) (queries)) = q) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6))) ” &&
  “ (PeriodsOK periods) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int)))))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6)))) ” &&
  “ (CellsShaped cells0_2) ”
  &&  (intArray.seg ( &( "a_" ) ) 1 (n + 1) periods)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0_2)
)

noncomputable def solver_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (cells0 : (List (List (Option Int)))) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 periods 1 1 n)) (PreH3 : (CellsAgreeOutside 1 1 n cells0 cells1)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 100000)) (PreH8 : (((@Zlength Int) (periods)) = n)) (PreH9 : (((@Zlength Int) (kinds)) = q)) (PreH10 : (((@Zlength Int) (xs)) = q)) (PreH11 : (((@Zlength Int) (ys)) = q)) (PreH12 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH14 : (PeriodsOK periods)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH17 : (CellsShaped cells0)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) periods)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)
  ** (intArray.seg a 1 (n + 1) periods)
  ** (charArray.full type q kinds)
  ** (intArray.full qx q xs)
  ** (intArray.full qy q ys)
  ** (intArray.undef_full out q)
|--
  EX arr : (List Int), EX states : (List (List Int)), EX answers : (List Int), EX cells : (List (List (Option Int))),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 100000) ” &&
  “ (((@Zlength Int) (periods)) = n) ” &&
  “ (((@Zlength Int) (kinds)) = q) ” &&
  “ (((@Zlength Int) (xs)) = q) ” &&
  “ (((@Zlength Int) (ys)) = q) ” &&
  “ (((@Zlength ((Int × Int) × Int)) (queries)) = q) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6))) ” &&
  “ (PeriodsOK periods) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int)))))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6)))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= q) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) = (AskCount (queries) ((0 : Int)))) ” &&
  “ (((@Zlength (List Int)) (states)) = ((0 : Int) + 1)) ” &&
  “ (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods) ” &&
  “ (arr = ((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int)))) ” &&
  “ (((@Zlength Int) (arr)) = n) ” &&
  “ (PeriodsOK arr) ” &&
  “ (((@Zlength Int) (answers)) = (0 : Int)) ” &&
  “ (CellsShaped cells) ” &&
  “ (TreeOK cells arr 1 1 n) ” &&
  “ (QueryStepsOK queries states (0 : Int)) ” &&
  “ (AnswersOK queries states answers (0 : Int)) ”
  &&  (intArray.seg a 1 (n + 1) periods)
  ** (charArray.full type q kinds)
  ** (intArray.full qx q xs)
  ** (intArray.full qy q ys)
  ** (intArray.full out (0 : Int) answers)
  ** (intArray.undef_seg out (0 : Int) q)
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
) ∨
(
forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (q : Int) (cells0 : (List (List (Option Int)))) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 periods 1 1 n)) (PreH3 : (CellsAgreeOutside 1 1 n cells0 cells1)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 100000)) (PreH8 : (((@Zlength Int) (periods)) = n)) (PreH9 : (((@Zlength Int) (kinds)) = q)) (PreH10 : (((@Zlength Int) (xs)) = q)) (PreH11 : (((@Zlength Int) (ys)) = q)) (PreH12 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH14 : (PeriodsOK periods)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH17 : (CellsShaped cells0)) ,
  TT && emp 
|--
  EX states : (List (List Int)),
  “ (periods = ((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int)))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (kinds))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) = (AskCount (queries) ((0 : Int)))) ” &&
  “ (((@Zlength (List Int)) (states)) = ((0 : Int) + 1)) ” &&
  “ (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))))) = ((@Zlength Int) (periods))) ” &&
  “ (PeriodsOK ((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int)))) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ” &&
  “ (TreeOK cells1 ((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) 1 1 ((@Zlength Int) (periods))) ” &&
  “ (QueryStepsOK queries states (0 : Int)) ” &&
  “ (AnswersOK queries states (@List.nil Int) (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 ((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr)) 1 1 n)) (PreH3 : (CellsAgreeOutside 1 1 n cells cells1)) (PreH4 : ((Znth i kinds (0 : Int)) = 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Int) (periods)) = n)) (PreH11 : (((@Zlength Int) (kinds)) = q)) (PreH12 : (((@Zlength Int) (xs)) = q)) (PreH13 : (((@Zlength Int) (ys)) = q)) (PreH14 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH16 : (PeriodsOK periods)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= q)) (PreH21 : ((0 : Int) <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH25 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH26 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH27 : (((@Zlength Int) (arr)) = n)) (PreH28 : (PeriodsOK arr)) (PreH29 : (((@Zlength Int) (answers)) = nout)) (PreH30 : (CellsShaped cells)) (PreH31 : (TreeOK cells arr 1 1 n)) (PreH32 : (QueryStepsOK queries states i)) (PreH33 : (AnswersOK queries states answers i)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) ((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr)))
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)
  ** (intArray.full qx q xs)
  ** (intArray.full qy q ys)
  ** (charArray.full type q kinds)
  ** (intArray.seg a 1 (n + 1) periods)
  ** (intArray.full out nout answers)
  ** (intArray.undef_seg out nout q)
|--
  EX arr_2 : (List Int), EX states_2 : (List (List Int)), EX answers_2 : (List Int), EX cells_2 : (List (List (Option Int))),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 100000) ” &&
  “ (((@Zlength Int) (periods)) = n) ” &&
  “ (((@Zlength Int) (kinds)) = q) ” &&
  “ (((@Zlength Int) (xs)) = q) ” &&
  “ (((@Zlength Int) (ys)) = q) ” &&
  “ (((@Zlength ((Int × Int) × Int)) (queries)) = q) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6))) ” &&
  “ (PeriodsOK periods) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int)))))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6)))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= q) ” &&
  “ ((0 : Int) <= nout) ” &&
  “ (nout <= (i + 1)) ” &&
  “ (nout = (AskCount (queries) ((i + 1)))) ” &&
  “ (((@Zlength (List Int)) (states_2)) = ((i + 1) + 1)) ” &&
  “ (((@Znth (List Int)) ((0 : Int)) (states_2) ((@List.nil Int))) = periods) ” &&
  “ (arr_2 = ((@Znth (List Int)) ((i + 1)) (states_2) ((@List.nil Int)))) ” &&
  “ (((@Zlength Int) (arr_2)) = n) ” &&
  “ (PeriodsOK arr_2) ” &&
  “ (((@Zlength Int) (answers_2)) = nout) ” &&
  “ (CellsShaped cells_2) ” &&
  “ (TreeOK cells_2 arr_2 1 1 n) ” &&
  “ (QueryStepsOK queries states_2 (i + 1)) ” &&
  “ (AnswersOK queries states_2 answers_2 (i + 1)) ”
  &&  (intArray.seg a 1 (n + 1) periods)
  ** (charArray.full type q kinds)
  ** (intArray.full qx q xs)
  ** (intArray.full qy q ys)
  ** (intArray.full out nout answers_2)
  ** (intArray.undef_seg out nout q)
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr_2)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells_2)
) ∨
(
forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (q : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 ((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr)) 1 1 n)) (PreH3 : (CellsAgreeOutside 1 1 n cells cells1)) (PreH4 : ((Znth i kinds (0 : Int)) = 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Int) (periods)) = n)) (PreH11 : (((@Zlength Int) (kinds)) = q)) (PreH12 : (((@Zlength Int) (xs)) = q)) (PreH13 : (((@Zlength Int) (ys)) = q)) (PreH14 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH16 : (PeriodsOK periods)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= q)) (PreH21 : ((0 : Int) <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH25 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH26 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH27 : (((@Zlength Int) (arr)) = n)) (PreH28 : (PeriodsOK arr)) (PreH29 : (((@Zlength Int) (answers)) = nout)) (PreH30 : (CellsShaped cells)) (PreH31 : (TreeOK cells arr 1 1 n)) (PreH32 : (QueryStepsOK queries states i)) (PreH33 : (AnswersOK queries states answers i)) ,
  TT && emp 
|--
  “ (((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (((@Znth (List Int)) (i) (states) ((@List.nil Int))))) = ((@Znth (List Int)) ((i + 1)) (states) ((@List.nil Int)))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (kinds))) ” &&
  “ ((AskCount (queries) (i)) <= (i + 1)) ” &&
  “ ((AskCount (queries) (i)) = (AskCount (queries) ((i + 1)))) ” &&
  “ (((@Zlength (List Int)) (states)) = ((i + 1) + 1)) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) ((i + 1)) (states) ((@List.nil Int))))) = ((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int)))))) ” &&
  “ (PeriodsOK ((@Znth (List Int)) ((i + 1)) (states) ((@List.nil Int)))) ” &&
  “ (TreeOK cells1 ((@Znth (List Int)) ((i + 1)) (states) ((@List.nil Int))) 1 1 ((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int)))))) ” &&
  “ (QueryStepsOK queries states (i + 1)) ” &&
  “ (AnswersOK queries states answers (i + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (q : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 ((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr)) 1 1 n)) (PreH3 : (CellsAgreeOutside 1 1 n cells cells1)) (PreH4 : ((Znth i kinds (0 : Int)) = 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Int) (periods)) = n)) (PreH11 : (((@Zlength Int) (kinds)) = q)) (PreH12 : (((@Zlength Int) (xs)) = q)) (PreH13 : (((@Zlength Int) (ys)) = q)) (PreH14 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH16 : (PeriodsOK periods)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= q)) (PreH21 : ((0 : Int) <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH25 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH26 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH27 : (((@Zlength Int) (arr)) = n)) (PreH28 : (PeriodsOK arr)) (PreH29 : (((@Zlength Int) (answers)) = nout)) (PreH30 : (CellsShaped cells)) (PreH31 : (TreeOK cells arr 1 1 n)) (PreH32 : (QueryStepsOK queries states i)) (PreH33 : (AnswersOK queries states answers i)) ,
  (((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (((@Znth (List Int)) (i) (states) ((@List.nil Int))))) = ((@Znth (List Int)) ((i + 1)) (states) ((@List.nil Int))))

noncomputable def solver_entail_wit_5_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (q : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 ((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr)) 1 1 n)) (PreH3 : (CellsAgreeOutside 1 1 n cells cells1)) (PreH4 : ((Znth i kinds (0 : Int)) = 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Int) (periods)) = n)) (PreH11 : (((@Zlength Int) (kinds)) = q)) (PreH12 : (((@Zlength Int) (xs)) = q)) (PreH13 : (((@Zlength Int) (ys)) = q)) (PreH14 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH16 : (PeriodsOK periods)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= q)) (PreH21 : ((0 : Int) <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH25 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH26 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH27 : (((@Zlength Int) (arr)) = n)) (PreH28 : (PeriodsOK arr)) (PreH29 : (((@Zlength Int) (answers)) = nout)) (PreH30 : (CellsShaped cells)) (PreH31 : (TreeOK cells arr 1 1 n)) (PreH32 : (QueryStepsOK queries states i)) (PreH33 : (AnswersOK queries states answers i)) ,
  ((0 : Int) <= (i + 1))

noncomputable def solver_entail_wit_5_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (q : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 ((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr)) 1 1 n)) (PreH3 : (CellsAgreeOutside 1 1 n cells cells1)) (PreH4 : ((Znth i kinds (0 : Int)) = 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Int) (periods)) = n)) (PreH11 : (((@Zlength Int) (kinds)) = q)) (PreH12 : (((@Zlength Int) (xs)) = q)) (PreH13 : (((@Zlength Int) (ys)) = q)) (PreH14 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH16 : (PeriodsOK periods)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= q)) (PreH21 : ((0 : Int) <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH25 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH26 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH27 : (((@Zlength Int) (arr)) = n)) (PreH28 : (PeriodsOK arr)) (PreH29 : (((@Zlength Int) (answers)) = nout)) (PreH30 : (CellsShaped cells)) (PreH31 : (TreeOK cells arr 1 1 n)) (PreH32 : (QueryStepsOK queries states i)) (PreH33 : (AnswersOK queries states answers i)) ,
  ((i + 1) <= ((@Zlength Int) (kinds)))

noncomputable def solver_entail_wit_5_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (q : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 ((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr)) 1 1 n)) (PreH3 : (CellsAgreeOutside 1 1 n cells cells1)) (PreH4 : ((Znth i kinds (0 : Int)) = 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Int) (periods)) = n)) (PreH11 : (((@Zlength Int) (kinds)) = q)) (PreH12 : (((@Zlength Int) (xs)) = q)) (PreH13 : (((@Zlength Int) (ys)) = q)) (PreH14 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH16 : (PeriodsOK periods)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= q)) (PreH21 : ((0 : Int) <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH25 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH26 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH27 : (((@Zlength Int) (arr)) = n)) (PreH28 : (PeriodsOK arr)) (PreH29 : (((@Zlength Int) (answers)) = nout)) (PreH30 : (CellsShaped cells)) (PreH31 : (TreeOK cells arr 1 1 n)) (PreH32 : (QueryStepsOK queries states i)) (PreH33 : (AnswersOK queries states answers i)) ,
  ((AskCount (queries) (i)) <= (i + 1))

noncomputable def solver_entail_wit_5_1_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (q : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 ((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr)) 1 1 n)) (PreH3 : (CellsAgreeOutside 1 1 n cells cells1)) (PreH4 : ((Znth i kinds (0 : Int)) = 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Int) (periods)) = n)) (PreH11 : (((@Zlength Int) (kinds)) = q)) (PreH12 : (((@Zlength Int) (xs)) = q)) (PreH13 : (((@Zlength Int) (ys)) = q)) (PreH14 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH16 : (PeriodsOK periods)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= q)) (PreH21 : ((0 : Int) <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH25 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH26 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH27 : (((@Zlength Int) (arr)) = n)) (PreH28 : (PeriodsOK arr)) (PreH29 : (((@Zlength Int) (answers)) = nout)) (PreH30 : (CellsShaped cells)) (PreH31 : (TreeOK cells arr 1 1 n)) (PreH32 : (QueryStepsOK queries states i)) (PreH33 : (AnswersOK queries states answers i)) ,
  ((AskCount (queries) (i)) = (AskCount (queries) ((i + 1))))

noncomputable def solver_entail_wit_5_1_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (q : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 ((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr)) 1 1 n)) (PreH3 : (CellsAgreeOutside 1 1 n cells cells1)) (PreH4 : ((Znth i kinds (0 : Int)) = 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Int) (periods)) = n)) (PreH11 : (((@Zlength Int) (kinds)) = q)) (PreH12 : (((@Zlength Int) (xs)) = q)) (PreH13 : (((@Zlength Int) (ys)) = q)) (PreH14 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH16 : (PeriodsOK periods)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= q)) (PreH21 : ((0 : Int) <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH25 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH26 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH27 : (((@Zlength Int) (arr)) = n)) (PreH28 : (PeriodsOK arr)) (PreH29 : (((@Zlength Int) (answers)) = nout)) (PreH30 : (CellsShaped cells)) (PreH31 : (TreeOK cells arr 1 1 n)) (PreH32 : (QueryStepsOK queries states i)) (PreH33 : (AnswersOK queries states answers i)) ,
  (((@Zlength (List Int)) (states)) = ((i + 1) + 1))

noncomputable def solver_entail_wit_5_1_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (q : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 ((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr)) 1 1 n)) (PreH3 : (CellsAgreeOutside 1 1 n cells cells1)) (PreH4 : ((Znth i kinds (0 : Int)) = 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Int) (periods)) = n)) (PreH11 : (((@Zlength Int) (kinds)) = q)) (PreH12 : (((@Zlength Int) (xs)) = q)) (PreH13 : (((@Zlength Int) (ys)) = q)) (PreH14 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH16 : (PeriodsOK periods)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= q)) (PreH21 : ((0 : Int) <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH25 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH26 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH27 : (((@Zlength Int) (arr)) = n)) (PreH28 : (PeriodsOK arr)) (PreH29 : (((@Zlength Int) (answers)) = nout)) (PreH30 : (CellsShaped cells)) (PreH31 : (TreeOK cells arr 1 1 n)) (PreH32 : (QueryStepsOK queries states i)) (PreH33 : (AnswersOK queries states answers i)) ,
  (((@Zlength Int) (((@Znth (List Int)) ((i + 1)) (states) ((@List.nil Int))))) = ((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))))))

noncomputable def solver_entail_wit_5_1_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (q : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 ((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr)) 1 1 n)) (PreH3 : (CellsAgreeOutside 1 1 n cells cells1)) (PreH4 : ((Znth i kinds (0 : Int)) = 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Int) (periods)) = n)) (PreH11 : (((@Zlength Int) (kinds)) = q)) (PreH12 : (((@Zlength Int) (xs)) = q)) (PreH13 : (((@Zlength Int) (ys)) = q)) (PreH14 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH16 : (PeriodsOK periods)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= q)) (PreH21 : ((0 : Int) <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH25 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH26 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH27 : (((@Zlength Int) (arr)) = n)) (PreH28 : (PeriodsOK arr)) (PreH29 : (((@Zlength Int) (answers)) = nout)) (PreH30 : (CellsShaped cells)) (PreH31 : (TreeOK cells arr 1 1 n)) (PreH32 : (QueryStepsOK queries states i)) (PreH33 : (AnswersOK queries states answers i)) ,
  (PeriodsOK ((@Znth (List Int)) ((i + 1)) (states) ((@List.nil Int))))

noncomputable def solver_entail_wit_5_1_split_goal_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (q : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 ((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr)) 1 1 n)) (PreH3 : (CellsAgreeOutside 1 1 n cells cells1)) (PreH4 : ((Znth i kinds (0 : Int)) = 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Int) (periods)) = n)) (PreH11 : (((@Zlength Int) (kinds)) = q)) (PreH12 : (((@Zlength Int) (xs)) = q)) (PreH13 : (((@Zlength Int) (ys)) = q)) (PreH14 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH16 : (PeriodsOK periods)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= q)) (PreH21 : ((0 : Int) <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH25 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH26 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH27 : (((@Zlength Int) (arr)) = n)) (PreH28 : (PeriodsOK arr)) (PreH29 : (((@Zlength Int) (answers)) = nout)) (PreH30 : (CellsShaped cells)) (PreH31 : (TreeOK cells arr 1 1 n)) (PreH32 : (QueryStepsOK queries states i)) (PreH33 : (AnswersOK queries states answers i)) ,
  (TreeOK cells1 ((@Znth (List Int)) ((i + 1)) (states) ((@List.nil Int))) 1 1 ((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))))))

noncomputable def solver_entail_wit_5_1_split_goal_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (q : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 ((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr)) 1 1 n)) (PreH3 : (CellsAgreeOutside 1 1 n cells cells1)) (PreH4 : ((Znth i kinds (0 : Int)) = 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Int) (periods)) = n)) (PreH11 : (((@Zlength Int) (kinds)) = q)) (PreH12 : (((@Zlength Int) (xs)) = q)) (PreH13 : (((@Zlength Int) (ys)) = q)) (PreH14 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH16 : (PeriodsOK periods)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= q)) (PreH21 : ((0 : Int) <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH25 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH26 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH27 : (((@Zlength Int) (arr)) = n)) (PreH28 : (PeriodsOK arr)) (PreH29 : (((@Zlength Int) (answers)) = nout)) (PreH30 : (CellsShaped cells)) (PreH31 : (TreeOK cells arr 1 1 n)) (PreH32 : (QueryStepsOK queries states i)) (PreH33 : (AnswersOK queries states answers i)) ,
  (QueryStepsOK queries states (i + 1))

noncomputable def solver_entail_wit_5_1_split_goal_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (q : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 ((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr)) 1 1 n)) (PreH3 : (CellsAgreeOutside 1 1 n cells cells1)) (PreH4 : ((Znth i kinds (0 : Int)) = 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Int) (periods)) = n)) (PreH11 : (((@Zlength Int) (kinds)) = q)) (PreH12 : (((@Zlength Int) (xs)) = q)) (PreH13 : (((@Zlength Int) (ys)) = q)) (PreH14 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH16 : (PeriodsOK periods)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= q)) (PreH21 : ((0 : Int) <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH25 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH26 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH27 : (((@Zlength Int) (arr)) = n)) (PreH28 : (PeriodsOK arr)) (PreH29 : (((@Zlength Int) (answers)) = nout)) (PreH30 : (CellsShaped cells)) (PreH31 : (TreeOK cells arr 1 1 n)) (PreH32 : (QueryStepsOK queries states i)) (PreH33 : (AnswersOK queries states answers i)) ,
  (AnswersOK queries states answers (i + 1))

noncomputable def solver_entail_wit_5_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (1) (n) ((Znth i xs (0 : Int))) (((Znth i ys (0 : Int)) - 1)))) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= ((0 : Int) + (2 * ((n - 1) + 1))))) (PreH4 : ((Znth i kinds (0 : Int)) ≠ 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Int) (periods)) = n)) (PreH11 : (((@Zlength Int) (kinds)) = q)) (PreH12 : (((@Zlength Int) (xs)) = q)) (PreH13 : (((@Zlength Int) (ys)) = q)) (PreH14 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH16 : (PeriodsOK periods)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= q)) (PreH21 : ((0 : Int) <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH25 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH26 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH27 : (((@Zlength Int) (arr)) = n)) (PreH28 : (PeriodsOK arr)) (PreH29 : (((@Zlength Int) (answers)) = nout)) (PreH30 : (CellsShaped cells)) (PreH31 : (TreeOK cells arr 1 1 n)) (PreH32 : (QueryStepsOK queries states i)) (PreH33 : (AnswersOK queries states answers i)) ,
  (intArray.full out (nout + 1) (answers ++ (retval :: (@List.nil Int))))
  ** (intArray.undef_seg out (nout + 1) q)
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
  ** (intArray.full qy q ys)
  ** (intArray.full qx q xs)
  ** (charArray.full type q kinds)
  ** (intArray.seg a 1 (n + 1) periods)
|--
  EX arr_2 : (List Int), EX states_2 : (List (List Int)), EX answers_2 : (List Int), EX cells_2 : (List (List (Option Int))),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 100000) ” &&
  “ (((@Zlength Int) (periods)) = n) ” &&
  “ (((@Zlength Int) (kinds)) = q) ” &&
  “ (((@Zlength Int) (xs)) = q) ” &&
  “ (((@Zlength Int) (ys)) = q) ” &&
  “ (((@Zlength ((Int × Int) × Int)) (queries)) = q) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6))) ” &&
  “ (PeriodsOK periods) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int)))))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6)))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= q) ” &&
  “ ((0 : Int) <= (nout + 1)) ” &&
  “ ((nout + 1) <= (i + 1)) ” &&
  “ ((nout + 1) = (AskCount (queries) ((i + 1)))) ” &&
  “ (((@Zlength (List Int)) (states_2)) = ((i + 1) + 1)) ” &&
  “ (((@Znth (List Int)) ((0 : Int)) (states_2) ((@List.nil Int))) = periods) ” &&
  “ (arr_2 = ((@Znth (List Int)) ((i + 1)) (states_2) ((@List.nil Int)))) ” &&
  “ (((@Zlength Int) (arr_2)) = n) ” &&
  “ (PeriodsOK arr_2) ” &&
  “ (((@Zlength Int) (answers_2)) = (nout + 1)) ” &&
  “ (CellsShaped cells_2) ” &&
  “ (TreeOK cells_2 arr_2 1 1 n) ” &&
  “ (QueryStepsOK queries states_2 (i + 1)) ” &&
  “ (AnswersOK queries states_2 answers_2 (i + 1)) ”
  &&  (intArray.seg a 1 (n + 1) periods)
  ** (charArray.full type q kinds)
  ** (intArray.full qx q xs)
  ** (intArray.full qy q ys)
  ** (intArray.full out (nout + 1) answers_2)
  ** (intArray.undef_seg out (nout + 1) q)
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr_2)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells_2)
) ∨
(
forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (q : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (1) (n) ((Znth i xs (0 : Int))) (((Znth i ys (0 : Int)) - 1)))) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= ((0 : Int) + (2 * ((n - 1) + 1))))) (PreH4 : ((Znth i kinds (0 : Int)) ≠ 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Int) (periods)) = n)) (PreH11 : (((@Zlength Int) (kinds)) = q)) (PreH12 : (((@Zlength Int) (xs)) = q)) (PreH13 : (((@Zlength Int) (ys)) = q)) (PreH14 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH16 : (PeriodsOK periods)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= q)) (PreH21 : ((0 : Int) <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH25 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH26 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH27 : (((@Zlength Int) (arr)) = n)) (PreH28 : (PeriodsOK arr)) (PreH29 : (((@Zlength Int) (answers)) = nout)) (PreH30 : (CellsShaped cells)) (PreH31 : (TreeOK cells arr 1 1 n)) (PreH32 : (QueryStepsOK queries states i)) (PreH33 : (AnswersOK queries states answers i)) ,
  TT && emp 
|--
  “ (((@Znth (List Int)) (i) (states) ((@List.nil Int))) = ((@Znth (List Int)) ((i + 1)) (states) ((@List.nil Int)))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (kinds))) ” &&
  “ ((0 : Int) <= ((AskCount (queries) (i)) + 1)) ” &&
  “ (((AskCount (queries) (i)) + 1) <= (i + 1)) ” &&
  “ (((AskCount (queries) (i)) + 1) = (AskCount (queries) ((i + 1)))) ” &&
  “ (((@Zlength (List Int)) (states)) = ((i + 1) + 1)) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) ((i + 1)) (states) ((@List.nil Int))))) = ((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int)))))) ” &&
  “ (PeriodsOK ((@Znth (List Int)) ((i + 1)) (states) ((@List.nil Int)))) ” &&
  “ (((@Zlength Int) ((answers ++ ((cross ((QuerySlice (((@Znth (List Int)) (i) (states) ((@List.nil Int)))) (1) (((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int)))))) ((Znth i xs (0 : Int))) (((Znth i ys (0 : Int)) - 1)))) ((0 : Int))) :: (@List.nil Int))))) = ((AskCount (queries) (i)) + 1)) ” &&
  “ (TreeOK cells ((@Znth (List Int)) ((i + 1)) (states) ((@List.nil Int))) 1 1 ((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int)))))) ” &&
  “ (QueryStepsOK queries states (i + 1)) ” &&
  “ (AnswersOK queries states (answers ++ ((cross ((QuerySlice (((@Znth (List Int)) (i) (states) ((@List.nil Int)))) (1) (((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int)))))) ((Znth i xs (0 : Int))) (((Znth i ys (0 : Int)) - 1)))) ((0 : Int))) :: (@List.nil Int))) (i + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (q : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (1) (n) ((Znth i xs (0 : Int))) (((Znth i ys (0 : Int)) - 1)))) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= ((0 : Int) + (2 * ((n - 1) + 1))))) (PreH4 : ((Znth i kinds (0 : Int)) ≠ 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Int) (periods)) = n)) (PreH11 : (((@Zlength Int) (kinds)) = q)) (PreH12 : (((@Zlength Int) (xs)) = q)) (PreH13 : (((@Zlength Int) (ys)) = q)) (PreH14 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH16 : (PeriodsOK periods)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= q)) (PreH21 : ((0 : Int) <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH25 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH26 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH27 : (((@Zlength Int) (arr)) = n)) (PreH28 : (PeriodsOK arr)) (PreH29 : (((@Zlength Int) (answers)) = nout)) (PreH30 : (CellsShaped cells)) (PreH31 : (TreeOK cells arr 1 1 n)) (PreH32 : (QueryStepsOK queries states i)) (PreH33 : (AnswersOK queries states answers i)) ,
  (((@Znth (List Int)) (i) (states) ((@List.nil Int))) = ((@Znth (List Int)) ((i + 1)) (states) ((@List.nil Int))))

noncomputable def solver_entail_wit_5_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (q : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (1) (n) ((Znth i xs (0 : Int))) (((Znth i ys (0 : Int)) - 1)))) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= ((0 : Int) + (2 * ((n - 1) + 1))))) (PreH4 : ((Znth i kinds (0 : Int)) ≠ 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Int) (periods)) = n)) (PreH11 : (((@Zlength Int) (kinds)) = q)) (PreH12 : (((@Zlength Int) (xs)) = q)) (PreH13 : (((@Zlength Int) (ys)) = q)) (PreH14 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH16 : (PeriodsOK periods)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= q)) (PreH21 : ((0 : Int) <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH25 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH26 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH27 : (((@Zlength Int) (arr)) = n)) (PreH28 : (PeriodsOK arr)) (PreH29 : (((@Zlength Int) (answers)) = nout)) (PreH30 : (CellsShaped cells)) (PreH31 : (TreeOK cells arr 1 1 n)) (PreH32 : (QueryStepsOK queries states i)) (PreH33 : (AnswersOK queries states answers i)) ,
  ((0 : Int) <= (i + 1))

noncomputable def solver_entail_wit_5_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (q : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (1) (n) ((Znth i xs (0 : Int))) (((Znth i ys (0 : Int)) - 1)))) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= ((0 : Int) + (2 * ((n - 1) + 1))))) (PreH4 : ((Znth i kinds (0 : Int)) ≠ 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Int) (periods)) = n)) (PreH11 : (((@Zlength Int) (kinds)) = q)) (PreH12 : (((@Zlength Int) (xs)) = q)) (PreH13 : (((@Zlength Int) (ys)) = q)) (PreH14 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH16 : (PeriodsOK periods)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= q)) (PreH21 : ((0 : Int) <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH25 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH26 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH27 : (((@Zlength Int) (arr)) = n)) (PreH28 : (PeriodsOK arr)) (PreH29 : (((@Zlength Int) (answers)) = nout)) (PreH30 : (CellsShaped cells)) (PreH31 : (TreeOK cells arr 1 1 n)) (PreH32 : (QueryStepsOK queries states i)) (PreH33 : (AnswersOK queries states answers i)) ,
  ((i + 1) <= ((@Zlength Int) (kinds)))

noncomputable def solver_entail_wit_5_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (q : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (1) (n) ((Znth i xs (0 : Int))) (((Znth i ys (0 : Int)) - 1)))) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= ((0 : Int) + (2 * ((n - 1) + 1))))) (PreH4 : ((Znth i kinds (0 : Int)) ≠ 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Int) (periods)) = n)) (PreH11 : (((@Zlength Int) (kinds)) = q)) (PreH12 : (((@Zlength Int) (xs)) = q)) (PreH13 : (((@Zlength Int) (ys)) = q)) (PreH14 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH16 : (PeriodsOK periods)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= q)) (PreH21 : ((0 : Int) <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH25 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH26 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH27 : (((@Zlength Int) (arr)) = n)) (PreH28 : (PeriodsOK arr)) (PreH29 : (((@Zlength Int) (answers)) = nout)) (PreH30 : (CellsShaped cells)) (PreH31 : (TreeOK cells arr 1 1 n)) (PreH32 : (QueryStepsOK queries states i)) (PreH33 : (AnswersOK queries states answers i)) ,
  ((0 : Int) <= ((AskCount (queries) (i)) + 1))

noncomputable def solver_entail_wit_5_2_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (q : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (1) (n) ((Znth i xs (0 : Int))) (((Znth i ys (0 : Int)) - 1)))) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= ((0 : Int) + (2 * ((n - 1) + 1))))) (PreH4 : ((Znth i kinds (0 : Int)) ≠ 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Int) (periods)) = n)) (PreH11 : (((@Zlength Int) (kinds)) = q)) (PreH12 : (((@Zlength Int) (xs)) = q)) (PreH13 : (((@Zlength Int) (ys)) = q)) (PreH14 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH16 : (PeriodsOK periods)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= q)) (PreH21 : ((0 : Int) <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH25 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH26 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH27 : (((@Zlength Int) (arr)) = n)) (PreH28 : (PeriodsOK arr)) (PreH29 : (((@Zlength Int) (answers)) = nout)) (PreH30 : (CellsShaped cells)) (PreH31 : (TreeOK cells arr 1 1 n)) (PreH32 : (QueryStepsOK queries states i)) (PreH33 : (AnswersOK queries states answers i)) ,
  (((AskCount (queries) (i)) + 1) <= (i + 1))

noncomputable def solver_entail_wit_5_2_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (q : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (1) (n) ((Znth i xs (0 : Int))) (((Znth i ys (0 : Int)) - 1)))) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= ((0 : Int) + (2 * ((n - 1) + 1))))) (PreH4 : ((Znth i kinds (0 : Int)) ≠ 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Int) (periods)) = n)) (PreH11 : (((@Zlength Int) (kinds)) = q)) (PreH12 : (((@Zlength Int) (xs)) = q)) (PreH13 : (((@Zlength Int) (ys)) = q)) (PreH14 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH16 : (PeriodsOK periods)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= q)) (PreH21 : ((0 : Int) <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH25 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH26 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH27 : (((@Zlength Int) (arr)) = n)) (PreH28 : (PeriodsOK arr)) (PreH29 : (((@Zlength Int) (answers)) = nout)) (PreH30 : (CellsShaped cells)) (PreH31 : (TreeOK cells arr 1 1 n)) (PreH32 : (QueryStepsOK queries states i)) (PreH33 : (AnswersOK queries states answers i)) ,
  (((AskCount (queries) (i)) + 1) = (AskCount (queries) ((i + 1))))

noncomputable def solver_entail_wit_5_2_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (q : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (1) (n) ((Znth i xs (0 : Int))) (((Znth i ys (0 : Int)) - 1)))) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= ((0 : Int) + (2 * ((n - 1) + 1))))) (PreH4 : ((Znth i kinds (0 : Int)) ≠ 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Int) (periods)) = n)) (PreH11 : (((@Zlength Int) (kinds)) = q)) (PreH12 : (((@Zlength Int) (xs)) = q)) (PreH13 : (((@Zlength Int) (ys)) = q)) (PreH14 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH16 : (PeriodsOK periods)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= q)) (PreH21 : ((0 : Int) <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH25 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH26 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH27 : (((@Zlength Int) (arr)) = n)) (PreH28 : (PeriodsOK arr)) (PreH29 : (((@Zlength Int) (answers)) = nout)) (PreH30 : (CellsShaped cells)) (PreH31 : (TreeOK cells arr 1 1 n)) (PreH32 : (QueryStepsOK queries states i)) (PreH33 : (AnswersOK queries states answers i)) ,
  (((@Zlength (List Int)) (states)) = ((i + 1) + 1))

noncomputable def solver_entail_wit_5_2_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (q : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (1) (n) ((Znth i xs (0 : Int))) (((Znth i ys (0 : Int)) - 1)))) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= ((0 : Int) + (2 * ((n - 1) + 1))))) (PreH4 : ((Znth i kinds (0 : Int)) ≠ 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Int) (periods)) = n)) (PreH11 : (((@Zlength Int) (kinds)) = q)) (PreH12 : (((@Zlength Int) (xs)) = q)) (PreH13 : (((@Zlength Int) (ys)) = q)) (PreH14 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH16 : (PeriodsOK periods)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= q)) (PreH21 : ((0 : Int) <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH25 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH26 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH27 : (((@Zlength Int) (arr)) = n)) (PreH28 : (PeriodsOK arr)) (PreH29 : (((@Zlength Int) (answers)) = nout)) (PreH30 : (CellsShaped cells)) (PreH31 : (TreeOK cells arr 1 1 n)) (PreH32 : (QueryStepsOK queries states i)) (PreH33 : (AnswersOK queries states answers i)) ,
  (((@Zlength Int) (((@Znth (List Int)) ((i + 1)) (states) ((@List.nil Int))))) = ((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))))))

noncomputable def solver_entail_wit_5_2_split_goal_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (q : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (1) (n) ((Znth i xs (0 : Int))) (((Znth i ys (0 : Int)) - 1)))) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= ((0 : Int) + (2 * ((n - 1) + 1))))) (PreH4 : ((Znth i kinds (0 : Int)) ≠ 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Int) (periods)) = n)) (PreH11 : (((@Zlength Int) (kinds)) = q)) (PreH12 : (((@Zlength Int) (xs)) = q)) (PreH13 : (((@Zlength Int) (ys)) = q)) (PreH14 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH16 : (PeriodsOK periods)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= q)) (PreH21 : ((0 : Int) <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH25 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH26 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH27 : (((@Zlength Int) (arr)) = n)) (PreH28 : (PeriodsOK arr)) (PreH29 : (((@Zlength Int) (answers)) = nout)) (PreH30 : (CellsShaped cells)) (PreH31 : (TreeOK cells arr 1 1 n)) (PreH32 : (QueryStepsOK queries states i)) (PreH33 : (AnswersOK queries states answers i)) ,
  (PeriodsOK ((@Znth (List Int)) ((i + 1)) (states) ((@List.nil Int))))

noncomputable def solver_entail_wit_5_2_split_goal_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (q : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (1) (n) ((Znth i xs (0 : Int))) (((Znth i ys (0 : Int)) - 1)))) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= ((0 : Int) + (2 * ((n - 1) + 1))))) (PreH4 : ((Znth i kinds (0 : Int)) ≠ 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Int) (periods)) = n)) (PreH11 : (((@Zlength Int) (kinds)) = q)) (PreH12 : (((@Zlength Int) (xs)) = q)) (PreH13 : (((@Zlength Int) (ys)) = q)) (PreH14 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH16 : (PeriodsOK periods)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= q)) (PreH21 : ((0 : Int) <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH25 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH26 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH27 : (((@Zlength Int) (arr)) = n)) (PreH28 : (PeriodsOK arr)) (PreH29 : (((@Zlength Int) (answers)) = nout)) (PreH30 : (CellsShaped cells)) (PreH31 : (TreeOK cells arr 1 1 n)) (PreH32 : (QueryStepsOK queries states i)) (PreH33 : (AnswersOK queries states answers i)) ,
  (((@Zlength Int) ((answers ++ ((cross ((QuerySlice (((@Znth (List Int)) (i) (states) ((@List.nil Int)))) (1) (((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int)))))) ((Znth i xs (0 : Int))) (((Znth i ys (0 : Int)) - 1)))) ((0 : Int))) :: (@List.nil Int))))) = ((AskCount (queries) (i)) + 1))

noncomputable def solver_entail_wit_5_2_split_goal_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (q : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (1) (n) ((Znth i xs (0 : Int))) (((Znth i ys (0 : Int)) - 1)))) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= ((0 : Int) + (2 * ((n - 1) + 1))))) (PreH4 : ((Znth i kinds (0 : Int)) ≠ 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Int) (periods)) = n)) (PreH11 : (((@Zlength Int) (kinds)) = q)) (PreH12 : (((@Zlength Int) (xs)) = q)) (PreH13 : (((@Zlength Int) (ys)) = q)) (PreH14 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH16 : (PeriodsOK periods)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= q)) (PreH21 : ((0 : Int) <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH25 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH26 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH27 : (((@Zlength Int) (arr)) = n)) (PreH28 : (PeriodsOK arr)) (PreH29 : (((@Zlength Int) (answers)) = nout)) (PreH30 : (CellsShaped cells)) (PreH31 : (TreeOK cells arr 1 1 n)) (PreH32 : (QueryStepsOK queries states i)) (PreH33 : (AnswersOK queries states answers i)) ,
  (TreeOK cells ((@Znth (List Int)) ((i + 1)) (states) ((@List.nil Int))) 1 1 ((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))))))

noncomputable def solver_entail_wit_5_2_split_goal_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (q : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (1) (n) ((Znth i xs (0 : Int))) (((Znth i ys (0 : Int)) - 1)))) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= ((0 : Int) + (2 * ((n - 1) + 1))))) (PreH4 : ((Znth i kinds (0 : Int)) ≠ 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Int) (periods)) = n)) (PreH11 : (((@Zlength Int) (kinds)) = q)) (PreH12 : (((@Zlength Int) (xs)) = q)) (PreH13 : (((@Zlength Int) (ys)) = q)) (PreH14 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH16 : (PeriodsOK periods)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= q)) (PreH21 : ((0 : Int) <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH25 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH26 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH27 : (((@Zlength Int) (arr)) = n)) (PreH28 : (PeriodsOK arr)) (PreH29 : (((@Zlength Int) (answers)) = nout)) (PreH30 : (CellsShaped cells)) (PreH31 : (TreeOK cells arr 1 1 n)) (PreH32 : (QueryStepsOK queries states i)) (PreH33 : (AnswersOK queries states answers i)) ,
  (QueryStepsOK queries states (i + 1))

noncomputable def solver_entail_wit_5_2_split_goal_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (q : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (1) (n) ((Znth i xs (0 : Int))) (((Znth i ys (0 : Int)) - 1)))) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= ((0 : Int) + (2 * ((n - 1) + 1))))) (PreH4 : ((Znth i kinds (0 : Int)) ≠ 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Int) (periods)) = n)) (PreH11 : (((@Zlength Int) (kinds)) = q)) (PreH12 : (((@Zlength Int) (xs)) = q)) (PreH13 : (((@Zlength Int) (ys)) = q)) (PreH14 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH16 : (PeriodsOK periods)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= q)) (PreH21 : ((0 : Int) <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH25 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH26 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH27 : (((@Zlength Int) (arr)) = n)) (PreH28 : (PeriodsOK arr)) (PreH29 : (((@Zlength Int) (answers)) = nout)) (PreH30 : (CellsShaped cells)) (PreH31 : (TreeOK cells arr 1 1 n)) (PreH32 : (QueryStepsOK queries states i)) (PreH33 : (AnswersOK queries states answers i)) ,
  (AnswersOK queries states (answers ++ ((cross ((QuerySlice (((@Znth (List Int)) (i) (states) ((@List.nil Int)))) (1) (((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int)))))) ((Znth i xs (0 : Int))) (((Znth i ys (0 : Int)) - 1)))) ((0 : Int))) :: (@List.nil Int))) (i + 1))

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) ,
forall (PreH1 : (i >= q)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= q)) (PreH5 : (q <= 100000)) (PreH6 : (((@Zlength Int) (periods)) = n)) (PreH7 : (((@Zlength Int) (kinds)) = q)) (PreH8 : (((@Zlength Int) (xs)) = q)) (PreH9 : (((@Zlength Int) (ys)) = q)) (PreH10 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH12 : (PeriodsOK periods)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= q)) (PreH17 : ((0 : Int) <= nout)) (PreH18 : (nout <= i)) (PreH19 : (nout = (AskCount (queries) (i)))) (PreH20 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH21 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH22 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH23 : (((@Zlength Int) (arr)) = n)) (PreH24 : (PeriodsOK arr)) (PreH25 : (((@Zlength Int) (answers)) = nout)) (PreH26 : (CellsShaped cells)) (PreH27 : (TreeOK cells arr 1 1 n)) (PreH28 : (QueryStepsOK queries states i)) (PreH29 : (AnswersOK queries states answers i)) ,
  (intArray.seg a 1 (n + 1) periods)
  ** (charArray.full type q kinds)
  ** (intArray.full qx q xs)
  ** (intArray.full qy q ys)
  ** (intArray.full out nout answers)
  ** (intArray.undef_seg out nout q)
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  EX answers_2 : (List Int), EX cells_2 : (List (List (Option Int))),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_lib.Spec  periods queries answers_2) ” &&
  “ (nout = ((@Zlength Int) (answers_2))) ” &&
  “ (((@Zlength (List (Option Int))) (cells_2)) = 400020) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < 400020)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (i_2) (cells_2) ((@List.nil (Option Int)))))) = 60)) ”
  &&  (intArray.seg a 1 (n + 1) periods)
  ** (charArray.full type q kinds)
  ** (intArray.full qx q xs)
  ** (intArray.full qy q ys)
  ** (intArray.full out nout answers_2)
  ** (intArray.undef_seg out nout q)
  ** (intArray.seg_shape ( &( "a_" ) ) 1 (n + 1))
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells_2)
) ∨
(
forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (q : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) ,
forall (PreH1 : (i >= q)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= q)) (PreH5 : (q <= 100000)) (PreH6 : (((@Zlength Int) (periods)) = n)) (PreH7 : (((@Zlength Int) (kinds)) = q)) (PreH8 : (((@Zlength Int) (xs)) = q)) (PreH9 : (((@Zlength Int) (ys)) = q)) (PreH10 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH12 : (PeriodsOK periods)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= q)) (PreH17 : ((0 : Int) <= nout)) (PreH18 : (nout <= i)) (PreH19 : (nout = (AskCount (queries) (i)))) (PreH20 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH21 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH22 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH23 : (((@Zlength Int) (arr)) = n)) (PreH24 : (PeriodsOK arr)) (PreH25 : (((@Zlength Int) (answers)) = nout)) (PreH26 : (CellsShaped cells)) (PreH27 : (TreeOK cells arr 1 1 n)) (PreH28 : (QueryStepsOK queries states i)) (PreH29 : (AnswersOK queries states answers i)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  EX cells_2 : (List (List (Option Int))),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_lib.Spec  periods queries answers) ” &&
  “ (nout = ((@Zlength Int) (answers))) ” &&
  “ (((@Zlength (List (Option Int))) (cells_2)) = 400020) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < 400020)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (i_2) (cells_2) ((@List.nil (Option Int)))))) = 60)) ”
  &&  (intArray.seg_shape ( &( "a_" ) ) 1 (n + 1))
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells_2)
)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (periods)))) (PreH4 : (1 <= q)) (PreH5 : (q <= 100000)) (PreH6 : (q = ((@Zlength Int) (kinds)))) (PreH7 : (((@Zlength Int) (xs)) = q)) (PreH8 : (((@Zlength Int) (ys)) = q)) (PreH9 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((2 <= (Znth i periods (0 : Int))) ∧ ((Znth i periods (0 : Int)) <= 6)))) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < q)) -> (((@Znth ((Int × Int) × Int)) (i) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth i kinds (0 : Int))) ((Znth i xs (0 : Int))))) ((Znth i ys (0 : Int))))))) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < q)) -> ((((((Znth i kinds (0 : Int)) = 65) ∧ (1 <= (Znth i xs (0 : Int)))) ∧ ((Znth i xs (0 : Int)) < (Znth i ys (0 : Int)))) ∧ ((Znth i ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth i kinds (0 : Int)) = 67) ∧ (1 <= (Znth i xs (0 : Int)))) ∧ ((Znth i xs (0 : Int)) <= n)) ∧ (2 <= (Znth i ys (0 : Int)))) ∧ ((Znth i ys (0 : Int)) <= 6))))) ,
  (intArray.seg a 1 (n + 1) periods)
  ** (charArray.full type q kinds)
  ** (intArray.full qx q xs)
  ** (intArray.full qy q ys)
  ** (intArray.undef_full out q)
  ** (intArray.undef_seg ( &( "a_" ) ) 1 (n + 1))
  ** (intArray2.undef_full ( &( "seg" ) ) 400020 60)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (periods))) ” &&
  “ (1 <= q) ” &&
  “ (q <= 100000) ” &&
  “ (q = ((@Zlength Int) (kinds))) ” &&
  “ (((@Zlength Int) (xs)) = q) ” &&
  “ (((@Zlength Int) (ys)) = q) ” &&
  “ (((@Zlength ((Int × Int) × Int)) (queries)) = q) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((2 <= (Znth i periods (0 : Int))) ∧ ((Znth i periods (0 : Int)) <= 6))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < q)) -> (((@Znth ((Int × Int) × Int)) (i) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth i kinds (0 : Int))) ((Znth i xs (0 : Int))))) ((Znth i ys (0 : Int)))))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < q)) -> ((((((Znth i kinds (0 : Int)) = 65) ∧ (1 <= (Znth i xs (0 : Int)))) ∧ ((Znth i xs (0 : Int)) < (Znth i ys (0 : Int)))) ∧ ((Znth i ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth i kinds (0 : Int)) = 67) ∧ (1 <= (Znth i xs (0 : Int)))) ∧ ((Znth i xs (0 : Int)) <= n)) ∧ (2 <= (Znth i ys (0 : Int)))) ∧ ((Znth i ys (0 : Int)) <= 6)))) ”
  &&  (intArray2.undef_full ( &( "seg" ) ) 400020 60)
  ** (intArray.seg a 1 (n + 1) periods)
  ** (charArray.full type q kinds)
  ** (intArray.full qx q xs)
  ** (intArray.full qy q ys)
  ** (intArray.undef_full out q)
  ** (intArray.undef_seg ( &( "a_" ) ) 1 (n + 1))

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (copied : (List Int)) (cells0 : (List (List (Option Int)))) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= q)) (PreH5 : (q <= 100000)) (PreH6 : (((@Zlength Int) (periods)) = n)) (PreH7 : (((@Zlength Int) (kinds)) = q)) (PreH8 : (((@Zlength Int) (xs)) = q)) (PreH9 : (((@Zlength Int) (ys)) = q)) (PreH10 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH12 : (PeriodsOK periods)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1))) (PreH17 : (copied = (NodeSlice (periods) (1) ((i - 1))))) (PreH18 : (CellsShaped cells0)) ,
  (intArray.seg a 1 (n + 1) periods)
  ** (intArray.seg ( &( "a_" ) ) 1 i copied)
  ** (intArray.undef_seg ( &( "a_" ) ) i (n + 1))
  ** (charArray.full type q kinds)
  ** (intArray.full qx q xs)
  ** (intArray.full qy q ys)
  ** (intArray.undef_full out q)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0)
|--
  “ (i <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 100000) ” &&
  “ (((@Zlength Int) (periods)) = n) ” &&
  “ (((@Zlength Int) (kinds)) = q) ” &&
  “ (((@Zlength Int) (xs)) = q) ” &&
  “ (((@Zlength Int) (ys)) = q) ” &&
  “ (((@Zlength ((Int × Int) × Int)) (queries)) = q) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6))) ” &&
  “ (PeriodsOK periods) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int)))))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6)))) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ (copied = (NodeSlice (periods) (1) ((i - 1)))) ” &&
  “ (CellsShaped cells0) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth (i - 1) periods (0 : Int))))
  ** (intArray.missing_i a i 1 (n + 1) periods)
  ** (intArray.seg ( &( "a_" ) ) 1 i copied)
  ** (intArray.undef_seg ( &( "a_" ) ) i (n + 1))
  ** (charArray.full type q kinds)
  ** (intArray.full qx q xs)
  ** (intArray.full qy q ys)
  ** (intArray.undef_full out q)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0)

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (copied : (List Int)) (cells0 : (List (List (Option Int)))) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= q)) (PreH5 : (q <= 100000)) (PreH6 : (((@Zlength Int) (periods)) = n)) (PreH7 : (((@Zlength Int) (kinds)) = q)) (PreH8 : (((@Zlength Int) (xs)) = q)) (PreH9 : (((@Zlength Int) (ys)) = q)) (PreH10 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH12 : (PeriodsOK periods)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1))) (PreH17 : (copied = (NodeSlice (periods) (1) ((i - 1))))) (PreH18 : (CellsShaped cells0)) ,
  (intArray.seg a 1 (n + 1) periods)
  ** (intArray.seg ( &( "a_" ) ) 1 i copied)
  ** (intArray.undef_seg ( &( "a_" ) ) i (n + 1))
  ** (charArray.full type q kinds)
  ** (intArray.full qx q xs)
  ** (intArray.full qy q ys)
  ** (intArray.undef_full out q)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0)
|--
  “ (i <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 100000) ” &&
  “ (((@Zlength Int) (periods)) = n) ” &&
  “ (((@Zlength Int) (kinds)) = q) ” &&
  “ (((@Zlength Int) (xs)) = q) ” &&
  “ (((@Zlength Int) (ys)) = q) ” &&
  “ (((@Zlength ((Int × Int) × Int)) (queries)) = q) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6))) ” &&
  “ (PeriodsOK periods) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int)))))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6)))) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ (copied = (NodeSlice (periods) (1) ((i - 1)))) ” &&
  “ (CellsShaped cells0) ”
  &&  (((( &( "a_" ) ) + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "a_" ) ) (i + 1) (n + 1))
  ** (intArray.seg a 1 (n + 1) periods)
  ** (intArray.seg ( &( "a_" ) ) 1 i copied)
  ** (charArray.full type q kinds)
  ** (intArray.full qx q xs)
  ** (intArray.full qy q ys)
  ** (intArray.undef_full out q)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0)

noncomputable def solver_partial_solve_wit_4_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (cells0 : (List (List (Option Int)))) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= q)) (PreH4 : (q <= 100000)) (PreH5 : (((@Zlength Int) (periods)) = n)) (PreH6 : (((@Zlength Int) (kinds)) = q)) (PreH7 : (((@Zlength Int) (xs)) = q)) (PreH8 : (((@Zlength Int) (ys)) = q)) (PreH9 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH11 : (PeriodsOK periods)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH14 : (CellsShaped cells0)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "type" ) )) # Ptr |-> (type))
  ** ((( &( "qx" ) )) # Ptr |-> (qx))
  ** ((( &( "qy" ) )) # Ptr |-> (qy))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.seg a 1 (n + 1) periods)
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) periods)
  ** (charArray.full type q kinds)
  ** (intArray.full qx q xs)
  ** (intArray.full qy q ys)
  ** (intArray.undef_full out q)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0)
|--
  “ (NodeFits 1 1 n) ”
) ∨
(
forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (cells0 : (List (List (Option Int)))) ,
forall (PreH1 : (q <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (q >= INT_MIN)) (PreH4 : (n >= INT_MIN)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= q)) (PreH8 : (q <= 100000)) (PreH9 : (((@Zlength Int) (periods)) = n)) (PreH10 : (((@Zlength Int) (kinds)) = q)) (PreH11 : (((@Zlength Int) (xs)) = q)) (PreH12 : (((@Zlength Int) (ys)) = q)) (PreH13 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH15 : (PeriodsOK periods)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH18 : (CellsShaped cells0)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "type" ) )) # Ptr |-> (type))
  ** ((( &( "qx" ) )) # Ptr |-> (qx))
  ** ((( &( "qy" ) )) # Ptr |-> (qy))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.seg a 1 (n + 1) periods)
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) periods)
  ** (charArray.full type q kinds)
  ** (intArray.full qx q xs)
  ** (intArray.full qy q ys)
  ** (intArray.undef_full out q)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0)
|--
  “ (NodeFits 1 1 n) ”
)

noncomputable def solver_partial_solve_wit_4_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (cells0 : (List (List (Option Int)))) ,
forall (PreH1 : (q <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (q >= INT_MIN)) (PreH4 : (n >= INT_MIN)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= q)) (PreH8 : (q <= 100000)) (PreH9 : (((@Zlength Int) (periods)) = n)) (PreH10 : (((@Zlength Int) (kinds)) = q)) (PreH11 : (((@Zlength Int) (xs)) = q)) (PreH12 : (((@Zlength Int) (ys)) = q)) (PreH13 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH15 : (PeriodsOK periods)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH18 : (CellsShaped cells0)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "type" ) )) # Ptr |-> (type))
  ** ((( &( "qx" ) )) # Ptr |-> (qx))
  ** ((( &( "qy" ) )) # Ptr |-> (qy))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.seg a 1 (n + 1) periods)
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) periods)
  ** (charArray.full type q kinds)
  ** (intArray.full qx q xs)
  ** (intArray.full qy q ys)
  ** (intArray.undef_full out q)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0)
|--
  “ (NodeFits 1 1 n) ”

noncomputable def solver_partial_solve_wit_4_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (cells0 : (List (List (Option Int)))) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= q)) (PreH4 : (q <= 100000)) (PreH5 : (((@Zlength Int) (periods)) = n)) (PreH6 : (((@Zlength Int) (kinds)) = q)) (PreH7 : (((@Zlength Int) (xs)) = q)) (PreH8 : (((@Zlength Int) (ys)) = q)) (PreH9 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH11 : (PeriodsOK periods)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH14 : (CellsShaped cells0)) ,
  (intArray.seg a 1 (n + 1) periods)
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) periods)
  ** (charArray.full type q kinds)
  ** (intArray.full qx q xs)
  ** (intArray.full qy q ys)
  ** (intArray.undef_full out q)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0)
|--
  “ (NodeFits 1 1 n) ” &&
  “ (n <= n) ” &&
  “ (n = ((@Zlength Int) (periods))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (PeriodsOK periods) ” &&
  “ (CellsShaped cells0) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 100000) ” &&
  “ (((@Zlength Int) (periods)) = n) ” &&
  “ (((@Zlength Int) (kinds)) = q) ” &&
  “ (((@Zlength Int) (xs)) = q) ” &&
  “ (((@Zlength Int) (ys)) = q) ” &&
  “ (((@Zlength ((Int × Int) × Int)) (queries)) = q) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6))) ” &&
  “ (PeriodsOK periods) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int)))))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6)))) ” &&
  “ (CellsShaped cells0) ”
  &&  (intArray.seg ( &( "a_" ) ) 1 (n + 1) periods)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0)
  ** (intArray.seg a 1 (n + 1) periods)
  ** (charArray.full type q kinds)
  ** (intArray.full qx q xs)
  ** (intArray.full qy q ys)
  ** (intArray.undef_full out q)

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  solver_partial_solve_wit_4_pure (programVariables := programVariables) -> solver_partial_solve_wit_4_aux (programVariables := programVariables)

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= q)) (PreH5 : (q <= 100000)) (PreH6 : (((@Zlength Int) (periods)) = n)) (PreH7 : (((@Zlength Int) (kinds)) = q)) (PreH8 : (((@Zlength Int) (xs)) = q)) (PreH9 : (((@Zlength Int) (ys)) = q)) (PreH10 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH12 : (PeriodsOK periods)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= q)) (PreH17 : ((0 : Int) <= nout)) (PreH18 : (nout <= i)) (PreH19 : (nout = (AskCount (queries) (i)))) (PreH20 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH21 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH22 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH23 : (((@Zlength Int) (arr)) = n)) (PreH24 : (PeriodsOK arr)) (PreH25 : (((@Zlength Int) (answers)) = nout)) (PreH26 : (CellsShaped cells)) (PreH27 : (TreeOK cells arr 1 1 n)) (PreH28 : (QueryStepsOK queries states i)) (PreH29 : (AnswersOK queries states answers i)) ,
  (intArray.seg a 1 (n + 1) periods)
  ** (charArray.full type q kinds)
  ** (intArray.full qx q xs)
  ** (intArray.full qy q ys)
  ** (intArray.full out nout answers)
  ** (intArray.undef_seg out nout q)
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (i < q) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 100000) ” &&
  “ (((@Zlength Int) (periods)) = n) ” &&
  “ (((@Zlength Int) (kinds)) = q) ” &&
  “ (((@Zlength Int) (xs)) = q) ” &&
  “ (((@Zlength Int) (ys)) = q) ” &&
  “ (((@Zlength ((Int × Int) × Int)) (queries)) = q) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6))) ” &&
  “ (PeriodsOK periods) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int)))))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6)))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= q) ” &&
  “ ((0 : Int) <= nout) ” &&
  “ (nout <= i) ” &&
  “ (nout = (AskCount (queries) (i))) ” &&
  “ (((@Zlength (List Int)) (states)) = (i + 1)) ” &&
  “ (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods) ” &&
  “ (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int)))) ” &&
  “ (((@Zlength Int) (arr)) = n) ” &&
  “ (PeriodsOK arr) ” &&
  “ (((@Zlength Int) (answers)) = nout) ” &&
  “ (CellsShaped cells) ” &&
  “ (TreeOK cells arr 1 1 n) ” &&
  “ (QueryStepsOK queries states i) ” &&
  “ (AnswersOK queries states answers i) ”
  &&  (((type + (i * sizeof(CHAR)))) # Char |-> ((Znth i kinds (0 : Int))))
  ** (charArray.missing_i type i (0 : Int) q kinds)
  ** (intArray.seg a 1 (n + 1) periods)
  ** (intArray.full qx q xs)
  ** (intArray.full qy q ys)
  ** (intArray.full out nout answers)
  ** (intArray.undef_seg out nout q)
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)

noncomputable def solver_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) ,
forall (PreH1 : ((Znth i kinds (0 : Int)) = 67)) (PreH2 : (i < q)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= q)) (PreH6 : (q <= 100000)) (PreH7 : (((@Zlength Int) (periods)) = n)) (PreH8 : (((@Zlength Int) (kinds)) = q)) (PreH9 : (((@Zlength Int) (xs)) = q)) (PreH10 : (((@Zlength Int) (ys)) = q)) (PreH11 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH13 : (PeriodsOK periods)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= q)) (PreH18 : ((0 : Int) <= nout)) (PreH19 : (nout <= i)) (PreH20 : (nout = (AskCount (queries) (i)))) (PreH21 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH22 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH23 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH24 : (((@Zlength Int) (arr)) = n)) (PreH25 : (PeriodsOK arr)) (PreH26 : (((@Zlength Int) (answers)) = nout)) (PreH27 : (CellsShaped cells)) (PreH28 : (TreeOK cells arr 1 1 n)) (PreH29 : (QueryStepsOK queries states i)) (PreH30 : (AnswersOK queries states answers i)) ,
  (charArray.full type q kinds)
  ** (intArray.seg a 1 (n + 1) periods)
  ** (intArray.full qx q xs)
  ** (intArray.full qy q ys)
  ** (intArray.full out nout answers)
  ** (intArray.undef_seg out nout q)
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((Znth i kinds (0 : Int)) = 67) ” &&
  “ (i < q) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 100000) ” &&
  “ (((@Zlength Int) (periods)) = n) ” &&
  “ (((@Zlength Int) (kinds)) = q) ” &&
  “ (((@Zlength Int) (xs)) = q) ” &&
  “ (((@Zlength Int) (ys)) = q) ” &&
  “ (((@Zlength ((Int × Int) × Int)) (queries)) = q) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6))) ” &&
  “ (PeriodsOK periods) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int)))))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6)))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= q) ” &&
  “ ((0 : Int) <= nout) ” &&
  “ (nout <= i) ” &&
  “ (nout = (AskCount (queries) (i))) ” &&
  “ (((@Zlength (List Int)) (states)) = (i + 1)) ” &&
  “ (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods) ” &&
  “ (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int)))) ” &&
  “ (((@Zlength Int) (arr)) = n) ” &&
  “ (PeriodsOK arr) ” &&
  “ (((@Zlength Int) (answers)) = nout) ” &&
  “ (CellsShaped cells) ” &&
  “ (TreeOK cells arr 1 1 n) ” &&
  “ (QueryStepsOK queries states i) ” &&
  “ (AnswersOK queries states answers i) ”
  &&  (((qx + (i * sizeof(INT)))) # Int |-> ((Znth i xs (0 : Int))))
  ** (intArray.missing_i qx i (0 : Int) q xs)
  ** (charArray.full type q kinds)
  ** (intArray.seg a 1 (n + 1) periods)
  ** (intArray.full qy q ys)
  ** (intArray.full out nout answers)
  ** (intArray.undef_seg out nout q)
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)

noncomputable def solver_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) ,
forall (PreH1 : ((Znth i kinds (0 : Int)) = 67)) (PreH2 : (i < q)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= q)) (PreH6 : (q <= 100000)) (PreH7 : (((@Zlength Int) (periods)) = n)) (PreH8 : (((@Zlength Int) (kinds)) = q)) (PreH9 : (((@Zlength Int) (xs)) = q)) (PreH10 : (((@Zlength Int) (ys)) = q)) (PreH11 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH13 : (PeriodsOK periods)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= q)) (PreH18 : ((0 : Int) <= nout)) (PreH19 : (nout <= i)) (PreH20 : (nout = (AskCount (queries) (i)))) (PreH21 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH22 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH23 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH24 : (((@Zlength Int) (arr)) = n)) (PreH25 : (PeriodsOK arr)) (PreH26 : (((@Zlength Int) (answers)) = nout)) (PreH27 : (CellsShaped cells)) (PreH28 : (TreeOK cells arr 1 1 n)) (PreH29 : (QueryStepsOK queries states i)) (PreH30 : (AnswersOK queries states answers i)) ,
  (intArray.full qx q xs)
  ** (charArray.full type q kinds)
  ** (intArray.seg a 1 (n + 1) periods)
  ** (intArray.full qy q ys)
  ** (intArray.full out nout answers)
  ** (intArray.undef_seg out nout q)
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((Znth i kinds (0 : Int)) = 67) ” &&
  “ (i < q) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 100000) ” &&
  “ (((@Zlength Int) (periods)) = n) ” &&
  “ (((@Zlength Int) (kinds)) = q) ” &&
  “ (((@Zlength Int) (xs)) = q) ” &&
  “ (((@Zlength Int) (ys)) = q) ” &&
  “ (((@Zlength ((Int × Int) × Int)) (queries)) = q) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6))) ” &&
  “ (PeriodsOK periods) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int)))))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6)))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= q) ” &&
  “ ((0 : Int) <= nout) ” &&
  “ (nout <= i) ” &&
  “ (nout = (AskCount (queries) (i))) ” &&
  “ (((@Zlength (List Int)) (states)) = (i + 1)) ” &&
  “ (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods) ” &&
  “ (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int)))) ” &&
  “ (((@Zlength Int) (arr)) = n) ” &&
  “ (PeriodsOK arr) ” &&
  “ (((@Zlength Int) (answers)) = nout) ” &&
  “ (CellsShaped cells) ” &&
  “ (TreeOK cells arr 1 1 n) ” &&
  “ (QueryStepsOK queries states i) ” &&
  “ (AnswersOK queries states answers i) ”
  &&  (((qy + (i * sizeof(INT)))) # Int |-> ((Znth i ys (0 : Int))))
  ** (intArray.missing_i qy i (0 : Int) q ys)
  ** (intArray.full qx q xs)
  ** (charArray.full type q kinds)
  ** (intArray.seg a 1 (n + 1) periods)
  ** (intArray.full out nout answers)
  ** (intArray.undef_seg out nout q)
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)

noncomputable def solver_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) ,
forall (PreH1 : ((Znth i kinds (0 : Int)) = 67)) (PreH2 : (i < q)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= q)) (PreH6 : (q <= 100000)) (PreH7 : (((@Zlength Int) (periods)) = n)) (PreH8 : (((@Zlength Int) (kinds)) = q)) (PreH9 : (((@Zlength Int) (xs)) = q)) (PreH10 : (((@Zlength Int) (ys)) = q)) (PreH11 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH13 : (PeriodsOK periods)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= q)) (PreH18 : ((0 : Int) <= nout)) (PreH19 : (nout <= i)) (PreH20 : (nout = (AskCount (queries) (i)))) (PreH21 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH22 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH23 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH24 : (((@Zlength Int) (arr)) = n)) (PreH25 : (PeriodsOK arr)) (PreH26 : (((@Zlength Int) (answers)) = nout)) (PreH27 : (CellsShaped cells)) (PreH28 : (TreeOK cells arr 1 1 n)) (PreH29 : (QueryStepsOK queries states i)) (PreH30 : (AnswersOK queries states answers i)) ,
  (intArray.full qy q ys)
  ** (intArray.full qx q xs)
  ** (charArray.full type q kinds)
  ** (intArray.seg a 1 (n + 1) periods)
  ** (intArray.full out nout answers)
  ** (intArray.undef_seg out nout q)
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((Znth i kinds (0 : Int)) = 67) ” &&
  “ (i < q) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 100000) ” &&
  “ (((@Zlength Int) (periods)) = n) ” &&
  “ (((@Zlength Int) (kinds)) = q) ” &&
  “ (((@Zlength Int) (xs)) = q) ” &&
  “ (((@Zlength Int) (ys)) = q) ” &&
  “ (((@Zlength ((Int × Int) × Int)) (queries)) = q) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6))) ” &&
  “ (PeriodsOK periods) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int)))))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6)))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= q) ” &&
  “ ((0 : Int) <= nout) ” &&
  “ (nout <= i) ” &&
  “ (nout = (AskCount (queries) (i))) ” &&
  “ (((@Zlength (List Int)) (states)) = (i + 1)) ” &&
  “ (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods) ” &&
  “ (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int)))) ” &&
  “ (((@Zlength Int) (arr)) = n) ” &&
  “ (PeriodsOK arr) ” &&
  “ (((@Zlength Int) (answers)) = nout) ” &&
  “ (CellsShaped cells) ” &&
  “ (TreeOK cells arr 1 1 n) ” &&
  “ (QueryStepsOK queries states i) ” &&
  “ (AnswersOK queries states answers i) ”
  &&  (((( &( "a_" ) ) + ((Znth i xs (0 : Int)) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "a_" ) ) (Znth i xs (0 : Int)) 1 (n + 1) arr)
  ** (intArray.full qy q ys)
  ** (intArray.full qx q xs)
  ** (charArray.full type q kinds)
  ** (intArray.seg a 1 (n + 1) periods)
  ** (intArray.full out nout answers)
  ** (intArray.undef_seg out nout q)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)

noncomputable def solver_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) ,
forall (PreH1 : ((Znth i kinds (0 : Int)) = 67)) (PreH2 : (i < q)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= q)) (PreH6 : (q <= 100000)) (PreH7 : (((@Zlength Int) (periods)) = n)) (PreH8 : (((@Zlength Int) (kinds)) = q)) (PreH9 : (((@Zlength Int) (xs)) = q)) (PreH10 : (((@Zlength Int) (ys)) = q)) (PreH11 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH13 : (PeriodsOK periods)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= q)) (PreH18 : ((0 : Int) <= nout)) (PreH19 : (nout <= i)) (PreH20 : (nout = (AskCount (queries) (i)))) (PreH21 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH22 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH23 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH24 : (((@Zlength Int) (arr)) = n)) (PreH25 : (PeriodsOK arr)) (PreH26 : (((@Zlength Int) (answers)) = nout)) (PreH27 : (CellsShaped cells)) (PreH28 : (TreeOK cells arr 1 1 n)) (PreH29 : (QueryStepsOK queries states i)) (PreH30 : (AnswersOK queries states answers i)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) ((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr)))
  ** (intArray.full qy q ys)
  ** (intArray.full qx q xs)
  ** (charArray.full type q kinds)
  ** (intArray.seg a 1 (n + 1) periods)
  ** (intArray.full out nout answers)
  ** (intArray.undef_seg out nout q)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((Znth i kinds (0 : Int)) = 67) ” &&
  “ (i < q) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 100000) ” &&
  “ (((@Zlength Int) (periods)) = n) ” &&
  “ (((@Zlength Int) (kinds)) = q) ” &&
  “ (((@Zlength Int) (xs)) = q) ” &&
  “ (((@Zlength Int) (ys)) = q) ” &&
  “ (((@Zlength ((Int × Int) × Int)) (queries)) = q) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6))) ” &&
  “ (PeriodsOK periods) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int)))))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6)))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= q) ” &&
  “ ((0 : Int) <= nout) ” &&
  “ (nout <= i) ” &&
  “ (nout = (AskCount (queries) (i))) ” &&
  “ (((@Zlength (List Int)) (states)) = (i + 1)) ” &&
  “ (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods) ” &&
  “ (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int)))) ” &&
  “ (((@Zlength Int) (arr)) = n) ” &&
  “ (PeriodsOK arr) ” &&
  “ (((@Zlength Int) (answers)) = nout) ” &&
  “ (CellsShaped cells) ” &&
  “ (TreeOK cells arr 1 1 n) ” &&
  “ (QueryStepsOK queries states i) ” &&
  “ (AnswersOK queries states answers i) ”
  &&  (((qx + (i * sizeof(INT)))) # Int |-> ((Znth i xs (0 : Int))))
  ** (intArray.missing_i qx i (0 : Int) q xs)
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) ((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr)))
  ** (intArray.full qy q ys)
  ** (charArray.full type q kinds)
  ** (intArray.seg a 1 (n + 1) periods)
  ** (intArray.full out nout answers)
  ** (intArray.undef_seg out nout q)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)

noncomputable def solver_partial_solve_wit_10_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) ,
forall (PreH1 : ((Znth i kinds (0 : Int)) = 67)) (PreH2 : (i < q)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= q)) (PreH6 : (q <= 100000)) (PreH7 : (((@Zlength Int) (periods)) = n)) (PreH8 : (((@Zlength Int) (kinds)) = q)) (PreH9 : (((@Zlength Int) (xs)) = q)) (PreH10 : (((@Zlength Int) (ys)) = q)) (PreH11 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH13 : (PeriodsOK periods)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= q)) (PreH18 : ((0 : Int) <= nout)) (PreH19 : (nout <= i)) (PreH20 : (nout = (AskCount (queries) (i)))) (PreH21 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH22 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH23 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH24 : (((@Zlength Int) (arr)) = n)) (PreH25 : (PeriodsOK arr)) (PreH26 : (((@Zlength Int) (answers)) = nout)) (PreH27 : (CellsShaped cells)) (PreH28 : (TreeOK cells arr 1 1 n)) (PreH29 : (QueryStepsOK queries states i)) (PreH30 : (AnswersOK queries states answers i)) ,
  (intArray.full qx q xs)
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) ((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr)))
  ** (intArray.full qy q ys)
  ** (charArray.full type q kinds)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "type" ) )) # Ptr |-> (type))
  ** ((( &( "qx" ) )) # Ptr |-> (qx))
  ** ((( &( "qy" ) )) # Ptr |-> (qy))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "nout" ) )) # Int |-> (nout))
  ** (intArray.seg a 1 (n + 1) periods)
  ** (intArray.full out nout answers)
  ** (intArray.undef_seg out nout q)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (TreeStaleAt cells ((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr)) 1 1 ((@Zlength Int) (periods)) (Znth i xs (0 : Int))) ” &&
  “ (PeriodsOK ((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr))) ” &&
  “ ((Znth i xs (0 : Int)) <= ((@Zlength Int) (periods))) ” &&
  “ (((@Zlength Int) (periods)) = ((@Zlength Int) (((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr))))) ” &&
  “ (NodeFits 1 1 ((@Zlength Int) (periods))) ”
) ∨
(
forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) ,
forall (PreH1 : (nout <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (q <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (nout >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : ((Znth i kinds (0 : Int)) = 67)) (PreH10 : (i < q)) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= q)) (PreH14 : (q <= 100000)) (PreH15 : (((@Zlength Int) (periods)) = n)) (PreH16 : (((@Zlength Int) (kinds)) = q)) (PreH17 : (((@Zlength Int) (xs)) = q)) (PreH18 : (((@Zlength Int) (ys)) = q)) (PreH19 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH20 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH21 : (PeriodsOK periods)) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH23 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH24 : ((0 : Int) <= i)) (PreH25 : (i <= q)) (PreH26 : ((0 : Int) <= nout)) (PreH27 : (nout <= i)) (PreH28 : (nout = (AskCount (queries) (i)))) (PreH29 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH30 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH31 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH32 : (((@Zlength Int) (arr)) = n)) (PreH33 : (PeriodsOK arr)) (PreH34 : (((@Zlength Int) (answers)) = nout)) (PreH35 : (CellsShaped cells)) (PreH36 : (TreeOK cells arr 1 1 n)) (PreH37 : (QueryStepsOK queries states i)) (PreH38 : (AnswersOK queries states answers i)) ,
  (intArray.full qx q xs)
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) ((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr)))
  ** (intArray.full qy q ys)
  ** (charArray.full type q kinds)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "type" ) )) # Ptr |-> (type))
  ** ((( &( "qx" ) )) # Ptr |-> (qx))
  ** ((( &( "qy" ) )) # Ptr |-> (qy))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "nout" ) )) # Int |-> (nout))
  ** (intArray.seg a 1 (n + 1) periods)
  ** (intArray.full out nout answers)
  ** (intArray.undef_seg out nout q)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (NodeFits 1 1 n) ” &&
  “ (n = ((@Zlength Int) (((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr))))) ” &&
  “ (PeriodsOK ((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr))) ” &&
  “ (TreeStaleAt cells ((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr)) 1 1 n (Znth i xs (0 : Int))) ”
)

noncomputable def solver_partial_solve_wit_10_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) ,
forall (PreH1 : (nout <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (q <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (nout >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : ((Znth i kinds (0 : Int)) = 67)) (PreH10 : (i < q)) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= q)) (PreH14 : (q <= 100000)) (PreH15 : (((@Zlength Int) (periods)) = n)) (PreH16 : (((@Zlength Int) (kinds)) = q)) (PreH17 : (((@Zlength Int) (xs)) = q)) (PreH18 : (((@Zlength Int) (ys)) = q)) (PreH19 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH20 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH21 : (PeriodsOK periods)) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH23 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH24 : ((0 : Int) <= i)) (PreH25 : (i <= q)) (PreH26 : ((0 : Int) <= nout)) (PreH27 : (nout <= i)) (PreH28 : (nout = (AskCount (queries) (i)))) (PreH29 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH30 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH31 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH32 : (((@Zlength Int) (arr)) = n)) (PreH33 : (PeriodsOK arr)) (PreH34 : (((@Zlength Int) (answers)) = nout)) (PreH35 : (CellsShaped cells)) (PreH36 : (TreeOK cells arr 1 1 n)) (PreH37 : (QueryStepsOK queries states i)) (PreH38 : (AnswersOK queries states answers i)) ,
  (intArray.full qx q xs)
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) ((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr)))
  ** (intArray.full qy q ys)
  ** (charArray.full type q kinds)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "type" ) )) # Ptr |-> (type))
  ** ((( &( "qx" ) )) # Ptr |-> (qx))
  ** ((( &( "qy" ) )) # Ptr |-> (qy))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "nout" ) )) # Int |-> (nout))
  ** (intArray.seg a 1 (n + 1) periods)
  ** (intArray.full out nout answers)
  ** (intArray.undef_seg out nout q)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (NodeFits 1 1 n) ”

noncomputable def solver_partial_solve_wit_10_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) ,
forall (PreH1 : (nout <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (q <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (nout >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : ((Znth i kinds (0 : Int)) = 67)) (PreH10 : (i < q)) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= q)) (PreH14 : (q <= 100000)) (PreH15 : (((@Zlength Int) (periods)) = n)) (PreH16 : (((@Zlength Int) (kinds)) = q)) (PreH17 : (((@Zlength Int) (xs)) = q)) (PreH18 : (((@Zlength Int) (ys)) = q)) (PreH19 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH20 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH21 : (PeriodsOK periods)) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH23 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH24 : ((0 : Int) <= i)) (PreH25 : (i <= q)) (PreH26 : ((0 : Int) <= nout)) (PreH27 : (nout <= i)) (PreH28 : (nout = (AskCount (queries) (i)))) (PreH29 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH30 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH31 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH32 : (((@Zlength Int) (arr)) = n)) (PreH33 : (PeriodsOK arr)) (PreH34 : (((@Zlength Int) (answers)) = nout)) (PreH35 : (CellsShaped cells)) (PreH36 : (TreeOK cells arr 1 1 n)) (PreH37 : (QueryStepsOK queries states i)) (PreH38 : (AnswersOK queries states answers i)) ,
  (intArray.full qx q xs)
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) ((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr)))
  ** (intArray.full qy q ys)
  ** (charArray.full type q kinds)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "type" ) )) # Ptr |-> (type))
  ** ((( &( "qx" ) )) # Ptr |-> (qx))
  ** ((( &( "qy" ) )) # Ptr |-> (qy))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "nout" ) )) # Int |-> (nout))
  ** (intArray.seg a 1 (n + 1) periods)
  ** (intArray.full out nout answers)
  ** (intArray.undef_seg out nout q)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (n = ((@Zlength Int) (((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr))))) ”

noncomputable def solver_partial_solve_wit_10_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) ,
forall (PreH1 : (nout <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (q <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (nout >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : ((Znth i kinds (0 : Int)) = 67)) (PreH10 : (i < q)) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= q)) (PreH14 : (q <= 100000)) (PreH15 : (((@Zlength Int) (periods)) = n)) (PreH16 : (((@Zlength Int) (kinds)) = q)) (PreH17 : (((@Zlength Int) (xs)) = q)) (PreH18 : (((@Zlength Int) (ys)) = q)) (PreH19 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH20 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH21 : (PeriodsOK periods)) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH23 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH24 : ((0 : Int) <= i)) (PreH25 : (i <= q)) (PreH26 : ((0 : Int) <= nout)) (PreH27 : (nout <= i)) (PreH28 : (nout = (AskCount (queries) (i)))) (PreH29 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH30 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH31 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH32 : (((@Zlength Int) (arr)) = n)) (PreH33 : (PeriodsOK arr)) (PreH34 : (((@Zlength Int) (answers)) = nout)) (PreH35 : (CellsShaped cells)) (PreH36 : (TreeOK cells arr 1 1 n)) (PreH37 : (QueryStepsOK queries states i)) (PreH38 : (AnswersOK queries states answers i)) ,
  (intArray.full qx q xs)
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) ((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr)))
  ** (intArray.full qy q ys)
  ** (charArray.full type q kinds)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "type" ) )) # Ptr |-> (type))
  ** ((( &( "qx" ) )) # Ptr |-> (qx))
  ** ((( &( "qy" ) )) # Ptr |-> (qy))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "nout" ) )) # Int |-> (nout))
  ** (intArray.seg a 1 (n + 1) periods)
  ** (intArray.full out nout answers)
  ** (intArray.undef_seg out nout q)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (PeriodsOK ((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr))) ”

noncomputable def solver_partial_solve_wit_10_pure_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) ,
forall (PreH1 : (nout <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (q <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (nout >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : ((Znth i kinds (0 : Int)) = 67)) (PreH10 : (i < q)) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= q)) (PreH14 : (q <= 100000)) (PreH15 : (((@Zlength Int) (periods)) = n)) (PreH16 : (((@Zlength Int) (kinds)) = q)) (PreH17 : (((@Zlength Int) (xs)) = q)) (PreH18 : (((@Zlength Int) (ys)) = q)) (PreH19 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH20 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH21 : (PeriodsOK periods)) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH23 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH24 : ((0 : Int) <= i)) (PreH25 : (i <= q)) (PreH26 : ((0 : Int) <= nout)) (PreH27 : (nout <= i)) (PreH28 : (nout = (AskCount (queries) (i)))) (PreH29 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH30 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH31 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH32 : (((@Zlength Int) (arr)) = n)) (PreH33 : (PeriodsOK arr)) (PreH34 : (((@Zlength Int) (answers)) = nout)) (PreH35 : (CellsShaped cells)) (PreH36 : (TreeOK cells arr 1 1 n)) (PreH37 : (QueryStepsOK queries states i)) (PreH38 : (AnswersOK queries states answers i)) ,
  (intArray.full qx q xs)
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) ((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr)))
  ** (intArray.full qy q ys)
  ** (charArray.full type q kinds)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "type" ) )) # Ptr |-> (type))
  ** ((( &( "qx" ) )) # Ptr |-> (qx))
  ** ((( &( "qy" ) )) # Ptr |-> (qy))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "nout" ) )) # Int |-> (nout))
  ** (intArray.seg a 1 (n + 1) periods)
  ** (intArray.full out nout answers)
  ** (intArray.undef_seg out nout q)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (TreeStaleAt cells ((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr)) 1 1 n (Znth i xs (0 : Int))) ”

noncomputable def solver_partial_solve_wit_10_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) ,
forall (PreH1 : ((Znth i kinds (0 : Int)) = 67)) (PreH2 : (i < q)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= q)) (PreH6 : (q <= 100000)) (PreH7 : (((@Zlength Int) (periods)) = n)) (PreH8 : (((@Zlength Int) (kinds)) = q)) (PreH9 : (((@Zlength Int) (xs)) = q)) (PreH10 : (((@Zlength Int) (ys)) = q)) (PreH11 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH13 : (PeriodsOK periods)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= q)) (PreH18 : ((0 : Int) <= nout)) (PreH19 : (nout <= i)) (PreH20 : (nout = (AskCount (queries) (i)))) (PreH21 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH22 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH23 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH24 : (((@Zlength Int) (arr)) = n)) (PreH25 : (PeriodsOK arr)) (PreH26 : (((@Zlength Int) (answers)) = nout)) (PreH27 : (CellsShaped cells)) (PreH28 : (TreeOK cells arr 1 1 n)) (PreH29 : (QueryStepsOK queries states i)) (PreH30 : (AnswersOK queries states answers i)) ,
  (intArray.full qx q xs)
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) ((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr)))
  ** (intArray.full qy q ys)
  ** (charArray.full type q kinds)
  ** (intArray.seg a 1 (n + 1) periods)
  ** (intArray.full out nout answers)
  ** (intArray.undef_seg out nout q)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (NodeFits 1 1 n) ” &&
  “ (n <= n) ” &&
  “ (n = ((@Zlength Int) (((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr))))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= (Znth i xs (0 : Int))) ” &&
  “ ((Znth i xs (0 : Int)) <= n) ” &&
  “ (PeriodsOK ((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr))) ” &&
  “ (CellsShaped cells) ” &&
  “ (TreeStaleAt cells ((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr)) 1 1 n (Znth i xs (0 : Int))) ” &&
  “ ((Znth i kinds (0 : Int)) = 67) ” &&
  “ (i < q) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 100000) ” &&
  “ (((@Zlength Int) (periods)) = n) ” &&
  “ (((@Zlength Int) (kinds)) = q) ” &&
  “ (((@Zlength Int) (xs)) = q) ” &&
  “ (((@Zlength Int) (ys)) = q) ” &&
  “ (((@Zlength ((Int × Int) × Int)) (queries)) = q) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6))) ” &&
  “ (PeriodsOK periods) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int)))))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6)))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= q) ” &&
  “ ((0 : Int) <= nout) ” &&
  “ (nout <= i) ” &&
  “ (nout = (AskCount (queries) (i))) ” &&
  “ (((@Zlength (List Int)) (states)) = (i + 1)) ” &&
  “ (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods) ” &&
  “ (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int)))) ” &&
  “ (((@Zlength Int) (arr)) = n) ” &&
  “ (PeriodsOK arr) ” &&
  “ (((@Zlength Int) (answers)) = nout) ” &&
  “ (CellsShaped cells) ” &&
  “ (TreeOK cells arr 1 1 n) ” &&
  “ (QueryStepsOK queries states i) ” &&
  “ (AnswersOK queries states answers i) ”
  &&  (intArray.seg ( &( "a_" ) ) 1 (n + 1) ((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr)))
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
  ** (intArray.full qx q xs)
  ** (intArray.full qy q ys)
  ** (charArray.full type q kinds)
  ** (intArray.seg a 1 (n + 1) periods)
  ** (intArray.full out nout answers)
  ** (intArray.undef_seg out nout q)

noncomputable def solver_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  solver_partial_solve_wit_10_pure (programVariables := programVariables) -> solver_partial_solve_wit_10_aux (programVariables := programVariables)

noncomputable def solver_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) ,
forall (PreH1 : ((Znth i kinds (0 : Int)) ≠ 67)) (PreH2 : (i < q)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= q)) (PreH6 : (q <= 100000)) (PreH7 : (((@Zlength Int) (periods)) = n)) (PreH8 : (((@Zlength Int) (kinds)) = q)) (PreH9 : (((@Zlength Int) (xs)) = q)) (PreH10 : (((@Zlength Int) (ys)) = q)) (PreH11 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH13 : (PeriodsOK periods)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= q)) (PreH18 : ((0 : Int) <= nout)) (PreH19 : (nout <= i)) (PreH20 : (nout = (AskCount (queries) (i)))) (PreH21 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH22 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH23 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH24 : (((@Zlength Int) (arr)) = n)) (PreH25 : (PeriodsOK arr)) (PreH26 : (((@Zlength Int) (answers)) = nout)) (PreH27 : (CellsShaped cells)) (PreH28 : (TreeOK cells arr 1 1 n)) (PreH29 : (QueryStepsOK queries states i)) (PreH30 : (AnswersOK queries states answers i)) ,
  (charArray.full type q kinds)
  ** (intArray.seg a 1 (n + 1) periods)
  ** (intArray.full qx q xs)
  ** (intArray.full qy q ys)
  ** (intArray.full out nout answers)
  ** (intArray.undef_seg out nout q)
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((Znth i kinds (0 : Int)) ≠ 67) ” &&
  “ (i < q) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 100000) ” &&
  “ (((@Zlength Int) (periods)) = n) ” &&
  “ (((@Zlength Int) (kinds)) = q) ” &&
  “ (((@Zlength Int) (xs)) = q) ” &&
  “ (((@Zlength Int) (ys)) = q) ” &&
  “ (((@Zlength ((Int × Int) × Int)) (queries)) = q) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6))) ” &&
  “ (PeriodsOK periods) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int)))))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6)))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= q) ” &&
  “ ((0 : Int) <= nout) ” &&
  “ (nout <= i) ” &&
  “ (nout = (AskCount (queries) (i))) ” &&
  “ (((@Zlength (List Int)) (states)) = (i + 1)) ” &&
  “ (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods) ” &&
  “ (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int)))) ” &&
  “ (((@Zlength Int) (arr)) = n) ” &&
  “ (PeriodsOK arr) ” &&
  “ (((@Zlength Int) (answers)) = nout) ” &&
  “ (CellsShaped cells) ” &&
  “ (TreeOK cells arr 1 1 n) ” &&
  “ (QueryStepsOK queries states i) ” &&
  “ (AnswersOK queries states answers i) ”
  &&  (((qx + (i * sizeof(INT)))) # Int |-> ((Znth i xs (0 : Int))))
  ** (intArray.missing_i qx i (0 : Int) q xs)
  ** (charArray.full type q kinds)
  ** (intArray.seg a 1 (n + 1) periods)
  ** (intArray.full qy q ys)
  ** (intArray.full out nout answers)
  ** (intArray.undef_seg out nout q)
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)

noncomputable def solver_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) ,
forall (PreH1 : ((Znth i kinds (0 : Int)) ≠ 67)) (PreH2 : (i < q)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= q)) (PreH6 : (q <= 100000)) (PreH7 : (((@Zlength Int) (periods)) = n)) (PreH8 : (((@Zlength Int) (kinds)) = q)) (PreH9 : (((@Zlength Int) (xs)) = q)) (PreH10 : (((@Zlength Int) (ys)) = q)) (PreH11 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH13 : (PeriodsOK periods)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= q)) (PreH18 : ((0 : Int) <= nout)) (PreH19 : (nout <= i)) (PreH20 : (nout = (AskCount (queries) (i)))) (PreH21 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH22 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH23 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH24 : (((@Zlength Int) (arr)) = n)) (PreH25 : (PeriodsOK arr)) (PreH26 : (((@Zlength Int) (answers)) = nout)) (PreH27 : (CellsShaped cells)) (PreH28 : (TreeOK cells arr 1 1 n)) (PreH29 : (QueryStepsOK queries states i)) (PreH30 : (AnswersOK queries states answers i)) ,
  (intArray.full qx q xs)
  ** (charArray.full type q kinds)
  ** (intArray.seg a 1 (n + 1) periods)
  ** (intArray.full qy q ys)
  ** (intArray.full out nout answers)
  ** (intArray.undef_seg out nout q)
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((Znth i kinds (0 : Int)) ≠ 67) ” &&
  “ (i < q) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 100000) ” &&
  “ (((@Zlength Int) (periods)) = n) ” &&
  “ (((@Zlength Int) (kinds)) = q) ” &&
  “ (((@Zlength Int) (xs)) = q) ” &&
  “ (((@Zlength Int) (ys)) = q) ” &&
  “ (((@Zlength ((Int × Int) × Int)) (queries)) = q) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6))) ” &&
  “ (PeriodsOK periods) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int)))))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6)))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= q) ” &&
  “ ((0 : Int) <= nout) ” &&
  “ (nout <= i) ” &&
  “ (nout = (AskCount (queries) (i))) ” &&
  “ (((@Zlength (List Int)) (states)) = (i + 1)) ” &&
  “ (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods) ” &&
  “ (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int)))) ” &&
  “ (((@Zlength Int) (arr)) = n) ” &&
  “ (PeriodsOK arr) ” &&
  “ (((@Zlength Int) (answers)) = nout) ” &&
  “ (CellsShaped cells) ” &&
  “ (TreeOK cells arr 1 1 n) ” &&
  “ (QueryStepsOK queries states i) ” &&
  “ (AnswersOK queries states answers i) ”
  &&  (((qy + (i * sizeof(INT)))) # Int |-> ((Znth i ys (0 : Int))))
  ** (intArray.missing_i qy i (0 : Int) q ys)
  ** (intArray.full qx q xs)
  ** (charArray.full type q kinds)
  ** (intArray.seg a 1 (n + 1) periods)
  ** (intArray.full out nout answers)
  ** (intArray.undef_seg out nout q)
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)

noncomputable def solver_partial_solve_wit_13_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) ,
forall (PreH1 : ((Znth i kinds (0 : Int)) ≠ 67)) (PreH2 : (i < q)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= q)) (PreH6 : (q <= 100000)) (PreH7 : (((@Zlength Int) (periods)) = n)) (PreH8 : (((@Zlength Int) (kinds)) = q)) (PreH9 : (((@Zlength Int) (xs)) = q)) (PreH10 : (((@Zlength Int) (ys)) = q)) (PreH11 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH13 : (PeriodsOK periods)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= q)) (PreH18 : ((0 : Int) <= nout)) (PreH19 : (nout <= i)) (PreH20 : (nout = (AskCount (queries) (i)))) (PreH21 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH22 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH23 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH24 : (((@Zlength Int) (arr)) = n)) (PreH25 : (PeriodsOK arr)) (PreH26 : (((@Zlength Int) (answers)) = nout)) (PreH27 : (CellsShaped cells)) (PreH28 : (TreeOK cells arr 1 1 n)) (PreH29 : (QueryStepsOK queries states i)) (PreH30 : (AnswersOK queries states answers i)) ,
  (intArray.full qy q ys)
  ** (intArray.full qx q xs)
  ** (charArray.full type q kinds)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "type" ) )) # Ptr |-> (type))
  ** ((( &( "qx" ) )) # Ptr |-> (qx))
  ** ((( &( "qy" ) )) # Ptr |-> (qy))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "nout" ) )) # Int |-> (nout))
  ** (intArray.seg a 1 (n + 1) periods)
  ** (intArray.full out nout answers)
  ** (intArray.undef_seg out nout q)
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (((0 : Int) + (2 * ((((@Zlength Int) (periods)) - 1) + 1))) <= 400000) ” &&
  “ ((Znth i xs (0 : Int)) <= ((@Zlength Int) (periods))) ” &&
  “ (((Znth i ys (0 : Int)) - 1) <= ((@Zlength Int) (periods))) ” &&
  “ (((@Zlength Int) (periods)) = n) ” &&
  “ (NodeFits 1 1 ((@Zlength Int) (periods))) ”
) ∨
(
forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) ,
forall (PreH1 : (nout <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (q <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (nout >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : ((Znth i kinds (0 : Int)) ≠ 67)) (PreH10 : (i < q)) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= q)) (PreH14 : (q <= 100000)) (PreH15 : (((@Zlength Int) (periods)) = n)) (PreH16 : (((@Zlength Int) (kinds)) = q)) (PreH17 : (((@Zlength Int) (xs)) = q)) (PreH18 : (((@Zlength Int) (ys)) = q)) (PreH19 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH20 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH21 : (PeriodsOK periods)) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH23 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH24 : ((0 : Int) <= i)) (PreH25 : (i <= q)) (PreH26 : ((0 : Int) <= nout)) (PreH27 : (nout <= i)) (PreH28 : (nout = (AskCount (queries) (i)))) (PreH29 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH30 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH31 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH32 : (((@Zlength Int) (arr)) = n)) (PreH33 : (PeriodsOK arr)) (PreH34 : (((@Zlength Int) (answers)) = nout)) (PreH35 : (CellsShaped cells)) (PreH36 : (TreeOK cells arr 1 1 n)) (PreH37 : (QueryStepsOK queries states i)) (PreH38 : (AnswersOK queries states answers i)) ,
  (intArray.full qy q ys)
  ** (intArray.full qx q xs)
  ** (charArray.full type q kinds)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "type" ) )) # Ptr |-> (type))
  ** ((( &( "qx" ) )) # Ptr |-> (qx))
  ** ((( &( "qy" ) )) # Ptr |-> (qy))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "nout" ) )) # Int |-> (nout))
  ** (intArray.seg a 1 (n + 1) periods)
  ** (intArray.full out nout answers)
  ** (intArray.undef_seg out nout q)
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (NodeFits 1 1 n) ”
)

noncomputable def solver_partial_solve_wit_13_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) ,
forall (PreH1 : (nout <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (q <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (nout >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : ((Znth i kinds (0 : Int)) ≠ 67)) (PreH10 : (i < q)) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= q)) (PreH14 : (q <= 100000)) (PreH15 : (((@Zlength Int) (periods)) = n)) (PreH16 : (((@Zlength Int) (kinds)) = q)) (PreH17 : (((@Zlength Int) (xs)) = q)) (PreH18 : (((@Zlength Int) (ys)) = q)) (PreH19 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH20 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH21 : (PeriodsOK periods)) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH23 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH24 : ((0 : Int) <= i)) (PreH25 : (i <= q)) (PreH26 : ((0 : Int) <= nout)) (PreH27 : (nout <= i)) (PreH28 : (nout = (AskCount (queries) (i)))) (PreH29 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH30 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH31 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH32 : (((@Zlength Int) (arr)) = n)) (PreH33 : (PeriodsOK arr)) (PreH34 : (((@Zlength Int) (answers)) = nout)) (PreH35 : (CellsShaped cells)) (PreH36 : (TreeOK cells arr 1 1 n)) (PreH37 : (QueryStepsOK queries states i)) (PreH38 : (AnswersOK queries states answers i)) ,
  (intArray.full qy q ys)
  ** (intArray.full qx q xs)
  ** (charArray.full type q kinds)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "type" ) )) # Ptr |-> (type))
  ** ((( &( "qx" ) )) # Ptr |-> (qx))
  ** ((( &( "qy" ) )) # Ptr |-> (qy))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "nout" ) )) # Int |-> (nout))
  ** (intArray.seg a 1 (n + 1) periods)
  ** (intArray.full out nout answers)
  ** (intArray.undef_seg out nout q)
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (NodeFits 1 1 n) ”

noncomputable def solver_partial_solve_wit_13_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) ,
forall (PreH1 : ((Znth i kinds (0 : Int)) ≠ 67)) (PreH2 : (i < q)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= q)) (PreH6 : (q <= 100000)) (PreH7 : (((@Zlength Int) (periods)) = n)) (PreH8 : (((@Zlength Int) (kinds)) = q)) (PreH9 : (((@Zlength Int) (xs)) = q)) (PreH10 : (((@Zlength Int) (ys)) = q)) (PreH11 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH13 : (PeriodsOK periods)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= q)) (PreH18 : ((0 : Int) <= nout)) (PreH19 : (nout <= i)) (PreH20 : (nout = (AskCount (queries) (i)))) (PreH21 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH22 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH23 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH24 : (((@Zlength Int) (arr)) = n)) (PreH25 : (PeriodsOK arr)) (PreH26 : (((@Zlength Int) (answers)) = nout)) (PreH27 : (CellsShaped cells)) (PreH28 : (TreeOK cells arr 1 1 n)) (PreH29 : (QueryStepsOK queries states i)) (PreH30 : (AnswersOK queries states answers i)) ,
  (intArray.full qy q ys)
  ** (intArray.full qx q xs)
  ** (charArray.full type q kinds)
  ** (intArray.seg a 1 (n + 1) periods)
  ** (intArray.full out nout answers)
  ** (intArray.undef_seg out nout q)
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (NodeFits 1 1 n) ” &&
  “ (n <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= (Znth i xs (0 : Int))) ” &&
  “ ((Znth i xs (0 : Int)) <= ((Znth i ys (0 : Int)) - 1)) ” &&
  “ (((Znth i ys (0 : Int)) - 1) <= n) ” &&
  “ (1 <= ((Znth i ys (0 : Int)) - 1)) ” &&
  “ ((Znth i xs (0 : Int)) <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ (((0 : Int) + (2 * ((n - 1) + 1))) <= 400000) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cells) ” &&
  “ (TreeOK cells arr 1 1 n) ” &&
  “ ((Znth i kinds (0 : Int)) ≠ 67) ” &&
  “ (i < q) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 100000) ” &&
  “ (((@Zlength Int) (periods)) = n) ” &&
  “ (((@Zlength Int) (kinds)) = q) ” &&
  “ (((@Zlength Int) (xs)) = q) ” &&
  “ (((@Zlength Int) (ys)) = q) ” &&
  “ (((@Zlength ((Int × Int) × Int)) (queries)) = q) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6))) ” &&
  “ (PeriodsOK periods) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int)))))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6)))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= q) ” &&
  “ ((0 : Int) <= nout) ” &&
  “ (nout <= i) ” &&
  “ (nout = (AskCount (queries) (i))) ” &&
  “ (((@Zlength (List Int)) (states)) = (i + 1)) ” &&
  “ (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods) ” &&
  “ (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int)))) ” &&
  “ (((@Zlength Int) (arr)) = n) ” &&
  “ (PeriodsOK arr) ” &&
  “ (((@Zlength Int) (answers)) = nout) ” &&
  “ (CellsShaped cells) ” &&
  “ (TreeOK cells arr 1 1 n) ” &&
  “ (QueryStepsOK queries states i) ” &&
  “ (AnswersOK queries states answers i) ”
  &&  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
  ** (intArray.full qy q ys)
  ** (intArray.full qx q xs)
  ** (charArray.full type q kinds)
  ** (intArray.seg a 1 (n + 1) periods)
  ** (intArray.full out nout answers)
  ** (intArray.undef_seg out nout q)

noncomputable def solver_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  solver_partial_solve_wit_13_pure (programVariables := programVariables) -> solver_partial_solve_wit_13_aux (programVariables := programVariables)

noncomputable def solver_partial_solve_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (1) (n) ((Znth i xs (0 : Int))) (((Znth i ys (0 : Int)) - 1)))) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= ((0 : Int) + (2 * ((n - 1) + 1))))) (PreH4 : ((Znth i kinds (0 : Int)) ≠ 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Int) (periods)) = n)) (PreH11 : (((@Zlength Int) (kinds)) = q)) (PreH12 : (((@Zlength Int) (xs)) = q)) (PreH13 : (((@Zlength Int) (ys)) = q)) (PreH14 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH16 : (PeriodsOK periods)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= q)) (PreH21 : ((0 : Int) <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH25 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH26 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH27 : (((@Zlength Int) (arr)) = n)) (PreH28 : (PeriodsOK arr)) (PreH29 : (((@Zlength Int) (answers)) = nout)) (PreH30 : (CellsShaped cells)) (PreH31 : (TreeOK cells arr 1 1 n)) (PreH32 : (QueryStepsOK queries states i)) (PreH33 : (AnswersOK queries states answers i)) ,
  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
  ** (intArray.full qy q ys)
  ** (intArray.full qx q xs)
  ** (charArray.full type q kinds)
  ** (intArray.seg a 1 (n + 1) periods)
  ** (intArray.full out nout answers)
  ** (intArray.undef_seg out nout q)
|--
  “ (retval = (cross ((QuerySlice (arr) (1) (n) ((Znth i xs (0 : Int))) (((Znth i ys (0 : Int)) - 1)))) ((0 : Int)))) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval <= ((0 : Int) + (2 * ((n - 1) + 1)))) ” &&
  “ ((Znth i kinds (0 : Int)) ≠ 67) ” &&
  “ (i < q) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 100000) ” &&
  “ (((@Zlength Int) (periods)) = n) ” &&
  “ (((@Zlength Int) (kinds)) = q) ” &&
  “ (((@Zlength Int) (xs)) = q) ” &&
  “ (((@Zlength Int) (ys)) = q) ” &&
  “ (((@Zlength ((Int × Int) × Int)) (queries)) = q) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6))) ” &&
  “ (PeriodsOK periods) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int)))))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6)))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= q) ” &&
  “ ((0 : Int) <= nout) ” &&
  “ (nout <= i) ” &&
  “ (nout = (AskCount (queries) (i))) ” &&
  “ (((@Zlength (List Int)) (states)) = (i + 1)) ” &&
  “ (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods) ” &&
  “ (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int)))) ” &&
  “ (((@Zlength Int) (arr)) = n) ” &&
  “ (PeriodsOK arr) ” &&
  “ (((@Zlength Int) (answers)) = nout) ” &&
  “ (CellsShaped cells) ” &&
  “ (TreeOK cells arr 1 1 n) ” &&
  “ (QueryStepsOK queries states i) ” &&
  “ (AnswersOK queries states answers i) ”
  &&  (((out + (nout * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg out (nout + 1) q)
  ** (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
  ** (intArray.full qy q ys)
  ** (intArray.full qx q xs)
  ** (charArray.full type q kinds)
  ** (intArray.seg a 1 (n + 1) periods)
  ** (intArray.full out nout answers)

noncomputable def solver_which_implies_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
  (intArray2.undef_full ( &( "seg" ) ) 400020 60)
|--
  EX cells0 : (List (List (Option Int))),
  “ (CellsShaped cells0) ”
  &&  (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0)
) ∨
(
  (intArray2.undef_full ( &( "seg" ) ) 400020 60)
|--
  EX cells0 : (List (List (Option Int))),
  “ (CellsShaped cells0) ”
  &&  (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0)
)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_pull_safety_wit_1 : pull_safety_wit_1 (programVariables := programVariables)
  proof_of_pull_safety_wit_2 : pull_safety_wit_2 (programVariables := programVariables)
  proof_of_pull_safety_wit_3 : pull_safety_wit_3 (programVariables := programVariables)
  proof_of_pull_safety_wit_4 : pull_safety_wit_4 (programVariables := programVariables)
  proof_of_pull_safety_wit_6 : pull_safety_wit_6 (programVariables := programVariables)
  proof_of_pull_safety_wit_7 : pull_safety_wit_7 (programVariables := programVariables)
  proof_of_pull_safety_wit_8 : pull_safety_wit_8 (programVariables := programVariables)
  proof_of_pull_safety_wit_9 : pull_safety_wit_9 (programVariables := programVariables)
  proof_of_pull_safety_wit_10 : pull_safety_wit_10 (programVariables := programVariables)
  proof_of_pull_safety_wit_11 : pull_safety_wit_11 (programVariables := programVariables)
  proof_of_pull_safety_wit_12 : pull_safety_wit_12 (programVariables := programVariables)
  proof_of_pull_safety_wit_13 : pull_safety_wit_13 (programVariables := programVariables)
  proof_of_pull_safety_wit_14 : pull_safety_wit_14 (programVariables := programVariables)
  proof_of_pull_partial_solve_wit_1 : pull_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_pull_partial_solve_wit_2 : pull_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_pull_partial_solve_wit_3 : pull_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_build_safety_wit_1 : build_safety_wit_1 (programVariables := programVariables)
  proof_of_build_safety_wit_2 : build_safety_wit_2 (programVariables := programVariables)
  proof_of_build_safety_wit_3 : build_safety_wit_3 (programVariables := programVariables)
  proof_of_build_safety_wit_4 : build_safety_wit_4 (programVariables := programVariables)
  proof_of_build_safety_wit_5 : build_safety_wit_5 (programVariables := programVariables)
  proof_of_build_safety_wit_6 : build_safety_wit_6 (programVariables := programVariables)
  proof_of_build_safety_wit_7 : build_safety_wit_7 (programVariables := programVariables)
  proof_of_build_safety_wit_8 : build_safety_wit_8 (programVariables := programVariables)
  proof_of_build_safety_wit_9 : build_safety_wit_9 (programVariables := programVariables)
  proof_of_build_safety_wit_10 : build_safety_wit_10 (programVariables := programVariables)
  proof_of_build_safety_wit_11 : build_safety_wit_11 (programVariables := programVariables)
  proof_of_build_safety_wit_13 : build_safety_wit_13 (programVariables := programVariables)
  proof_of_build_safety_wit_15 : build_safety_wit_15 (programVariables := programVariables)
  proof_of_build_safety_wit_19 : build_safety_wit_19 (programVariables := programVariables)
  proof_of_build_safety_wit_20 : build_safety_wit_20 (programVariables := programVariables)
  proof_of_build_safety_wit_21 : build_safety_wit_21 (programVariables := programVariables)
  proof_of_build_partial_solve_wit_1 : build_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_build_partial_solve_wit_2 : build_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_build_partial_solve_wit_3 : build_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_build_partial_solve_wit_4 : build_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_build_partial_solve_wit_5 : build_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_build_partial_solve_wit_6 : build_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_update_safety_wit_1 : update_safety_wit_1 (programVariables := programVariables)
  proof_of_update_safety_wit_2 : update_safety_wit_2 (programVariables := programVariables)
  proof_of_update_safety_wit_3 : update_safety_wit_3 (programVariables := programVariables)
  proof_of_update_safety_wit_4 : update_safety_wit_4 (programVariables := programVariables)
  proof_of_update_safety_wit_5 : update_safety_wit_5 (programVariables := programVariables)
  proof_of_update_safety_wit_6 : update_safety_wit_6 (programVariables := programVariables)
  proof_of_update_safety_wit_7 : update_safety_wit_7 (programVariables := programVariables)
  proof_of_update_safety_wit_8 : update_safety_wit_8 (programVariables := programVariables)
  proof_of_update_safety_wit_9 : update_safety_wit_9 (programVariables := programVariables)
  proof_of_update_safety_wit_10 : update_safety_wit_10 (programVariables := programVariables)
  proof_of_update_safety_wit_11 : update_safety_wit_11 (programVariables := programVariables)
  proof_of_update_safety_wit_13 : update_safety_wit_13 (programVariables := programVariables)
  proof_of_update_safety_wit_15 : update_safety_wit_15 (programVariables := programVariables)
  proof_of_update_safety_wit_16 : update_safety_wit_16 (programVariables := programVariables)
  proof_of_update_safety_wit_19 : update_safety_wit_19 (programVariables := programVariables)
  proof_of_update_safety_wit_20 : update_safety_wit_20 (programVariables := programVariables)
  proof_of_update_safety_wit_21 : update_safety_wit_21 (programVariables := programVariables)
  proof_of_update_partial_solve_wit_1 : update_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_update_partial_solve_wit_2 : update_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_update_partial_solve_wit_3 : update_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_update_partial_solve_wit_4 : update_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_update_partial_solve_wit_5 : update_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_update_partial_solve_wit_6 : update_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_query_safety_wit_2 : query_safety_wit_2 (programVariables := programVariables)
  proof_of_query_safety_wit_3 : query_safety_wit_3 (programVariables := programVariables)
  proof_of_query_safety_wit_4 : query_safety_wit_4 (programVariables := programVariables)
  proof_of_query_safety_wit_5 : query_safety_wit_5 (programVariables := programVariables)
  proof_of_query_safety_wit_6 : query_safety_wit_6 (programVariables := programVariables)
  proof_of_query_safety_wit_7 : query_safety_wit_7 (programVariables := programVariables)
  proof_of_query_safety_wit_8 : query_safety_wit_8 (programVariables := programVariables)
  proof_of_query_safety_wit_9 : query_safety_wit_9 (programVariables := programVariables)
  proof_of_query_safety_wit_10 : query_safety_wit_10 (programVariables := programVariables)
  proof_of_query_safety_wit_11 : query_safety_wit_11 (programVariables := programVariables)
  proof_of_query_safety_wit_12 : query_safety_wit_12 (programVariables := programVariables)
  proof_of_query_safety_wit_13 : query_safety_wit_13 (programVariables := programVariables)
  proof_of_query_safety_wit_14 : query_safety_wit_14 (programVariables := programVariables)
  proof_of_query_safety_wit_15 : query_safety_wit_15 (programVariables := programVariables)
  proof_of_query_safety_wit_16 : query_safety_wit_16 (programVariables := programVariables)
  proof_of_query_safety_wit_17 : query_safety_wit_17 (programVariables := programVariables)
  proof_of_query_safety_wit_18 : query_safety_wit_18 (programVariables := programVariables)
  proof_of_query_safety_wit_19 : query_safety_wit_19 (programVariables := programVariables)
  proof_of_query_safety_wit_20 : query_safety_wit_20 (programVariables := programVariables)
  proof_of_query_safety_wit_21 : query_safety_wit_21 (programVariables := programVariables)
  proof_of_query_safety_wit_22 : query_safety_wit_22 (programVariables := programVariables)
  proof_of_query_safety_wit_23 : query_safety_wit_23 (programVariables := programVariables)
  proof_of_query_safety_wit_24 : query_safety_wit_24 (programVariables := programVariables)
  proof_of_query_safety_wit_25 : query_safety_wit_25 (programVariables := programVariables)
  proof_of_query_safety_wit_26 : query_safety_wit_26 (programVariables := programVariables)
  proof_of_query_safety_wit_27 : query_safety_wit_27 (programVariables := programVariables)
  proof_of_query_safety_wit_28 : query_safety_wit_28 (programVariables := programVariables)
  proof_of_query_safety_wit_29 : query_safety_wit_29 (programVariables := programVariables)
  proof_of_query_safety_wit_30 : query_safety_wit_30 (programVariables := programVariables)
  proof_of_query_safety_wit_31 : query_safety_wit_31 (programVariables := programVariables)
  proof_of_query_safety_wit_32 : query_safety_wit_32 (programVariables := programVariables)
  proof_of_query_safety_wit_33 : query_safety_wit_33 (programVariables := programVariables)
  proof_of_query_safety_wit_34 : query_safety_wit_34 (programVariables := programVariables)
  proof_of_query_safety_wit_35 : query_safety_wit_35 (programVariables := programVariables)
  proof_of_query_safety_wit_36 : query_safety_wit_36 (programVariables := programVariables)
  proof_of_query_safety_wit_37 : query_safety_wit_37 (programVariables := programVariables)
  proof_of_query_safety_wit_38 : query_safety_wit_38 (programVariables := programVariables)
  proof_of_query_safety_wit_39 : query_safety_wit_39 (programVariables := programVariables)
  proof_of_query_safety_wit_40 : query_safety_wit_40 (programVariables := programVariables)
  proof_of_query_safety_wit_41 : query_safety_wit_41 (programVariables := programVariables)
  proof_of_query_partial_solve_wit_1 : query_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_query_partial_solve_wit_2 : query_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_query_partial_solve_wit_3 : query_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_query_partial_solve_wit_4 : query_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_query_partial_solve_wit_5 : query_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_query_partial_solve_wit_6 : query_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_query_partial_solve_wit_7 : query_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_query_partial_solve_wit_8 : query_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_query_partial_solve_wit_9 : query_partial_solve_wit_9 (programVariables := programVariables)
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
  proof_of_pull_safety_wit_5 : pull_safety_wit_5 (programVariables := programVariables)
  proof_of_pull_entail_wit_1 : pull_entail_wit_1 (programVariables := programVariables)
  proof_of_pull_entail_wit_2 : pull_entail_wit_2 (programVariables := programVariables)
  proof_of_pull_entail_wit_3 : pull_entail_wit_3 (programVariables := programVariables)
  proof_of_pull_return_wit_1 : pull_return_wit_1 (programVariables := programVariables)
  proof_of_pull_partial_solve_wit_1_pure : pull_partial_solve_wit_1_pure (programVariables := programVariables)
  proof_of_pull_partial_solve_wit_2_pure : pull_partial_solve_wit_2_pure (programVariables := programVariables)
  proof_of_build_safety_wit_12 : build_safety_wit_12 (programVariables := programVariables)
  proof_of_build_safety_wit_14 : build_safety_wit_14 (programVariables := programVariables)
  proof_of_build_safety_wit_16 : build_safety_wit_16 (programVariables := programVariables)
  proof_of_build_safety_wit_17 : build_safety_wit_17 (programVariables := programVariables)
  proof_of_build_safety_wit_18 : build_safety_wit_18 (programVariables := programVariables)
  proof_of_build_entail_wit_1 : build_entail_wit_1 (programVariables := programVariables)
  proof_of_build_entail_wit_2_1 : build_entail_wit_2_1 (programVariables := programVariables)
  proof_of_build_entail_wit_2_2 : build_entail_wit_2_2 (programVariables := programVariables)
  proof_of_build_entail_wit_3 : build_entail_wit_3 (programVariables := programVariables)
  proof_of_build_return_wit_1 : build_return_wit_1 (programVariables := programVariables)
  proof_of_build_return_wit_2 : build_return_wit_2 (programVariables := programVariables)
  proof_of_build_partial_solve_wit_4_pure : build_partial_solve_wit_4_pure (programVariables := programVariables)
  proof_of_build_partial_solve_wit_5_pure : build_partial_solve_wit_5_pure (programVariables := programVariables)
  proof_of_build_partial_solve_wit_6_pure : build_partial_solve_wit_6_pure (programVariables := programVariables)
  proof_of_update_safety_wit_12 : update_safety_wit_12 (programVariables := programVariables)
  proof_of_update_safety_wit_14 : update_safety_wit_14 (programVariables := programVariables)
  proof_of_update_safety_wit_17 : update_safety_wit_17 (programVariables := programVariables)
  proof_of_update_safety_wit_18 : update_safety_wit_18 (programVariables := programVariables)
  proof_of_update_entail_wit_1 : update_entail_wit_1 (programVariables := programVariables)
  proof_of_update_entail_wit_2_1 : update_entail_wit_2_1 (programVariables := programVariables)
  proof_of_update_entail_wit_2_2 : update_entail_wit_2_2 (programVariables := programVariables)
  proof_of_update_entail_wit_3_1 : update_entail_wit_3_1 (programVariables := programVariables)
  proof_of_update_entail_wit_3_2 : update_entail_wit_3_2 (programVariables := programVariables)
  proof_of_update_return_wit_1 : update_return_wit_1 (programVariables := programVariables)
  proof_of_update_return_wit_2 : update_return_wit_2 (programVariables := programVariables)
  proof_of_update_partial_solve_wit_4_pure : update_partial_solve_wit_4_pure (programVariables := programVariables)
  proof_of_update_partial_solve_wit_5_pure : update_partial_solve_wit_5_pure (programVariables := programVariables)
  proof_of_update_partial_solve_wit_6_pure : update_partial_solve_wit_6_pure (programVariables := programVariables)
  proof_of_query_safety_wit_1 : query_safety_wit_1 (programVariables := programVariables)
  proof_of_query_entail_wit_1 : query_entail_wit_1 (programVariables := programVariables)
  proof_of_query_return_wit_1 : query_return_wit_1 (programVariables := programVariables)
  proof_of_query_return_wit_2 : query_return_wit_2 (programVariables := programVariables)
  proof_of_query_return_wit_3 : query_return_wit_3 (programVariables := programVariables)
  proof_of_query_return_wit_4 : query_return_wit_4 (programVariables := programVariables)
  proof_of_query_return_wit_5 : query_return_wit_5 (programVariables := programVariables)
  proof_of_query_return_wit_6 : query_return_wit_6 (programVariables := programVariables)
  proof_of_query_return_wit_7 : query_return_wit_7 (programVariables := programVariables)
  proof_of_query_partial_solve_wit_1_pure : query_partial_solve_wit_1_pure (programVariables := programVariables)
  proof_of_query_partial_solve_wit_2_pure : query_partial_solve_wit_2_pure (programVariables := programVariables)
  proof_of_query_partial_solve_wit_3_pure : query_partial_solve_wit_3_pure (programVariables := programVariables)
  proof_of_query_partial_solve_wit_4_pure : query_partial_solve_wit_4_pure (programVariables := programVariables)
  proof_of_query_partial_solve_wit_5_pure : query_partial_solve_wit_5_pure (programVariables := programVariables)
  proof_of_query_partial_solve_wit_6_pure : query_partial_solve_wit_6_pure (programVariables := programVariables)
  proof_of_query_partial_solve_wit_7_pure : query_partial_solve_wit_7_pure (programVariables := programVariables)
  proof_of_query_partial_solve_wit_8_pure : query_partial_solve_wit_8_pure (programVariables := programVariables)
  proof_of_query_partial_solve_wit_9_pure : query_partial_solve_wit_9_pure (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3 : solver_entail_wit_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_4 : solver_entail_wit_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_5_1 : solver_entail_wit_5_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_5_2 : solver_entail_wit_5_2 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_4_pure : solver_partial_solve_wit_4_pure (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_10_pure : solver_partial_solve_wit_10_pure (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_13_pure : solver_partial_solve_wit_13_pure (programVariables := programVariables)
  proof_of_solver_which_implies_wit_1 : solver_which_implies_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal
