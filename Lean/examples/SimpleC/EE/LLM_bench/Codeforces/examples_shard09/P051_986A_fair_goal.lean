import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_lib
import SimpleC.EE.LLM_bench.Codeforces.array2_ext_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P051_986A_fair_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def bfs_type_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (dist_before : (List Int)) (n : Int) (a : Int) (c : Int) (dist : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 100000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 100)) (PreH7 : (n = ((@Zlength Int) (goods)))) (PreH8 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH9 : (AdjBuild n m edges hd nx tlst)) (PreH10 : (NxtRange m nx)) (PreH11 : (ArcToRange n m tlst)) (PreH12 : (((@Zlength Int) (dist_before)) = 100005)) ,
  ((( &( "v" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.full dist 100005 dist_before)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def bfs_type_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (a : Int) (c : Int) (dist : Int) (dl : (List Int)) (v : Int) ,
forall (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Int) (goods)))) (PreH9 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst)) (PreH11 : (NxtRange m nx)) (PreH12 : (ArcToRange n m tlst)) (PreH13 : (1 <= v)) (PreH14 : (v <= (n + 1))) (PreH15 : (((@Zlength Int) (dl)) = 100005)) (PreH16 : forall (w : Int), (((1 <= w) ∧ (w < v)) -> (((@Znth Int) (w) (dl) ((0 : Int))) = (-1)))) ,
  (intArray.full dist 100005 ((@replace_Znth Int) (v) ((-1)) (dl)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
|--
  “ ((v + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (v + 1)) ”

noncomputable def bfs_type_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (a : Int) (c : Int) (dist : Int) (dl : (List Int)) (v : Int) ,
forall (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Int) (goods)))) (PreH9 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst)) (PreH11 : (NxtRange m nx)) (PreH12 : (ArcToRange n m tlst)) (PreH13 : (1 <= v)) (PreH14 : (v <= (n + 1))) (PreH15 : (((@Zlength Int) (dl)) = 100005)) (PreH16 : forall (w : Int), (((1 <= w) ∧ (w < v)) -> (((@Znth Int) (w) (dl) ((0 : Int))) = (-1)))) ,
  (intArray.full dist 100005 ((@replace_Znth Int) (v) ((-1)) (dl)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def bfs_type_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (a : Int) (c : Int) (dist : Int) (dl : (List Int)) (v : Int) ,
forall (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Int) (goods)))) (PreH9 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst)) (PreH11 : (NxtRange m nx)) (PreH12 : (ArcToRange n m tlst)) (PreH13 : (1 <= v)) (PreH14 : (v <= (n + 1))) (PreH15 : (((@Zlength Int) (dl)) = 100005)) (PreH16 : forall (w : Int), (((1 <= w) ∧ (w < v)) -> (((@Znth Int) (w) (dl) ((0 : Int))) = (-1)))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.full dist 100005 dl)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def bfs_type_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (a : Int) (c : Int) (dist : Int) (dl : (List Int)) (v : Int) ,
forall (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Int) (goods)))) (PreH9 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst)) (PreH11 : (NxtRange m nx)) (PreH12 : (ArcToRange n m tlst)) (PreH13 : (1 <= v)) (PreH14 : (v <= (n + 1))) (PreH15 : (((@Zlength Int) (dl)) = 100005)) (PreH16 : forall (w : Int), (((1 <= w) ∧ (w < v)) -> (((@Znth Int) (w) (dl) ((0 : Int))) = (-1)))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.full dist 100005 dl)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def bfs_type_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (a : Int) (c : Int) (dist : Int) (dl : (List Int)) (v : Int) ,
forall (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Int) (goods)))) (PreH9 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst)) (PreH11 : (NxtRange m nx)) (PreH12 : (ArcToRange n m tlst)) (PreH13 : (1 <= v)) (PreH14 : (v <= (n + 1))) (PreH15 : (((@Zlength Int) (dl)) = 100005)) (PreH16 : forall (w : Int), (((1 <= w) ∧ (w < v)) -> (((@Znth Int) (w) (dl) ((0 : Int))) = (-1)))) ,
  ((( &( "qt" ) )) # Int |->_)
  ** ((( &( "qh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.full dist 100005 dl)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def bfs_type_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (a : Int) (c : Int) (dist : Int) (dl : (List Int)) (v : Int) ,
forall (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Int) (goods)))) (PreH9 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst)) (PreH11 : (NxtRange m nx)) (PreH12 : (ArcToRange n m tlst)) (PreH13 : (1 <= v)) (PreH14 : (v <= (n + 1))) (PreH15 : (((@Zlength Int) (dl)) = 100005)) (PreH16 : forall (w : Int), (((1 <= w) ∧ (w < v)) -> (((@Znth Int) (w) (dl) ((0 : Int))) = (-1)))) ,
  ((( &( "qh" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.full dist 100005 dl)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def bfs_type_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (a : Int) (c : Int) (dist : Int) (dl : (List Int)) (v : Int) ,
forall (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Int) (goods)))) (PreH9 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst)) (PreH11 : (NxtRange m nx)) (PreH12 : (ArcToRange n m tlst)) (PreH13 : (1 <= v)) (PreH14 : (v <= (n + 1))) (PreH15 : (((@Zlength Int) (dl)) = 100005)) (PreH16 : forall (w : Int), (((1 <= w) ∧ (w < v)) -> (((@Znth Int) (w) (dl) ((0 : Int))) = (-1)))) ,
  ((( &( "v" ) )) # Int |->_)
  ** ((( &( "qt" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "qh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.full dist 100005 dl)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def bfs_type_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (a : Int) (c : Int) (dist : Int) (dl : (List Int)) (Q : (List Int)) (v : Int) (qh : Int) (qt : Int) ,
forall (PreH1 : ((Znth (v - 1) goods (0 : Int)) = c)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Int) (goods)))) (PreH10 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst)) (PreH12 : (NxtRange m nx)) (PreH13 : (ArcToRange n m tlst)) (PreH14 : (1 <= v)) (PreH15 : (v <= (n + 1))) (PreH16 : (qh = (0 : Int))) (PreH17 : ((0 : Int) <= qt)) (PreH18 : (qt = ((@Zlength Int) (Q)))) (PreH19 : (qt <= (v - 1))) (PreH20 : (((@Zlength Int) (dl)) = 100005)) (PreH21 : (BfsInit n goods c Q dl v)) ,
  (intArray.seg a 1 (n + 1) goods)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "qh" ) )) # Int |-> (qh))
  ** ((( &( "qt" ) )) # Int |-> (qt))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.seg ( &( "queue_" ) ) (0 : Int) qt Q)
  ** (intArray.undef_seg ( &( "queue_" ) ) qt n)
  ** (intArray.full dist 100005 dl)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def bfs_type_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (a : Int) (c : Int) (dist : Int) (dl : (List Int)) (Q : (List Int)) (v : Int) (qh : Int) (qt : Int) ,
forall (PreH1 : ((Znth (v - 1) goods (0 : Int)) = c)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Int) (goods)))) (PreH10 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst)) (PreH12 : (NxtRange m nx)) (PreH13 : (ArcToRange n m tlst)) (PreH14 : (1 <= v)) (PreH15 : (v <= (n + 1))) (PreH16 : (qh = (0 : Int))) (PreH17 : ((0 : Int) <= qt)) (PreH18 : (qt = ((@Zlength Int) (Q)))) (PreH19 : (qt <= (v - 1))) (PreH20 : (((@Zlength Int) (dl)) = 100005)) (PreH21 : (BfsInit n goods c Q dl v)) ,
  (intArray.seg ( &( "queue_" ) ) (0 : Int) (qt + 1) (Q ++ (v :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "queue_" ) ) (qt + 1) n)
  ** (intArray.full dist 100005 ((@replace_Znth Int) (v) ((0 : Int)) (dl)))
  ** (intArray.seg a 1 (n + 1) goods)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "qh" ) )) # Int |-> (qh))
  ** ((( &( "qt" ) )) # Int |-> (qt))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
|--
  “ ((qt + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (qt + 1)) ”

noncomputable def bfs_type_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (a : Int) (c : Int) (dist : Int) (dl : (List Int)) (Q : (List Int)) (v : Int) (qh : Int) (qt : Int) ,
forall (PreH1 : ((Znth (v - 1) goods (0 : Int)) = c)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Int) (goods)))) (PreH10 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst)) (PreH12 : (NxtRange m nx)) (PreH13 : (ArcToRange n m tlst)) (PreH14 : (1 <= v)) (PreH15 : (v <= (n + 1))) (PreH16 : (qh = (0 : Int))) (PreH17 : ((0 : Int) <= qt)) (PreH18 : (qt = ((@Zlength Int) (Q)))) (PreH19 : (qt <= (v - 1))) (PreH20 : (((@Zlength Int) (dl)) = 100005)) (PreH21 : (BfsInit n goods c Q dl v)) ,
  (intArray.seg ( &( "queue_" ) ) (0 : Int) (qt + 1) (Q ++ (v :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "queue_" ) ) (qt + 1) n)
  ** (intArray.full dist 100005 ((@replace_Znth Int) (v) ((0 : Int)) (dl)))
  ** (intArray.seg a 1 (n + 1) goods)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "qh" ) )) # Int |-> (qh))
  ** ((( &( "qt" ) )) # Int |-> (qt))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def bfs_type_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (a : Int) (c : Int) (dist : Int) (dl : (List Int)) (Q : (List Int)) (v : Int) (qh : Int) (qt : Int) ,
forall (PreH1 : ((Znth (v - 1) goods (0 : Int)) = c)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Int) (goods)))) (PreH10 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst)) (PreH12 : (NxtRange m nx)) (PreH13 : (ArcToRange n m tlst)) (PreH14 : (1 <= v)) (PreH15 : (v <= (n + 1))) (PreH16 : (qh = (0 : Int))) (PreH17 : ((0 : Int) <= qt)) (PreH18 : (qt = ((@Zlength Int) (Q)))) (PreH19 : (qt <= (v - 1))) (PreH20 : (((@Zlength Int) (dl)) = 100005)) (PreH21 : (BfsInit n goods c Q dl v)) ,
  (intArray.seg ( &( "queue_" ) ) (0 : Int) (qt + 1) (Q ++ (v :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "queue_" ) ) (qt + 1) n)
  ** (intArray.full dist 100005 ((@replace_Znth Int) (v) ((0 : Int)) (dl)))
  ** (intArray.seg a 1 (n + 1) goods)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "qh" ) )) # Int |-> (qh))
  ** ((( &( "qt" ) )) # Int |-> ((qt + 1)))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
|--
  “ ((v + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (v + 1)) ”

noncomputable def bfs_type_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (a : Int) (c : Int) (dist : Int) (dl : (List Int)) (Q : (List Int)) (v : Int) (qh : Int) (qt : Int) ,
forall (PreH1 : ((Znth (v - 1) goods (0 : Int)) = c)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Int) (goods)))) (PreH10 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst)) (PreH12 : (NxtRange m nx)) (PreH13 : (ArcToRange n m tlst)) (PreH14 : (1 <= v)) (PreH15 : (v <= (n + 1))) (PreH16 : (qh = (0 : Int))) (PreH17 : ((0 : Int) <= qt)) (PreH18 : (qt = ((@Zlength Int) (Q)))) (PreH19 : (qt <= (v - 1))) (PreH20 : (((@Zlength Int) (dl)) = 100005)) (PreH21 : (BfsInit n goods c Q dl v)) ,
  (intArray.seg ( &( "queue_" ) ) (0 : Int) (qt + 1) (Q ++ (v :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "queue_" ) ) (qt + 1) n)
  ** (intArray.full dist 100005 ((@replace_Znth Int) (v) ((0 : Int)) (dl)))
  ** (intArray.seg a 1 (n + 1) goods)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "qh" ) )) # Int |-> (qh))
  ** ((( &( "qt" ) )) # Int |-> ((qt + 1)))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def bfs_type_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (a : Int) (c : Int) (dist : Int) (dl : (List Int)) (Q : (List Int)) (v : Int) (qh : Int) (qt : Int) ,
forall (PreH1 : ((Znth (v - 1) goods (0 : Int)) ≠ c)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Int) (goods)))) (PreH10 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst)) (PreH12 : (NxtRange m nx)) (PreH13 : (ArcToRange n m tlst)) (PreH14 : (1 <= v)) (PreH15 : (v <= (n + 1))) (PreH16 : (qh = (0 : Int))) (PreH17 : ((0 : Int) <= qt)) (PreH18 : (qt = ((@Zlength Int) (Q)))) (PreH19 : (qt <= (v - 1))) (PreH20 : (((@Zlength Int) (dl)) = 100005)) (PreH21 : (BfsInit n goods c Q dl v)) ,
  (intArray.seg a 1 (n + 1) goods)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "qh" ) )) # Int |-> (qh))
  ** ((( &( "qt" ) )) # Int |-> (qt))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.seg ( &( "queue_" ) ) (0 : Int) qt Q)
  ** (intArray.undef_seg ( &( "queue_" ) ) qt n)
  ** (intArray.full dist 100005 dl)
|--
  “ ((v + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (v + 1)) ”

noncomputable def bfs_type_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (a : Int) (c : Int) (dist : Int) (dl : (List Int)) (Q : (List Int)) (v : Int) (qh : Int) (qt : Int) ,
forall (PreH1 : ((Znth (v - 1) goods (0 : Int)) ≠ c)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Int) (goods)))) (PreH10 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst)) (PreH12 : (NxtRange m nx)) (PreH13 : (ArcToRange n m tlst)) (PreH14 : (1 <= v)) (PreH15 : (v <= (n + 1))) (PreH16 : (qh = (0 : Int))) (PreH17 : ((0 : Int) <= qt)) (PreH18 : (qt = ((@Zlength Int) (Q)))) (PreH19 : (qt <= (v - 1))) (PreH20 : (((@Zlength Int) (dl)) = 100005)) (PreH21 : (BfsInit n goods c Q dl v)) ,
  (intArray.seg a 1 (n + 1) goods)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "qh" ) )) # Int |-> (qh))
  ** ((( &( "qt" ) )) # Int |-> (qt))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.seg ( &( "queue_" ) ) (0 : Int) qt Q)
  ** (intArray.undef_seg ( &( "queue_" ) ) qt n)
  ** (intArray.full dist 100005 dl)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def bfs_type_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (a : Int) (c : Int) (dist : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) ,
forall (PreH1 : (qh < qt)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Int) (goods)))) (PreH9 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst)) (PreH11 : (NxtRange m nx)) (PreH12 : (ArcToRange n m tlst)) (PreH13 : ((0 : Int) <= qh)) (PreH14 : (qh <= qt)) (PreH15 : (qt = ((@Zlength Int) (Q)))) (PreH16 : (qt <= n)) (PreH17 : (((@Zlength Int) (dl)) = 100005)) (PreH18 : (BfsCore n edges goods c Q dl)) (PreH19 : (BfsExpanded n edges Q dl qh)) (PreH20 : ((qh < qt) -> (BfsBounded Q dl (((@Znth Int) (((@Znth Int) (qh) (Q) ((0 : Int)))) (dl) ((0 : Int))) + 1)))) ,
  (intArray.seg ( &( "queue_" ) ) (0 : Int) qt Q)
  ** ((( &( "u" ) )) # Int |-> ((Znth (qh - (0 : Int)) Q (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "qh" ) )) # Int |-> (qh))
  ** ((( &( "qt" ) )) # Int |-> (qt))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_seg ( &( "queue_" ) ) qt n)
  ** (intArray.full dist 100005 dl)
|--
  “ ((qh + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (qh + 1)) ”

noncomputable def bfs_type_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (a : Int) (c : Int) (dist : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) ,
forall (PreH1 : (qh < qt)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Int) (goods)))) (PreH9 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst)) (PreH11 : (NxtRange m nx)) (PreH12 : (ArcToRange n m tlst)) (PreH13 : ((0 : Int) <= qh)) (PreH14 : (qh <= qt)) (PreH15 : (qt = ((@Zlength Int) (Q)))) (PreH16 : (qt <= n)) (PreH17 : (((@Zlength Int) (dl)) = 100005)) (PreH18 : (BfsCore n edges goods c Q dl)) (PreH19 : (BfsExpanded n edges Q dl qh)) (PreH20 : ((qh < qt) -> (BfsBounded Q dl (((@Znth Int) (((@Znth Int) (qh) (Q) ((0 : Int)))) (dl) ((0 : Int))) + 1)))) ,
  (intArray.seg ( &( "queue_" ) ) (0 : Int) qt Q)
  ** ((( &( "u" ) )) # Int |-> ((Znth (qh - (0 : Int)) Q (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "qh" ) )) # Int |-> (qh))
  ** ((( &( "qt" ) )) # Int |-> (qt))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_seg ( &( "queue_" ) ) qt n)
  ** (intArray.full dist 100005 dl)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def bfs_type_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (a : Int) (c : Int) (dist : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) (u : Int) (e : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 100000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 100)) (PreH7 : (n = ((@Zlength Int) (goods)))) (PreH8 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH9 : (AdjBuild n m edges hd nx tlst)) (PreH10 : (NxtRange m nx)) (PreH11 : (ArcToRange n m tlst)) (PreH12 : (1 <= qh)) (PreH13 : (qh <= qt)) (PreH14 : (qt = ((@Zlength Int) (Q)))) (PreH15 : (qt <= n)) (PreH16 : (u = ((@Znth Int) ((qh - 1)) (Q) ((0 : Int))))) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : ((0 : Int) <= ((@Znth Int) (u) (dl) ((0 : Int))))) (PreH20 : (((@Znth Int) (u) (dl) ((0 : Int))) <= (n - 1))) (PreH21 : ((-1) <= e)) (PreH22 : (e < (2 * m))) (PreH23 : (((@Zlength Int) (dl)) = 100005)) (PreH24 : ((e ≠ (-1)) -> ((1 <= ((@Znth Int) (e) (tlst) ((0 : Int)))) ∧ (((@Znth Int) (e) (tlst) ((0 : Int))) <= n)))) (PreH25 : (((e ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) (e) (tlst) ((0 : Int)))) (dl) ((0 : Int))) < (0 : Int))) -> (qt < n))) (PreH26 : (BfsCore n edges goods c Q dl)) (PreH27 : (BfsExpanded n edges Q dl (qh - 1))) (PreH28 : (BfsBounded Q dl (((@Znth Int) (u) (dl) ((0 : Int))) + 1))) (PreH29 : (BfsScan m edges nx tlst Q dl u e)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "qh" ) )) # Int |-> (qh))
  ** ((( &( "qt" ) )) # Int |-> (qt))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "e" ) )) # Int |-> (e))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.seg ( &( "queue_" ) ) (0 : Int) qt Q)
  ** (intArray.undef_seg ( &( "queue_" ) ) qt n)
  ** (intArray.full dist 100005 dl)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def bfs_type_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (a : Int) (c : Int) (dist : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) (u : Int) (e : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 100000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 100)) (PreH7 : (n = ((@Zlength Int) (goods)))) (PreH8 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH9 : (AdjBuild n m edges hd nx tlst)) (PreH10 : (NxtRange m nx)) (PreH11 : (ArcToRange n m tlst)) (PreH12 : (1 <= qh)) (PreH13 : (qh <= qt)) (PreH14 : (qt = ((@Zlength Int) (Q)))) (PreH15 : (qt <= n)) (PreH16 : (u = ((@Znth Int) ((qh - 1)) (Q) ((0 : Int))))) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : ((0 : Int) <= ((@Znth Int) (u) (dl) ((0 : Int))))) (PreH20 : (((@Znth Int) (u) (dl) ((0 : Int))) <= (n - 1))) (PreH21 : ((-1) <= e)) (PreH22 : (e < (2 * m))) (PreH23 : (((@Zlength Int) (dl)) = 100005)) (PreH24 : ((e ≠ (-1)) -> ((1 <= ((@Znth Int) (e) (tlst) ((0 : Int)))) ∧ (((@Znth Int) (e) (tlst) ((0 : Int))) <= n)))) (PreH25 : (((e ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) (e) (tlst) ((0 : Int)))) (dl) ((0 : Int))) < (0 : Int))) -> (qt < n))) (PreH26 : (BfsCore n edges goods c Q dl)) (PreH27 : (BfsExpanded n edges Q dl (qh - 1))) (PreH28 : (BfsBounded Q dl (((@Znth Int) (u) (dl) ((0 : Int))) + 1))) (PreH29 : (BfsScan m edges nx tlst Q dl u e)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "qh" ) )) # Int |-> (qh))
  ** ((( &( "qt" ) )) # Int |-> (qt))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "e" ) )) # Int |-> (e))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.seg ( &( "queue_" ) ) (0 : Int) qt Q)
  ** (intArray.undef_seg ( &( "queue_" ) ) qt n)
  ** (intArray.full dist 100005 dl)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def bfs_type_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (a : Int) (c : Int) (dist : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) (u : Int) (e : Int) ,
forall (PreH1 : (e ≠ (-1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Int) (goods)))) (PreH9 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst)) (PreH11 : (NxtRange m nx)) (PreH12 : (ArcToRange n m tlst)) (PreH13 : (1 <= qh)) (PreH14 : (qh <= qt)) (PreH15 : (qt = ((@Zlength Int) (Q)))) (PreH16 : (qt <= n)) (PreH17 : (u = ((@Znth Int) ((qh - 1)) (Q) ((0 : Int))))) (PreH18 : (1 <= u)) (PreH19 : (u <= n)) (PreH20 : ((0 : Int) <= ((@Znth Int) (u) (dl) ((0 : Int))))) (PreH21 : (((@Znth Int) (u) (dl) ((0 : Int))) <= (n - 1))) (PreH22 : ((-1) <= e)) (PreH23 : (e < (2 * m))) (PreH24 : (((@Zlength Int) (dl)) = 100005)) (PreH25 : ((e ≠ (-1)) -> ((1 <= ((@Znth Int) (e) (tlst) ((0 : Int)))) ∧ (((@Znth Int) (e) (tlst) ((0 : Int))) <= n)))) (PreH26 : (((e ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) (e) (tlst) ((0 : Int)))) (dl) ((0 : Int))) < (0 : Int))) -> (qt < n))) (PreH27 : (BfsCore n edges goods c Q dl)) (PreH28 : (BfsExpanded n edges Q dl (qh - 1))) (PreH29 : (BfsBounded Q dl (((@Znth Int) (u) (dl) ((0 : Int))) + 1))) (PreH30 : (BfsScan m edges nx tlst Q dl u e)) ,
  (intArray.full dist 100005 dl)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** ((( &( "v" ) )) # Int |-> ((Znth e tlst (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "qh" ) )) # Int |-> (qh))
  ** ((( &( "qt" ) )) # Int |-> (qt))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "e" ) )) # Int |-> (e))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.seg ( &( "queue_" ) ) (0 : Int) qt Q)
  ** (intArray.undef_seg ( &( "queue_" ) ) qt n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def bfs_type_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (a : Int) (c : Int) (dist : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) (u : Int) (e : Int) ,
forall (PreH1 : ((Znth (Znth e tlst (0 : Int)) dl (0 : Int)) < (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Int) (goods)))) (PreH10 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst)) (PreH12 : (NxtRange m nx)) (PreH13 : (ArcToRange n m tlst)) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Int) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Int) ((qh - 1)) (Q) ((0 : Int))))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : ((0 : Int) <= ((@Znth Int) (u) (dl) ((0 : Int))))) (PreH22 : (((@Znth Int) (u) (dl) ((0 : Int))) <= (n - 1))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m))) (PreH25 : (((@Zlength Int) (dl)) = 100005)) (PreH26 : ((e ≠ (-1)) -> ((1 <= ((@Znth Int) (e) (tlst) ((0 : Int)))) ∧ (((@Znth Int) (e) (tlst) ((0 : Int))) <= n)))) (PreH27 : (((e ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) (e) (tlst) ((0 : Int)))) (dl) ((0 : Int))) < (0 : Int))) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl)) (PreH29 : (BfsExpanded n edges Q dl (qh - 1))) (PreH30 : (BfsBounded Q dl (((@Znth Int) (u) (dl) ((0 : Int))) + 1))) (PreH31 : (BfsScan m edges nx tlst Q dl u e)) ,
  (intArray.full dist 100005 dl)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** ((( &( "v" ) )) # Int |-> ((Znth e tlst (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "qh" ) )) # Int |-> (qh))
  ** ((( &( "qt" ) )) # Int |-> (qt))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "e" ) )) # Int |-> (e))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.seg ( &( "queue_" ) ) (0 : Int) qt Q)
  ** (intArray.undef_seg ( &( "queue_" ) ) qt n)
|--
  “ (((Znth u dl (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth u dl (0 : Int)) + 1)) ”

noncomputable def bfs_type_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (a : Int) (c : Int) (dist : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) (u : Int) (e : Int) ,
forall (PreH1 : ((Znth (Znth e tlst (0 : Int)) dl (0 : Int)) < (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Int) (goods)))) (PreH10 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst)) (PreH12 : (NxtRange m nx)) (PreH13 : (ArcToRange n m tlst)) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Int) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Int) ((qh - 1)) (Q) ((0 : Int))))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : ((0 : Int) <= ((@Znth Int) (u) (dl) ((0 : Int))))) (PreH22 : (((@Znth Int) (u) (dl) ((0 : Int))) <= (n - 1))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m))) (PreH25 : (((@Zlength Int) (dl)) = 100005)) (PreH26 : ((e ≠ (-1)) -> ((1 <= ((@Znth Int) (e) (tlst) ((0 : Int)))) ∧ (((@Znth Int) (e) (tlst) ((0 : Int))) <= n)))) (PreH27 : (((e ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) (e) (tlst) ((0 : Int)))) (dl) ((0 : Int))) < (0 : Int))) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl)) (PreH29 : (BfsExpanded n edges Q dl (qh - 1))) (PreH30 : (BfsBounded Q dl (((@Znth Int) (u) (dl) ((0 : Int))) + 1))) (PreH31 : (BfsScan m edges nx tlst Q dl u e)) ,
  (intArray.full dist 100005 dl)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** ((( &( "v" ) )) # Int |-> ((Znth e tlst (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "qh" ) )) # Int |-> (qh))
  ** ((( &( "qt" ) )) # Int |-> (qt))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "e" ) )) # Int |-> (e))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.seg ( &( "queue_" ) ) (0 : Int) qt Q)
  ** (intArray.undef_seg ( &( "queue_" ) ) qt n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def bfs_type_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (a : Int) (c : Int) (dist : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) (u : Int) (e : Int) ,
forall (PreH1 : ((Znth (Znth e tlst (0 : Int)) dl (0 : Int)) < (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Int) (goods)))) (PreH10 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst)) (PreH12 : (NxtRange m nx)) (PreH13 : (ArcToRange n m tlst)) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Int) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Int) ((qh - 1)) (Q) ((0 : Int))))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : ((0 : Int) <= ((@Znth Int) (u) (dl) ((0 : Int))))) (PreH22 : (((@Znth Int) (u) (dl) ((0 : Int))) <= (n - 1))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m))) (PreH25 : (((@Zlength Int) (dl)) = 100005)) (PreH26 : ((e ≠ (-1)) -> ((1 <= ((@Znth Int) (e) (tlst) ((0 : Int)))) ∧ (((@Znth Int) (e) (tlst) ((0 : Int))) <= n)))) (PreH27 : (((e ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) (e) (tlst) ((0 : Int)))) (dl) ((0 : Int))) < (0 : Int))) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl)) (PreH29 : (BfsExpanded n edges Q dl (qh - 1))) (PreH30 : (BfsBounded Q dl (((@Znth Int) (u) (dl) ((0 : Int))) + 1))) (PreH31 : (BfsScan m edges nx tlst Q dl u e)) ,
  (intArray.seg ( &( "queue_" ) ) (0 : Int) (qt + 1) (Q ++ ((Znth e tlst (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "queue_" ) ) (qt + 1) n)
  ** (intArray.full dist 100005 ((@replace_Znth Int) ((Znth e tlst (0 : Int))) (((Znth u dl (0 : Int)) + 1)) (dl)))
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** ((( &( "v" ) )) # Int |-> ((Znth e tlst (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "qh" ) )) # Int |-> (qh))
  ** ((( &( "qt" ) )) # Int |-> (qt))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "e" ) )) # Int |-> (e))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
|--
  “ ((qt + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (qt + 1)) ”

noncomputable def bfs_type_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (a : Int) (c : Int) (dist : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) (u : Int) (e : Int) ,
forall (PreH1 : ((Znth (Znth e tlst (0 : Int)) dl (0 : Int)) < (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Int) (goods)))) (PreH10 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst)) (PreH12 : (NxtRange m nx)) (PreH13 : (ArcToRange n m tlst)) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Int) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Int) ((qh - 1)) (Q) ((0 : Int))))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : ((0 : Int) <= ((@Znth Int) (u) (dl) ((0 : Int))))) (PreH22 : (((@Znth Int) (u) (dl) ((0 : Int))) <= (n - 1))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m))) (PreH25 : (((@Zlength Int) (dl)) = 100005)) (PreH26 : ((e ≠ (-1)) -> ((1 <= ((@Znth Int) (e) (tlst) ((0 : Int)))) ∧ (((@Znth Int) (e) (tlst) ((0 : Int))) <= n)))) (PreH27 : (((e ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) (e) (tlst) ((0 : Int)))) (dl) ((0 : Int))) < (0 : Int))) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl)) (PreH29 : (BfsExpanded n edges Q dl (qh - 1))) (PreH30 : (BfsBounded Q dl (((@Znth Int) (u) (dl) ((0 : Int))) + 1))) (PreH31 : (BfsScan m edges nx tlst Q dl u e)) ,
  (intArray.seg ( &( "queue_" ) ) (0 : Int) (qt + 1) (Q ++ ((Znth e tlst (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "queue_" ) ) (qt + 1) n)
  ** (intArray.full dist 100005 ((@replace_Znth Int) ((Znth e tlst (0 : Int))) (((Znth u dl (0 : Int)) + 1)) (dl)))
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** ((( &( "v" ) )) # Int |-> ((Znth e tlst (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "qh" ) )) # Int |-> (qh))
  ** ((( &( "qt" ) )) # Int |-> (qt))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "e" ) )) # Int |-> (e))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def bfs_type_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (dist_before : (List Int)) (n : Int) (a : Int) (c : Int) (dist : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 100000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 100)) (PreH7 : (n = ((@Zlength Int) (goods)))) (PreH8 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH9 : (AdjBuild n m edges hd nx tlst)) (PreH10 : (NxtRange m nx)) (PreH11 : (ArcToRange n m tlst)) (PreH12 : (((@Zlength Int) (dist_before)) = 100005)) ,
  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.full dist 100005 dist_before)
|--
  EX dl : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= c) ” &&
  “ (c <= 100) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (edges))) ” &&
  “ (AdjBuild n m edges hd nx tlst) ” &&
  “ (NxtRange m nx) ” &&
  “ (ArcToRange n m tlst) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (n + 1)) ” &&
  “ (((@Zlength Int) (dl)) = 100005) ” &&
  “ forall (w : Int), (((1 <= w) ∧ (w < 1)) -> (((@Znth Int) (w) (dl) ((0 : Int))) = (-1))) ”
  &&  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.full dist 100005 dl)
) ∨
(
forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (dist_before : (List Int)) (n : Int) (c : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 100000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 100)) (PreH7 : (n = ((@Zlength Int) (goods)))) (PreH8 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH9 : (AdjBuild n m edges hd nx tlst)) (PreH10 : (NxtRange m nx)) (PreH11 : (ArcToRange n m tlst)) (PreH12 : (((@Zlength Int) (dist_before)) = 100005)) ,
  TT && emp 
|--
  “ forall (w : Int), (((1 <= w) ∧ (w < 1)) -> (((@Znth Int) (w) (dist_before) ((0 : Int))) = (-1))) ”
  &&  emp
)

noncomputable def bfs_type_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (dist_before : (List Int)) (n : Int) (c : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 100000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 100)) (PreH7 : (n = ((@Zlength Int) (goods)))) (PreH8 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH9 : (AdjBuild n m edges hd nx tlst)) (PreH10 : (NxtRange m nx)) (PreH11 : (ArcToRange n m tlst)) (PreH12 : (((@Zlength Int) (dist_before)) = 100005)) ,
  forall (w : Int), (((1 <= w) ∧ (w < 1)) -> (((@Znth Int) (w) (dist_before) ((0 : Int))) = (-1)))

noncomputable def bfs_type_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (a : Int) (c : Int) (dist : Int) (dl : (List Int)) (v : Int) ,
forall (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Int) (goods)))) (PreH9 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst)) (PreH11 : (NxtRange m nx)) (PreH12 : (ArcToRange n m tlst)) (PreH13 : (1 <= v)) (PreH14 : (v <= (n + 1))) (PreH15 : (((@Zlength Int) (dl)) = 100005)) (PreH16 : forall (w : Int), (((1 <= w) ∧ (w < v)) -> (((@Znth Int) (w) (dl) ((0 : Int))) = (-1)))) ,
  (intArray.full dist 100005 ((@replace_Znth Int) (v) ((-1)) (dl)))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
|--
  EX dl_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= c) ” &&
  “ (c <= 100) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (edges))) ” &&
  “ (AdjBuild n m edges hd nx tlst) ” &&
  “ (NxtRange m nx) ” &&
  “ (ArcToRange n m tlst) ” &&
  “ (1 <= (v + 1)) ” &&
  “ ((v + 1) <= (n + 1)) ” &&
  “ (((@Zlength Int) (dl_2)) = 100005) ” &&
  “ forall (w : Int), (((1 <= w) ∧ (w < (v + 1))) -> (((@Znth Int) (w) (dl_2) ((0 : Int))) = (-1))) ”
  &&  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.full dist 100005 dl_2)
) ∨
(
forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (c : Int) (dl : (List Int)) (v : Int) ,
forall (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Int) (goods)))) (PreH9 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst)) (PreH11 : (NxtRange m nx)) (PreH12 : (ArcToRange n m tlst)) (PreH13 : (1 <= v)) (PreH14 : (v <= (n + 1))) (PreH15 : (((@Zlength Int) (dl)) = 100005)) (PreH16 : forall (w : Int), (((1 <= w) ∧ (w < v)) -> (((@Znth Int) (w) (dl) ((0 : Int))) = (-1)))) ,
  TT && emp 
|--
  “ forall (w : Int), (((1 <= w) ∧ (w < (v + 1))) -> (((@Znth Int) (w) (((@replace_Znth Int) (v) ((-1)) (dl))) ((0 : Int))) = (-1))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (v) ((-1)) (dl)))) = 100005) ”
  &&  emp
)

noncomputable def bfs_type_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (c : Int) (dl : (List Int)) (v : Int) ,
forall (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Int) (goods)))) (PreH9 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst)) (PreH11 : (NxtRange m nx)) (PreH12 : (ArcToRange n m tlst)) (PreH13 : (1 <= v)) (PreH14 : (v <= (n + 1))) (PreH15 : (((@Zlength Int) (dl)) = 100005)) (PreH16 : forall (w : Int), (((1 <= w) ∧ (w < v)) -> (((@Znth Int) (w) (dl) ((0 : Int))) = (-1)))) ,
  forall (w : Int), (((1 <= w) ∧ (w < (v + 1))) -> (((@Znth Int) (w) (((@replace_Znth Int) (v) ((-1)) (dl))) ((0 : Int))) = (-1)))

noncomputable def bfs_type_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (c : Int) (dl : (List Int)) (v : Int) ,
forall (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Int) (goods)))) (PreH9 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst)) (PreH11 : (NxtRange m nx)) (PreH12 : (ArcToRange n m tlst)) (PreH13 : (1 <= v)) (PreH14 : (v <= (n + 1))) (PreH15 : (((@Zlength Int) (dl)) = 100005)) (PreH16 : forall (w : Int), (((1 <= w) ∧ (w < v)) -> (((@Znth Int) (w) (dl) ((0 : Int))) = (-1)))) ,
  (((@Zlength Int) (((@replace_Znth Int) (v) ((-1)) (dl)))) = 100005)

noncomputable def bfs_type_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (a : Int) (c : Int) (dist : Int) (dl : (List Int)) (v : Int) ,
forall (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Int) (goods)))) (PreH9 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst)) (PreH11 : (NxtRange m nx)) (PreH12 : (ArcToRange n m tlst)) (PreH13 : (1 <= v)) (PreH14 : (v <= (n + 1))) (PreH15 : (((@Zlength Int) (dl)) = 100005)) (PreH16 : forall (w : Int), (((1 <= w) ∧ (w < v)) -> (((@Znth Int) (w) (dl) ((0 : Int))) = (-1)))) ,
  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.full dist 100005 dl)
|--
  EX dl_2 : (List Int), EX Q : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= c) ” &&
  “ (c <= 100) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (edges))) ” &&
  “ (AdjBuild n m edges hd nx tlst) ” &&
  “ (NxtRange m nx) ” &&
  “ (ArcToRange n m tlst) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (n + 1)) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) = ((@Zlength Int) (Q))) ” &&
  “ ((0 : Int) <= (1 - 1)) ” &&
  “ (((@Zlength Int) (dl_2)) = 100005) ” &&
  “ (BfsInit n goods c Q dl_2 1) ”
  &&  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.seg ( &( "queue_" ) ) (0 : Int) (0 : Int) Q)
  ** (intArray.undef_seg ( &( "queue_" ) ) (0 : Int) n)
  ** (intArray.full dist 100005 dl_2)
) ∨
(
forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (c : Int) (dl : (List Int)) (v : Int) ,
forall (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Int) (goods)))) (PreH9 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst)) (PreH11 : (NxtRange m nx)) (PreH12 : (ArcToRange n m tlst)) (PreH13 : (1 <= v)) (PreH14 : (v <= (n + 1))) (PreH15 : (((@Zlength Int) (dl)) = 100005)) (PreH16 : forall (w : Int), (((1 <= w) ∧ (w < v)) -> (((@Znth Int) (w) (dl) ((0 : Int))) = (-1)))) ,
  TT && emp 
|--
  “ (BfsInit n goods c (@List.nil Int) dl 1) ” &&
  “ ((0 : Int) = ((@Zlength Int) ((@List.nil Int)))) ”
  &&  emp
)

noncomputable def bfs_type_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (c : Int) (dl : (List Int)) (v : Int) ,
forall (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Int) (goods)))) (PreH9 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst)) (PreH11 : (NxtRange m nx)) (PreH12 : (ArcToRange n m tlst)) (PreH13 : (1 <= v)) (PreH14 : (v <= (n + 1))) (PreH15 : (((@Zlength Int) (dl)) = 100005)) (PreH16 : forall (w : Int), (((1 <= w) ∧ (w < v)) -> (((@Znth Int) (w) (dl) ((0 : Int))) = (-1)))) ,
  (BfsInit n goods c (@List.nil Int) dl 1)

noncomputable def bfs_type_entail_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (c : Int) (dl : (List Int)) (v : Int) ,
forall (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Int) (goods)))) (PreH9 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst)) (PreH11 : (NxtRange m nx)) (PreH12 : (ArcToRange n m tlst)) (PreH13 : (1 <= v)) (PreH14 : (v <= (n + 1))) (PreH15 : (((@Zlength Int) (dl)) = 100005)) (PreH16 : forall (w : Int), (((1 <= w) ∧ (w < v)) -> (((@Znth Int) (w) (dl) ((0 : Int))) = (-1)))) ,
  ((0 : Int) = ((@Zlength Int) ((@List.nil Int))))

noncomputable def bfs_type_entail_wit_4_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (a : Int) (c : Int) (dist : Int) (dl : (List Int)) (Q : (List Int)) (v : Int) (qh : Int) (qt : Int) ,
forall (PreH1 : ((Znth (v - 1) goods (0 : Int)) = c)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Int) (goods)))) (PreH10 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst)) (PreH12 : (NxtRange m nx)) (PreH13 : (ArcToRange n m tlst)) (PreH14 : (1 <= v)) (PreH15 : (v <= (n + 1))) (PreH16 : (qh = (0 : Int))) (PreH17 : ((0 : Int) <= qt)) (PreH18 : (qt = ((@Zlength Int) (Q)))) (PreH19 : (qt <= (v - 1))) (PreH20 : (((@Zlength Int) (dl)) = 100005)) (PreH21 : (BfsInit n goods c Q dl v)) ,
  (intArray.seg ( &( "queue_" ) ) (0 : Int) (qt + 1) (Q ++ (v :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "queue_" ) ) (qt + 1) n)
  ** (intArray.full dist 100005 ((@replace_Znth Int) (v) ((0 : Int)) (dl)))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
|--
  EX dl_2 : (List Int), EX Q_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= c) ” &&
  “ (c <= 100) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (edges))) ” &&
  “ (AdjBuild n m edges hd nx tlst) ” &&
  “ (NxtRange m nx) ” &&
  “ (ArcToRange n m tlst) ” &&
  “ (1 <= (v + 1)) ” &&
  “ ((v + 1) <= (n + 1)) ” &&
  “ (qh = (0 : Int)) ” &&
  “ ((0 : Int) <= (qt + 1)) ” &&
  “ ((qt + 1) = ((@Zlength Int) (Q_2))) ” &&
  “ ((qt + 1) <= ((v + 1) - 1)) ” &&
  “ (((@Zlength Int) (dl_2)) = 100005) ” &&
  “ (BfsInit n goods c Q_2 dl_2 (v + 1)) ”
  &&  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.seg ( &( "queue_" ) ) (0 : Int) (qt + 1) Q_2)
  ** (intArray.undef_seg ( &( "queue_" ) ) (qt + 1) n)
  ** (intArray.full dist 100005 dl_2)
) ∨
(
forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (c : Int) (dl : (List Int)) (Q : (List Int)) (v : Int) (qh : Int) (qt : Int) ,
forall (PreH1 : ((Znth (v - 1) goods (0 : Int)) = c)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Int) (goods)))) (PreH10 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst)) (PreH12 : (NxtRange m nx)) (PreH13 : (ArcToRange n m tlst)) (PreH14 : (1 <= v)) (PreH15 : (v <= (n + 1))) (PreH16 : (qh = (0 : Int))) (PreH17 : ((0 : Int) <= qt)) (PreH18 : (qt = ((@Zlength Int) (Q)))) (PreH19 : (qt <= (v - 1))) (PreH20 : (((@Zlength Int) (dl)) = 100005)) (PreH21 : (BfsInit n goods c Q dl v)) ,
  TT && emp 
|--
  “ (BfsInit n goods c (Q ++ (v :: (@List.nil Int))) ((@replace_Znth Int) (v) ((0 : Int)) (dl)) (v + 1)) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (v) ((0 : Int)) (dl)))) = 100005) ” &&
  “ ((qt + 1) = ((@Zlength Int) ((Q ++ (v :: (@List.nil Int)))))) ”
  &&  emp
)

noncomputable def bfs_type_entail_wit_4_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (c : Int) (dl : (List Int)) (Q : (List Int)) (v : Int) (qh : Int) (qt : Int) ,
forall (PreH1 : ((Znth (v - 1) goods (0 : Int)) = c)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Int) (goods)))) (PreH10 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst)) (PreH12 : (NxtRange m nx)) (PreH13 : (ArcToRange n m tlst)) (PreH14 : (1 <= v)) (PreH15 : (v <= (n + 1))) (PreH16 : (qh = (0 : Int))) (PreH17 : ((0 : Int) <= qt)) (PreH18 : (qt = ((@Zlength Int) (Q)))) (PreH19 : (qt <= (v - 1))) (PreH20 : (((@Zlength Int) (dl)) = 100005)) (PreH21 : (BfsInit n goods c Q dl v)) ,
  (BfsInit n goods c (Q ++ (v :: (@List.nil Int))) ((@replace_Znth Int) (v) ((0 : Int)) (dl)) (v + 1))

noncomputable def bfs_type_entail_wit_4_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (c : Int) (dl : (List Int)) (Q : (List Int)) (v : Int) (qh : Int) (qt : Int) ,
forall (PreH1 : ((Znth (v - 1) goods (0 : Int)) = c)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Int) (goods)))) (PreH10 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst)) (PreH12 : (NxtRange m nx)) (PreH13 : (ArcToRange n m tlst)) (PreH14 : (1 <= v)) (PreH15 : (v <= (n + 1))) (PreH16 : (qh = (0 : Int))) (PreH17 : ((0 : Int) <= qt)) (PreH18 : (qt = ((@Zlength Int) (Q)))) (PreH19 : (qt <= (v - 1))) (PreH20 : (((@Zlength Int) (dl)) = 100005)) (PreH21 : (BfsInit n goods c Q dl v)) ,
  (((@Zlength Int) (((@replace_Znth Int) (v) ((0 : Int)) (dl)))) = 100005)

noncomputable def bfs_type_entail_wit_4_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (c : Int) (dl : (List Int)) (Q : (List Int)) (v : Int) (qh : Int) (qt : Int) ,
forall (PreH1 : ((Znth (v - 1) goods (0 : Int)) = c)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Int) (goods)))) (PreH10 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst)) (PreH12 : (NxtRange m nx)) (PreH13 : (ArcToRange n m tlst)) (PreH14 : (1 <= v)) (PreH15 : (v <= (n + 1))) (PreH16 : (qh = (0 : Int))) (PreH17 : ((0 : Int) <= qt)) (PreH18 : (qt = ((@Zlength Int) (Q)))) (PreH19 : (qt <= (v - 1))) (PreH20 : (((@Zlength Int) (dl)) = 100005)) (PreH21 : (BfsInit n goods c Q dl v)) ,
  ((qt + 1) = ((@Zlength Int) ((Q ++ (v :: (@List.nil Int))))))

noncomputable def bfs_type_entail_wit_4_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (a : Int) (c : Int) (dist : Int) (dl : (List Int)) (Q : (List Int)) (v : Int) (qh : Int) (qt : Int) ,
forall (PreH1 : ((Znth (v - 1) goods (0 : Int)) ≠ c)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Int) (goods)))) (PreH10 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst)) (PreH12 : (NxtRange m nx)) (PreH13 : (ArcToRange n m tlst)) (PreH14 : (1 <= v)) (PreH15 : (v <= (n + 1))) (PreH16 : (qh = (0 : Int))) (PreH17 : ((0 : Int) <= qt)) (PreH18 : (qt = ((@Zlength Int) (Q)))) (PreH19 : (qt <= (v - 1))) (PreH20 : (((@Zlength Int) (dl)) = 100005)) (PreH21 : (BfsInit n goods c Q dl v)) ,
  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.seg ( &( "queue_" ) ) (0 : Int) qt Q)
  ** (intArray.undef_seg ( &( "queue_" ) ) qt n)
  ** (intArray.full dist 100005 dl)
|--
  EX dl_2 : (List Int), EX Q_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= c) ” &&
  “ (c <= 100) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (edges))) ” &&
  “ (AdjBuild n m edges hd nx tlst) ” &&
  “ (NxtRange m nx) ” &&
  “ (ArcToRange n m tlst) ” &&
  “ (1 <= (v + 1)) ” &&
  “ ((v + 1) <= (n + 1)) ” &&
  “ (qh = (0 : Int)) ” &&
  “ ((0 : Int) <= qt) ” &&
  “ (qt = ((@Zlength Int) (Q_2))) ” &&
  “ (qt <= ((v + 1) - 1)) ” &&
  “ (((@Zlength Int) (dl_2)) = 100005) ” &&
  “ (BfsInit n goods c Q_2 dl_2 (v + 1)) ”
  &&  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.seg ( &( "queue_" ) ) (0 : Int) qt Q_2)
  ** (intArray.undef_seg ( &( "queue_" ) ) qt n)
  ** (intArray.full dist 100005 dl_2)
) ∨
(
forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (c : Int) (dl : (List Int)) (Q : (List Int)) (v : Int) (qh : Int) (qt : Int) ,
forall (PreH1 : ((Znth (v - 1) goods (0 : Int)) ≠ c)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Int) (goods)))) (PreH10 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst)) (PreH12 : (NxtRange m nx)) (PreH13 : (ArcToRange n m tlst)) (PreH14 : (1 <= v)) (PreH15 : (v <= (n + 1))) (PreH16 : (qh = (0 : Int))) (PreH17 : ((0 : Int) <= qt)) (PreH18 : (qt = ((@Zlength Int) (Q)))) (PreH19 : (qt <= (v - 1))) (PreH20 : (((@Zlength Int) (dl)) = 100005)) (PreH21 : (BfsInit n goods c Q dl v)) ,
  TT && emp 
|--
  “ (BfsInit n goods c Q dl (v + 1)) ”
  &&  emp
)

noncomputable def bfs_type_entail_wit_4_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (c : Int) (dl : (List Int)) (Q : (List Int)) (v : Int) (qh : Int) (qt : Int) ,
forall (PreH1 : ((Znth (v - 1) goods (0 : Int)) ≠ c)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Int) (goods)))) (PreH10 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst)) (PreH12 : (NxtRange m nx)) (PreH13 : (ArcToRange n m tlst)) (PreH14 : (1 <= v)) (PreH15 : (v <= (n + 1))) (PreH16 : (qh = (0 : Int))) (PreH17 : ((0 : Int) <= qt)) (PreH18 : (qt = ((@Zlength Int) (Q)))) (PreH19 : (qt <= (v - 1))) (PreH20 : (((@Zlength Int) (dl)) = 100005)) (PreH21 : (BfsInit n goods c Q dl v)) ,
  (BfsInit n goods c Q dl (v + 1))

noncomputable def bfs_type_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (a : Int) (c : Int) (dist : Int) (dl : (List Int)) (Q : (List Int)) (v : Int) (qh : Int) (qt : Int) ,
forall (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Int) (goods)))) (PreH9 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst)) (PreH11 : (NxtRange m nx)) (PreH12 : (ArcToRange n m tlst)) (PreH13 : (1 <= v)) (PreH14 : (v <= (n + 1))) (PreH15 : (qh = (0 : Int))) (PreH16 : ((0 : Int) <= qt)) (PreH17 : (qt = ((@Zlength Int) (Q)))) (PreH18 : (qt <= (v - 1))) (PreH19 : (((@Zlength Int) (dl)) = 100005)) (PreH20 : (BfsInit n goods c Q dl v)) ,
  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.seg ( &( "queue_" ) ) (0 : Int) qt Q)
  ** (intArray.undef_seg ( &( "queue_" ) ) qt n)
  ** (intArray.full dist 100005 dl)
|--
  EX dl_2 : (List Int), EX Q_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= c) ” &&
  “ (c <= 100) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (edges))) ” &&
  “ (AdjBuild n m edges hd nx tlst) ” &&
  “ (NxtRange m nx) ” &&
  “ (ArcToRange n m tlst) ” &&
  “ ((0 : Int) <= qh) ” &&
  “ (qh <= qt) ” &&
  “ (qt = ((@Zlength Int) (Q_2))) ” &&
  “ (qt <= n) ” &&
  “ (((@Zlength Int) (dl_2)) = 100005) ” &&
  “ (BfsCore n edges goods c Q_2 dl_2) ” &&
  “ (BfsExpanded n edges Q_2 dl_2 qh) ” &&
  “ ((qh < qt) -> (BfsBounded Q_2 dl_2 (((@Znth Int) (((@Znth Int) (qh) (Q_2) ((0 : Int)))) (dl_2) ((0 : Int))) + 1))) ”
  &&  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.seg ( &( "queue_" ) ) (0 : Int) qt Q_2)
  ** (intArray.undef_seg ( &( "queue_" ) ) qt n)
  ** (intArray.full dist 100005 dl_2)
) ∨
(
forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (c : Int) (dl : (List Int)) (Q : (List Int)) (v : Int) (qh : Int) (qt : Int) ,
forall (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Int) (goods)))) (PreH9 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst)) (PreH11 : (NxtRange m nx)) (PreH12 : (ArcToRange n m tlst)) (PreH13 : (1 <= v)) (PreH14 : (v <= (n + 1))) (PreH15 : (qh = (0 : Int))) (PreH16 : ((0 : Int) <= qt)) (PreH17 : (qt = ((@Zlength Int) (Q)))) (PreH18 : (qt <= (v - 1))) (PreH19 : (((@Zlength Int) (dl)) = 100005)) (PreH20 : (BfsInit n goods c Q dl v)) ,
  TT && emp 
|--
  “ (((0 : Int) < qt) -> (BfsBounded Q dl (((@Znth Int) (((@Znth Int) ((0 : Int)) (Q) ((0 : Int)))) (dl) ((0 : Int))) + 1))) ” &&
  “ (BfsExpanded n edges Q dl (0 : Int)) ” &&
  “ (BfsCore n edges goods c Q dl) ”
  &&  emp
)

noncomputable def bfs_type_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (c : Int) (dl : (List Int)) (Q : (List Int)) (v : Int) (qh : Int) (qt : Int) ,
forall (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Int) (goods)))) (PreH9 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst)) (PreH11 : (NxtRange m nx)) (PreH12 : (ArcToRange n m tlst)) (PreH13 : (1 <= v)) (PreH14 : (v <= (n + 1))) (PreH15 : (qh = (0 : Int))) (PreH16 : ((0 : Int) <= qt)) (PreH17 : (qt = ((@Zlength Int) (Q)))) (PreH18 : (qt <= (v - 1))) (PreH19 : (((@Zlength Int) (dl)) = 100005)) (PreH20 : (BfsInit n goods c Q dl v)) ,
  (((0 : Int) < qt) -> (BfsBounded Q dl (((@Znth Int) (((@Znth Int) ((0 : Int)) (Q) ((0 : Int)))) (dl) ((0 : Int))) + 1)))

noncomputable def bfs_type_entail_wit_5_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (c : Int) (dl : (List Int)) (Q : (List Int)) (v : Int) (qh : Int) (qt : Int) ,
forall (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Int) (goods)))) (PreH9 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst)) (PreH11 : (NxtRange m nx)) (PreH12 : (ArcToRange n m tlst)) (PreH13 : (1 <= v)) (PreH14 : (v <= (n + 1))) (PreH15 : (qh = (0 : Int))) (PreH16 : ((0 : Int) <= qt)) (PreH17 : (qt = ((@Zlength Int) (Q)))) (PreH18 : (qt <= (v - 1))) (PreH19 : (((@Zlength Int) (dl)) = 100005)) (PreH20 : (BfsInit n goods c Q dl v)) ,
  (BfsExpanded n edges Q dl (0 : Int))

noncomputable def bfs_type_entail_wit_5_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (c : Int) (dl : (List Int)) (Q : (List Int)) (v : Int) (qh : Int) (qt : Int) ,
forall (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Int) (goods)))) (PreH9 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst)) (PreH11 : (NxtRange m nx)) (PreH12 : (ArcToRange n m tlst)) (PreH13 : (1 <= v)) (PreH14 : (v <= (n + 1))) (PreH15 : (qh = (0 : Int))) (PreH16 : ((0 : Int) <= qt)) (PreH17 : (qt = ((@Zlength Int) (Q)))) (PreH18 : (qt <= (v - 1))) (PreH19 : (((@Zlength Int) (dl)) = 100005)) (PreH20 : (BfsInit n goods c Q dl v)) ,
  (BfsCore n edges goods c Q dl)

noncomputable def bfs_type_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (a : Int) (c : Int) (dist : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) ,
forall (PreH1 : (qh < qt)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Int) (goods)))) (PreH9 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst)) (PreH11 : (NxtRange m nx)) (PreH12 : (ArcToRange n m tlst)) (PreH13 : ((0 : Int) <= qh)) (PreH14 : (qh <= qt)) (PreH15 : (qt = ((@Zlength Int) (Q)))) (PreH16 : (qt <= n)) (PreH17 : (((@Zlength Int) (dl)) = 100005)) (PreH18 : (BfsCore n edges goods c Q dl)) (PreH19 : (BfsExpanded n edges Q dl qh)) (PreH20 : ((qh < qt) -> (BfsBounded Q dl (((@Znth Int) (((@Znth Int) (qh) (Q) ((0 : Int)))) (dl) ((0 : Int))) + 1)))) ,
  (intArray.seg ( &( "queue_" ) ) (0 : Int) qt Q)
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_seg ( &( "queue_" ) ) qt n)
  ** (intArray.full dist 100005 dl)
|--
  EX dl_2 : (List Int), EX Q_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= c) ” &&
  “ (c <= 100) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (edges))) ” &&
  “ (AdjBuild n m edges hd nx tlst) ” &&
  “ (NxtRange m nx) ” &&
  “ (ArcToRange n m tlst) ” &&
  “ (1 <= (qh + 1)) ” &&
  “ ((qh + 1) <= qt) ” &&
  “ (qt = ((@Zlength Int) (Q_2))) ” &&
  “ (qt <= n) ” &&
  “ ((Znth (qh - (0 : Int)) Q (0 : Int)) = ((@Znth Int) (((qh + 1) - 1)) (Q_2) ((0 : Int)))) ” &&
  “ (1 <= (Znth (qh - (0 : Int)) Q (0 : Int))) ” &&
  “ ((Znth (qh - (0 : Int)) Q (0 : Int)) <= n) ” &&
  “ ((0 : Int) <= ((@Znth Int) ((Znth (qh - (0 : Int)) Q (0 : Int))) (dl_2) ((0 : Int)))) ” &&
  “ (((@Znth Int) ((Znth (qh - (0 : Int)) Q (0 : Int))) (dl_2) ((0 : Int))) <= (n - 1)) ” &&
  “ (((@Zlength Int) (dl_2)) = 100005) ” &&
  “ (BfsCore n edges goods c Q_2 dl_2) ” &&
  “ (BfsExpanded n edges Q_2 dl_2 ((qh + 1) - 1)) ” &&
  “ (BfsBounded Q_2 dl_2 (((@Znth Int) ((Znth (qh - (0 : Int)) Q (0 : Int))) (dl_2) ((0 : Int))) + 1)) ”
  &&  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.seg ( &( "queue_" ) ) (0 : Int) qt Q_2)
  ** (intArray.undef_seg ( &( "queue_" ) ) qt n)
  ** (intArray.full dist 100005 dl_2)
) ∨
(
forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (c : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) ,
forall (PreH1 : (qh < qt)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Int) (goods)))) (PreH9 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst)) (PreH11 : (NxtRange m nx)) (PreH12 : (ArcToRange n m tlst)) (PreH13 : ((0 : Int) <= qh)) (PreH14 : (qh <= qt)) (PreH15 : (qt = ((@Zlength Int) (Q)))) (PreH16 : (qt <= n)) (PreH17 : (((@Zlength Int) (dl)) = 100005)) (PreH18 : (BfsCore n edges goods c Q dl)) (PreH19 : (BfsExpanded n edges Q dl qh)) (PreH20 : ((qh < qt) -> (BfsBounded Q dl (((@Znth Int) (((@Znth Int) (qh) (Q) ((0 : Int)))) (dl) ((0 : Int))) + 1)))) ,
  TT && emp 
|--
  “ (BfsBounded Q dl (((@Znth Int) ((Znth (qh - (0 : Int)) Q (0 : Int))) (dl) ((0 : Int))) + 1)) ” &&
  “ (BfsExpanded n edges Q dl ((qh + 1) - 1)) ” &&
  “ (((@Znth Int) ((Znth (qh - (0 : Int)) Q (0 : Int))) (dl) ((0 : Int))) <= (n - 1)) ” &&
  “ ((0 : Int) <= ((@Znth Int) ((Znth (qh - (0 : Int)) Q (0 : Int))) (dl) ((0 : Int)))) ” &&
  “ ((Znth (qh - (0 : Int)) Q (0 : Int)) <= n) ” &&
  “ (1 <= (Znth (qh - (0 : Int)) Q (0 : Int))) ” &&
  “ ((Znth (qh - (0 : Int)) Q (0 : Int)) = ((@Znth Int) (((qh + 1) - 1)) (Q) ((0 : Int)))) ”
  &&  emp
)

noncomputable def bfs_type_entail_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (c : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) ,
forall (PreH1 : (qh < qt)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Int) (goods)))) (PreH9 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst)) (PreH11 : (NxtRange m nx)) (PreH12 : (ArcToRange n m tlst)) (PreH13 : ((0 : Int) <= qh)) (PreH14 : (qh <= qt)) (PreH15 : (qt = ((@Zlength Int) (Q)))) (PreH16 : (qt <= n)) (PreH17 : (((@Zlength Int) (dl)) = 100005)) (PreH18 : (BfsCore n edges goods c Q dl)) (PreH19 : (BfsExpanded n edges Q dl qh)) (PreH20 : ((qh < qt) -> (BfsBounded Q dl (((@Znth Int) (((@Znth Int) (qh) (Q) ((0 : Int)))) (dl) ((0 : Int))) + 1)))) ,
  (BfsBounded Q dl (((@Znth Int) ((Znth (qh - (0 : Int)) Q (0 : Int))) (dl) ((0 : Int))) + 1))

noncomputable def bfs_type_entail_wit_6_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (c : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) ,
forall (PreH1 : (qh < qt)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Int) (goods)))) (PreH9 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst)) (PreH11 : (NxtRange m nx)) (PreH12 : (ArcToRange n m tlst)) (PreH13 : ((0 : Int) <= qh)) (PreH14 : (qh <= qt)) (PreH15 : (qt = ((@Zlength Int) (Q)))) (PreH16 : (qt <= n)) (PreH17 : (((@Zlength Int) (dl)) = 100005)) (PreH18 : (BfsCore n edges goods c Q dl)) (PreH19 : (BfsExpanded n edges Q dl qh)) (PreH20 : ((qh < qt) -> (BfsBounded Q dl (((@Znth Int) (((@Znth Int) (qh) (Q) ((0 : Int)))) (dl) ((0 : Int))) + 1)))) ,
  (BfsExpanded n edges Q dl ((qh + 1) - 1))

noncomputable def bfs_type_entail_wit_6_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (c : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) ,
forall (PreH1 : (qh < qt)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Int) (goods)))) (PreH9 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst)) (PreH11 : (NxtRange m nx)) (PreH12 : (ArcToRange n m tlst)) (PreH13 : ((0 : Int) <= qh)) (PreH14 : (qh <= qt)) (PreH15 : (qt = ((@Zlength Int) (Q)))) (PreH16 : (qt <= n)) (PreH17 : (((@Zlength Int) (dl)) = 100005)) (PreH18 : (BfsCore n edges goods c Q dl)) (PreH19 : (BfsExpanded n edges Q dl qh)) (PreH20 : ((qh < qt) -> (BfsBounded Q dl (((@Znth Int) (((@Znth Int) (qh) (Q) ((0 : Int)))) (dl) ((0 : Int))) + 1)))) ,
  (((@Znth Int) ((Znth (qh - (0 : Int)) Q (0 : Int))) (dl) ((0 : Int))) <= (n - 1))

noncomputable def bfs_type_entail_wit_6_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (c : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) ,
forall (PreH1 : (qh < qt)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Int) (goods)))) (PreH9 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst)) (PreH11 : (NxtRange m nx)) (PreH12 : (ArcToRange n m tlst)) (PreH13 : ((0 : Int) <= qh)) (PreH14 : (qh <= qt)) (PreH15 : (qt = ((@Zlength Int) (Q)))) (PreH16 : (qt <= n)) (PreH17 : (((@Zlength Int) (dl)) = 100005)) (PreH18 : (BfsCore n edges goods c Q dl)) (PreH19 : (BfsExpanded n edges Q dl qh)) (PreH20 : ((qh < qt) -> (BfsBounded Q dl (((@Znth Int) (((@Znth Int) (qh) (Q) ((0 : Int)))) (dl) ((0 : Int))) + 1)))) ,
  ((0 : Int) <= ((@Znth Int) ((Znth (qh - (0 : Int)) Q (0 : Int))) (dl) ((0 : Int))))

noncomputable def bfs_type_entail_wit_6_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (c : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) ,
forall (PreH1 : (qh < qt)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Int) (goods)))) (PreH9 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst)) (PreH11 : (NxtRange m nx)) (PreH12 : (ArcToRange n m tlst)) (PreH13 : ((0 : Int) <= qh)) (PreH14 : (qh <= qt)) (PreH15 : (qt = ((@Zlength Int) (Q)))) (PreH16 : (qt <= n)) (PreH17 : (((@Zlength Int) (dl)) = 100005)) (PreH18 : (BfsCore n edges goods c Q dl)) (PreH19 : (BfsExpanded n edges Q dl qh)) (PreH20 : ((qh < qt) -> (BfsBounded Q dl (((@Znth Int) (((@Znth Int) (qh) (Q) ((0 : Int)))) (dl) ((0 : Int))) + 1)))) ,
  ((Znth (qh - (0 : Int)) Q (0 : Int)) <= n)

noncomputable def bfs_type_entail_wit_6_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (c : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) ,
forall (PreH1 : (qh < qt)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Int) (goods)))) (PreH9 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst)) (PreH11 : (NxtRange m nx)) (PreH12 : (ArcToRange n m tlst)) (PreH13 : ((0 : Int) <= qh)) (PreH14 : (qh <= qt)) (PreH15 : (qt = ((@Zlength Int) (Q)))) (PreH16 : (qt <= n)) (PreH17 : (((@Zlength Int) (dl)) = 100005)) (PreH18 : (BfsCore n edges goods c Q dl)) (PreH19 : (BfsExpanded n edges Q dl qh)) (PreH20 : ((qh < qt) -> (BfsBounded Q dl (((@Znth Int) (((@Znth Int) (qh) (Q) ((0 : Int)))) (dl) ((0 : Int))) + 1)))) ,
  (1 <= (Znth (qh - (0 : Int)) Q (0 : Int)))

noncomputable def bfs_type_entail_wit_6_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (c : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) ,
forall (PreH1 : (qh < qt)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Int) (goods)))) (PreH9 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst)) (PreH11 : (NxtRange m nx)) (PreH12 : (ArcToRange n m tlst)) (PreH13 : ((0 : Int) <= qh)) (PreH14 : (qh <= qt)) (PreH15 : (qt = ((@Zlength Int) (Q)))) (PreH16 : (qt <= n)) (PreH17 : (((@Zlength Int) (dl)) = 100005)) (PreH18 : (BfsCore n edges goods c Q dl)) (PreH19 : (BfsExpanded n edges Q dl qh)) (PreH20 : ((qh < qt) -> (BfsBounded Q dl (((@Znth Int) (((@Znth Int) (qh) (Q) ((0 : Int)))) (dl) ((0 : Int))) + 1)))) ,
  ((Znth (qh - (0 : Int)) Q (0 : Int)) = ((@Znth Int) (((qh + 1) - 1)) (Q) ((0 : Int))))

noncomputable def bfs_type_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (a : Int) (c : Int) (dist : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) (u : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 100000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 100)) (PreH7 : (n = ((@Zlength Int) (goods)))) (PreH8 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH9 : (AdjBuild n m edges hd nx tlst)) (PreH10 : (NxtRange m nx)) (PreH11 : (ArcToRange n m tlst)) (PreH12 : (1 <= qh)) (PreH13 : (qh <= qt)) (PreH14 : (qt = ((@Zlength Int) (Q)))) (PreH15 : (qt <= n)) (PreH16 : (u = ((@Znth Int) ((qh - 1)) (Q) ((0 : Int))))) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : ((0 : Int) <= ((@Znth Int) (u) (dl) ((0 : Int))))) (PreH20 : (((@Znth Int) (u) (dl) ((0 : Int))) <= (n - 1))) (PreH21 : (((@Zlength Int) (dl)) = 100005)) (PreH22 : (BfsCore n edges goods c Q dl)) (PreH23 : (BfsExpanded n edges Q dl (qh - 1))) (PreH24 : (BfsBounded Q dl (((@Znth Int) (u) (dl) ((0 : Int))) + 1))) ,
  (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.seg ( &( "queue_" ) ) (0 : Int) qt Q)
  ** (intArray.undef_seg ( &( "queue_" ) ) qt n)
  ** (intArray.full dist 100005 dl)
|--
  EX dl_2 : (List Int), EX Q_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= c) ” &&
  “ (c <= 100) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (edges))) ” &&
  “ (AdjBuild n m edges hd nx tlst) ” &&
  “ (NxtRange m nx) ” &&
  “ (ArcToRange n m tlst) ” &&
  “ (1 <= qh) ” &&
  “ (qh <= qt) ” &&
  “ (qt = ((@Zlength Int) (Q_2))) ” &&
  “ (qt <= n) ” &&
  “ (u = ((@Znth Int) ((qh - 1)) (Q_2) ((0 : Int)))) ” &&
  “ (1 <= u) ” &&
  “ (u <= n) ” &&
  “ ((0 : Int) <= ((@Znth Int) (u) (dl_2) ((0 : Int)))) ” &&
  “ (((@Znth Int) (u) (dl_2) ((0 : Int))) <= (n - 1)) ” &&
  “ ((-1) <= (Znth (u - 1) hd (0 : Int))) ” &&
  “ ((Znth (u - 1) hd (0 : Int)) < (2 * m)) ” &&
  “ (((@Zlength Int) (dl_2)) = 100005) ” &&
  “ (((Znth (u - 1) hd (0 : Int)) ≠ (-1)) -> ((1 <= ((@Znth Int) ((Znth (u - 1) hd (0 : Int))) (tlst) ((0 : Int)))) ∧ (((@Znth Int) ((Znth (u - 1) hd (0 : Int))) (tlst) ((0 : Int))) <= n))) ” &&
  “ ((((Znth (u - 1) hd (0 : Int)) ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) ((Znth (u - 1) hd (0 : Int))) (tlst) ((0 : Int)))) (dl_2) ((0 : Int))) < (0 : Int))) -> (qt < n)) ” &&
  “ (BfsCore n edges goods c Q_2 dl_2) ” &&
  “ (BfsExpanded n edges Q_2 dl_2 (qh - 1)) ” &&
  “ (BfsBounded Q_2 dl_2 (((@Znth Int) (u) (dl_2) ((0 : Int))) + 1)) ” &&
  “ (BfsScan m edges nx tlst Q_2 dl_2 u (Znth (u - 1) hd (0 : Int))) ”
  &&  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.seg ( &( "queue_" ) ) (0 : Int) qt Q_2)
  ** (intArray.undef_seg ( &( "queue_" ) ) qt n)
  ** (intArray.full dist 100005 dl_2)
) ∨
(
forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (c : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) (u : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 100000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 100)) (PreH7 : (n = ((@Zlength Int) (goods)))) (PreH8 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH9 : (AdjBuild n m edges hd nx tlst)) (PreH10 : (NxtRange m nx)) (PreH11 : (ArcToRange n m tlst)) (PreH12 : (1 <= qh)) (PreH13 : (qh <= qt)) (PreH14 : (qt = ((@Zlength Int) (Q)))) (PreH15 : (qt <= n)) (PreH16 : (u = ((@Znth Int) ((qh - 1)) (Q) ((0 : Int))))) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : ((0 : Int) <= ((@Znth Int) (u) (dl) ((0 : Int))))) (PreH20 : (((@Znth Int) (u) (dl) ((0 : Int))) <= (n - 1))) (PreH21 : (((@Zlength Int) (dl)) = 100005)) (PreH22 : (BfsCore n edges goods c Q dl)) (PreH23 : (BfsExpanded n edges Q dl (qh - 1))) (PreH24 : (BfsBounded Q dl (((@Znth Int) (u) (dl) ((0 : Int))) + 1))) ,
  TT && emp 
|--
  “ (BfsScan m edges nx tlst Q dl u (Znth (u - 1) hd (0 : Int))) ” &&
  “ ((((Znth (u - 1) hd (0 : Int)) ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) ((Znth (u - 1) hd (0 : Int))) (tlst) ((0 : Int)))) (dl) ((0 : Int))) < (0 : Int))) -> (qt < n)) ” &&
  “ (((Znth (u - 1) hd (0 : Int)) ≠ (-1)) -> ((1 <= ((@Znth Int) ((Znth (u - 1) hd (0 : Int))) (tlst) ((0 : Int)))) ∧ (((@Znth Int) ((Znth (u - 1) hd (0 : Int))) (tlst) ((0 : Int))) <= n))) ” &&
  “ ((Znth (u - 1) hd (0 : Int)) < (2 * m)) ” &&
  “ ((-1) <= (Znth (u - 1) hd (0 : Int))) ”
  &&  emp
)

noncomputable def bfs_type_entail_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (c : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) (u : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 100000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 100)) (PreH7 : (n = ((@Zlength Int) (goods)))) (PreH8 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH9 : (AdjBuild n m edges hd nx tlst)) (PreH10 : (NxtRange m nx)) (PreH11 : (ArcToRange n m tlst)) (PreH12 : (1 <= qh)) (PreH13 : (qh <= qt)) (PreH14 : (qt = ((@Zlength Int) (Q)))) (PreH15 : (qt <= n)) (PreH16 : (u = ((@Znth Int) ((qh - 1)) (Q) ((0 : Int))))) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : ((0 : Int) <= ((@Znth Int) (u) (dl) ((0 : Int))))) (PreH20 : (((@Znth Int) (u) (dl) ((0 : Int))) <= (n - 1))) (PreH21 : (((@Zlength Int) (dl)) = 100005)) (PreH22 : (BfsCore n edges goods c Q dl)) (PreH23 : (BfsExpanded n edges Q dl (qh - 1))) (PreH24 : (BfsBounded Q dl (((@Znth Int) (u) (dl) ((0 : Int))) + 1))) ,
  (BfsScan m edges nx tlst Q dl u (Znth (u - 1) hd (0 : Int)))

noncomputable def bfs_type_entail_wit_7_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (c : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) (u : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 100000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 100)) (PreH7 : (n = ((@Zlength Int) (goods)))) (PreH8 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH9 : (AdjBuild n m edges hd nx tlst)) (PreH10 : (NxtRange m nx)) (PreH11 : (ArcToRange n m tlst)) (PreH12 : (1 <= qh)) (PreH13 : (qh <= qt)) (PreH14 : (qt = ((@Zlength Int) (Q)))) (PreH15 : (qt <= n)) (PreH16 : (u = ((@Znth Int) ((qh - 1)) (Q) ((0 : Int))))) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : ((0 : Int) <= ((@Znth Int) (u) (dl) ((0 : Int))))) (PreH20 : (((@Znth Int) (u) (dl) ((0 : Int))) <= (n - 1))) (PreH21 : (((@Zlength Int) (dl)) = 100005)) (PreH22 : (BfsCore n edges goods c Q dl)) (PreH23 : (BfsExpanded n edges Q dl (qh - 1))) (PreH24 : (BfsBounded Q dl (((@Znth Int) (u) (dl) ((0 : Int))) + 1))) ,
  ((((Znth (u - 1) hd (0 : Int)) ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) ((Znth (u - 1) hd (0 : Int))) (tlst) ((0 : Int)))) (dl) ((0 : Int))) < (0 : Int))) -> (qt < n))

noncomputable def bfs_type_entail_wit_7_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (c : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) (u : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 100000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 100)) (PreH7 : (n = ((@Zlength Int) (goods)))) (PreH8 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH9 : (AdjBuild n m edges hd nx tlst)) (PreH10 : (NxtRange m nx)) (PreH11 : (ArcToRange n m tlst)) (PreH12 : (1 <= qh)) (PreH13 : (qh <= qt)) (PreH14 : (qt = ((@Zlength Int) (Q)))) (PreH15 : (qt <= n)) (PreH16 : (u = ((@Znth Int) ((qh - 1)) (Q) ((0 : Int))))) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : ((0 : Int) <= ((@Znth Int) (u) (dl) ((0 : Int))))) (PreH20 : (((@Znth Int) (u) (dl) ((0 : Int))) <= (n - 1))) (PreH21 : (((@Zlength Int) (dl)) = 100005)) (PreH22 : (BfsCore n edges goods c Q dl)) (PreH23 : (BfsExpanded n edges Q dl (qh - 1))) (PreH24 : (BfsBounded Q dl (((@Znth Int) (u) (dl) ((0 : Int))) + 1))) ,
  (((Znth (u - 1) hd (0 : Int)) ≠ (-1)) -> ((1 <= ((@Znth Int) ((Znth (u - 1) hd (0 : Int))) (tlst) ((0 : Int)))) ∧ (((@Znth Int) ((Znth (u - 1) hd (0 : Int))) (tlst) ((0 : Int))) <= n)))

noncomputable def bfs_type_entail_wit_7_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (c : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) (u : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 100000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 100)) (PreH7 : (n = ((@Zlength Int) (goods)))) (PreH8 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH9 : (AdjBuild n m edges hd nx tlst)) (PreH10 : (NxtRange m nx)) (PreH11 : (ArcToRange n m tlst)) (PreH12 : (1 <= qh)) (PreH13 : (qh <= qt)) (PreH14 : (qt = ((@Zlength Int) (Q)))) (PreH15 : (qt <= n)) (PreH16 : (u = ((@Znth Int) ((qh - 1)) (Q) ((0 : Int))))) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : ((0 : Int) <= ((@Znth Int) (u) (dl) ((0 : Int))))) (PreH20 : (((@Znth Int) (u) (dl) ((0 : Int))) <= (n - 1))) (PreH21 : (((@Zlength Int) (dl)) = 100005)) (PreH22 : (BfsCore n edges goods c Q dl)) (PreH23 : (BfsExpanded n edges Q dl (qh - 1))) (PreH24 : (BfsBounded Q dl (((@Znth Int) (u) (dl) ((0 : Int))) + 1))) ,
  ((Znth (u - 1) hd (0 : Int)) < (2 * m))

noncomputable def bfs_type_entail_wit_7_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (c : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) (u : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 100000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 100)) (PreH7 : (n = ((@Zlength Int) (goods)))) (PreH8 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH9 : (AdjBuild n m edges hd nx tlst)) (PreH10 : (NxtRange m nx)) (PreH11 : (ArcToRange n m tlst)) (PreH12 : (1 <= qh)) (PreH13 : (qh <= qt)) (PreH14 : (qt = ((@Zlength Int) (Q)))) (PreH15 : (qt <= n)) (PreH16 : (u = ((@Znth Int) ((qh - 1)) (Q) ((0 : Int))))) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : ((0 : Int) <= ((@Znth Int) (u) (dl) ((0 : Int))))) (PreH20 : (((@Znth Int) (u) (dl) ((0 : Int))) <= (n - 1))) (PreH21 : (((@Zlength Int) (dl)) = 100005)) (PreH22 : (BfsCore n edges goods c Q dl)) (PreH23 : (BfsExpanded n edges Q dl (qh - 1))) (PreH24 : (BfsBounded Q dl (((@Znth Int) (u) (dl) ((0 : Int))) + 1))) ,
  ((-1) <= (Znth (u - 1) hd (0 : Int)))

noncomputable def bfs_type_entail_wit_8_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (a : Int) (c : Int) (dist : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) (u : Int) (e : Int) ,
forall (PreH1 : ((Znth (Znth e tlst (0 : Int)) dl (0 : Int)) < (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Int) (goods)))) (PreH10 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst)) (PreH12 : (NxtRange m nx)) (PreH13 : (ArcToRange n m tlst)) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Int) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Int) ((qh - 1)) (Q) ((0 : Int))))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : ((0 : Int) <= ((@Znth Int) (u) (dl) ((0 : Int))))) (PreH22 : (((@Znth Int) (u) (dl) ((0 : Int))) <= (n - 1))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m))) (PreH25 : (((@Zlength Int) (dl)) = 100005)) (PreH26 : ((e ≠ (-1)) -> ((1 <= ((@Znth Int) (e) (tlst) ((0 : Int)))) ∧ (((@Znth Int) (e) (tlst) ((0 : Int))) <= n)))) (PreH27 : (((e ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) (e) (tlst) ((0 : Int)))) (dl) ((0 : Int))) < (0 : Int))) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl)) (PreH29 : (BfsExpanded n edges Q dl (qh - 1))) (PreH30 : (BfsBounded Q dl (((@Znth Int) (u) (dl) ((0 : Int))) + 1))) (PreH31 : (BfsScan m edges nx tlst Q dl u e)) ,
  (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.seg ( &( "queue_" ) ) (0 : Int) (qt + 1) (Q ++ ((Znth e tlst (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "queue_" ) ) (qt + 1) n)
  ** (intArray.full dist 100005 ((@replace_Znth Int) ((Znth e tlst (0 : Int))) (((Znth u dl (0 : Int)) + 1)) (dl)))
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
|--
  EX dl_2 : (List Int), EX Q_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= c) ” &&
  “ (c <= 100) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (edges))) ” &&
  “ (AdjBuild n m edges hd nx tlst) ” &&
  “ (NxtRange m nx) ” &&
  “ (ArcToRange n m tlst) ” &&
  “ (1 <= qh) ” &&
  “ (qh <= (qt + 1)) ” &&
  “ ((qt + 1) = ((@Zlength Int) (Q_2))) ” &&
  “ ((qt + 1) <= n) ” &&
  “ (u = ((@Znth Int) ((qh - 1)) (Q_2) ((0 : Int)))) ” &&
  “ (1 <= u) ” &&
  “ (u <= n) ” &&
  “ ((0 : Int) <= ((@Znth Int) (u) (dl_2) ((0 : Int)))) ” &&
  “ (((@Znth Int) (u) (dl_2) ((0 : Int))) <= (n - 1)) ” &&
  “ ((-1) <= (Znth e nx (0 : Int))) ” &&
  “ ((Znth e nx (0 : Int)) < (2 * m)) ” &&
  “ (((@Zlength Int) (dl_2)) = 100005) ” &&
  “ (((Znth e nx (0 : Int)) ≠ (-1)) -> ((1 <= ((@Znth Int) ((Znth e nx (0 : Int))) (tlst) ((0 : Int)))) ∧ (((@Znth Int) ((Znth e nx (0 : Int))) (tlst) ((0 : Int))) <= n))) ” &&
  “ ((((Znth e nx (0 : Int)) ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) ((Znth e nx (0 : Int))) (tlst) ((0 : Int)))) (dl_2) ((0 : Int))) < (0 : Int))) -> ((qt + 1) < n)) ” &&
  “ (BfsCore n edges goods c Q_2 dl_2) ” &&
  “ (BfsExpanded n edges Q_2 dl_2 (qh - 1)) ” &&
  “ (BfsBounded Q_2 dl_2 (((@Znth Int) (u) (dl_2) ((0 : Int))) + 1)) ” &&
  “ (BfsScan m edges nx tlst Q_2 dl_2 u (Znth e nx (0 : Int))) ”
  &&  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.seg ( &( "queue_" ) ) (0 : Int) (qt + 1) Q_2)
  ** (intArray.undef_seg ( &( "queue_" ) ) (qt + 1) n)
  ** (intArray.full dist 100005 dl_2)
) ∨
(
forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (c : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) (u : Int) (e : Int) ,
forall (PreH1 : ((Znth (Znth e tlst (0 : Int)) dl (0 : Int)) < (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Int) (goods)))) (PreH10 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst)) (PreH12 : (NxtRange m nx)) (PreH13 : (ArcToRange n m tlst)) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Int) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Int) ((qh - 1)) (Q) ((0 : Int))))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : ((0 : Int) <= ((@Znth Int) (u) (dl) ((0 : Int))))) (PreH22 : (((@Znth Int) (u) (dl) ((0 : Int))) <= (n - 1))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m))) (PreH25 : (((@Zlength Int) (dl)) = 100005)) (PreH26 : ((e ≠ (-1)) -> ((1 <= ((@Znth Int) (e) (tlst) ((0 : Int)))) ∧ (((@Znth Int) (e) (tlst) ((0 : Int))) <= n)))) (PreH27 : (((e ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) (e) (tlst) ((0 : Int)))) (dl) ((0 : Int))) < (0 : Int))) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl)) (PreH29 : (BfsExpanded n edges Q dl (qh - 1))) (PreH30 : (BfsBounded Q dl (((@Znth Int) (u) (dl) ((0 : Int))) + 1))) (PreH31 : (BfsScan m edges nx tlst Q dl u e)) ,
  TT && emp 
|--
  “ (BfsScan m edges nx tlst (Q ++ ((Znth e tlst (0 : Int)) :: (@List.nil Int))) ((@replace_Znth Int) ((Znth e tlst (0 : Int))) (((Znth u dl (0 : Int)) + 1)) (dl)) u (Znth e nx (0 : Int))) ” &&
  “ (BfsBounded (Q ++ ((Znth e tlst (0 : Int)) :: (@List.nil Int))) ((@replace_Znth Int) ((Znth e tlst (0 : Int))) (((Znth u dl (0 : Int)) + 1)) (dl)) (((@Znth Int) (u) (((@replace_Znth Int) ((Znth e tlst (0 : Int))) (((Znth u dl (0 : Int)) + 1)) (dl))) ((0 : Int))) + 1)) ” &&
  “ (BfsExpanded n edges (Q ++ ((Znth e tlst (0 : Int)) :: (@List.nil Int))) ((@replace_Znth Int) ((Znth e tlst (0 : Int))) (((Znth u dl (0 : Int)) + 1)) (dl)) (qh - 1)) ” &&
  “ (BfsCore n edges goods c (Q ++ ((Znth e tlst (0 : Int)) :: (@List.nil Int))) ((@replace_Znth Int) ((Znth e tlst (0 : Int))) (((Znth u dl (0 : Int)) + 1)) (dl))) ” &&
  “ ((((Znth e nx (0 : Int)) ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) ((Znth e nx (0 : Int))) (tlst) ((0 : Int)))) (((@replace_Znth Int) ((Znth e tlst (0 : Int))) (((Znth u dl (0 : Int)) + 1)) (dl))) ((0 : Int))) < (0 : Int))) -> ((qt + 1) < n)) ” &&
  “ (((Znth e nx (0 : Int)) ≠ (-1)) -> ((1 <= ((@Znth Int) ((Znth e nx (0 : Int))) (tlst) ((0 : Int)))) ∧ (((@Znth Int) ((Znth e nx (0 : Int))) (tlst) ((0 : Int))) <= n))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) ((Znth e tlst (0 : Int))) (((Znth u dl (0 : Int)) + 1)) (dl)))) = 100005) ” &&
  “ ((Znth e nx (0 : Int)) < (2 * m)) ” &&
  “ ((-1) <= (Znth e nx (0 : Int))) ” &&
  “ (((@Znth Int) (u) (((@replace_Znth Int) ((Znth e tlst (0 : Int))) (((Znth u dl (0 : Int)) + 1)) (dl))) ((0 : Int))) <= (n - 1)) ” &&
  “ ((0 : Int) <= ((@Znth Int) (u) (((@replace_Znth Int) ((Znth e tlst (0 : Int))) (((Znth u dl (0 : Int)) + 1)) (dl))) ((0 : Int)))) ” &&
  “ (u = ((@Znth Int) ((qh - 1)) ((Q ++ ((Znth e tlst (0 : Int)) :: (@List.nil Int)))) ((0 : Int)))) ” &&
  “ ((qt + 1) = ((@Zlength Int) ((Q ++ ((Znth e tlst (0 : Int)) :: (@List.nil Int)))))) ”
  &&  emp
)

noncomputable def bfs_type_entail_wit_8_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (c : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) (u : Int) (e : Int) ,
forall (PreH1 : ((Znth (Znth e tlst (0 : Int)) dl (0 : Int)) < (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Int) (goods)))) (PreH10 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst)) (PreH12 : (NxtRange m nx)) (PreH13 : (ArcToRange n m tlst)) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Int) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Int) ((qh - 1)) (Q) ((0 : Int))))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : ((0 : Int) <= ((@Znth Int) (u) (dl) ((0 : Int))))) (PreH22 : (((@Znth Int) (u) (dl) ((0 : Int))) <= (n - 1))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m))) (PreH25 : (((@Zlength Int) (dl)) = 100005)) (PreH26 : ((e ≠ (-1)) -> ((1 <= ((@Znth Int) (e) (tlst) ((0 : Int)))) ∧ (((@Znth Int) (e) (tlst) ((0 : Int))) <= n)))) (PreH27 : (((e ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) (e) (tlst) ((0 : Int)))) (dl) ((0 : Int))) < (0 : Int))) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl)) (PreH29 : (BfsExpanded n edges Q dl (qh - 1))) (PreH30 : (BfsBounded Q dl (((@Znth Int) (u) (dl) ((0 : Int))) + 1))) (PreH31 : (BfsScan m edges nx tlst Q dl u e)) ,
  (BfsScan m edges nx tlst (Q ++ ((Znth e tlst (0 : Int)) :: (@List.nil Int))) ((@replace_Znth Int) ((Znth e tlst (0 : Int))) (((Znth u dl (0 : Int)) + 1)) (dl)) u (Znth e nx (0 : Int)))

noncomputable def bfs_type_entail_wit_8_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (c : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) (u : Int) (e : Int) ,
forall (PreH1 : ((Znth (Znth e tlst (0 : Int)) dl (0 : Int)) < (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Int) (goods)))) (PreH10 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst)) (PreH12 : (NxtRange m nx)) (PreH13 : (ArcToRange n m tlst)) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Int) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Int) ((qh - 1)) (Q) ((0 : Int))))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : ((0 : Int) <= ((@Znth Int) (u) (dl) ((0 : Int))))) (PreH22 : (((@Znth Int) (u) (dl) ((0 : Int))) <= (n - 1))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m))) (PreH25 : (((@Zlength Int) (dl)) = 100005)) (PreH26 : ((e ≠ (-1)) -> ((1 <= ((@Znth Int) (e) (tlst) ((0 : Int)))) ∧ (((@Znth Int) (e) (tlst) ((0 : Int))) <= n)))) (PreH27 : (((e ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) (e) (tlst) ((0 : Int)))) (dl) ((0 : Int))) < (0 : Int))) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl)) (PreH29 : (BfsExpanded n edges Q dl (qh - 1))) (PreH30 : (BfsBounded Q dl (((@Znth Int) (u) (dl) ((0 : Int))) + 1))) (PreH31 : (BfsScan m edges nx tlst Q dl u e)) ,
  (BfsBounded (Q ++ ((Znth e tlst (0 : Int)) :: (@List.nil Int))) ((@replace_Znth Int) ((Znth e tlst (0 : Int))) (((Znth u dl (0 : Int)) + 1)) (dl)) (((@Znth Int) (u) (((@replace_Znth Int) ((Znth e tlst (0 : Int))) (((Znth u dl (0 : Int)) + 1)) (dl))) ((0 : Int))) + 1))

noncomputable def bfs_type_entail_wit_8_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (c : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) (u : Int) (e : Int) ,
forall (PreH1 : ((Znth (Znth e tlst (0 : Int)) dl (0 : Int)) < (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Int) (goods)))) (PreH10 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst)) (PreH12 : (NxtRange m nx)) (PreH13 : (ArcToRange n m tlst)) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Int) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Int) ((qh - 1)) (Q) ((0 : Int))))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : ((0 : Int) <= ((@Znth Int) (u) (dl) ((0 : Int))))) (PreH22 : (((@Znth Int) (u) (dl) ((0 : Int))) <= (n - 1))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m))) (PreH25 : (((@Zlength Int) (dl)) = 100005)) (PreH26 : ((e ≠ (-1)) -> ((1 <= ((@Znth Int) (e) (tlst) ((0 : Int)))) ∧ (((@Znth Int) (e) (tlst) ((0 : Int))) <= n)))) (PreH27 : (((e ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) (e) (tlst) ((0 : Int)))) (dl) ((0 : Int))) < (0 : Int))) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl)) (PreH29 : (BfsExpanded n edges Q dl (qh - 1))) (PreH30 : (BfsBounded Q dl (((@Znth Int) (u) (dl) ((0 : Int))) + 1))) (PreH31 : (BfsScan m edges nx tlst Q dl u e)) ,
  (BfsExpanded n edges (Q ++ ((Znth e tlst (0 : Int)) :: (@List.nil Int))) ((@replace_Znth Int) ((Znth e tlst (0 : Int))) (((Znth u dl (0 : Int)) + 1)) (dl)) (qh - 1))

noncomputable def bfs_type_entail_wit_8_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (c : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) (u : Int) (e : Int) ,
forall (PreH1 : ((Znth (Znth e tlst (0 : Int)) dl (0 : Int)) < (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Int) (goods)))) (PreH10 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst)) (PreH12 : (NxtRange m nx)) (PreH13 : (ArcToRange n m tlst)) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Int) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Int) ((qh - 1)) (Q) ((0 : Int))))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : ((0 : Int) <= ((@Znth Int) (u) (dl) ((0 : Int))))) (PreH22 : (((@Znth Int) (u) (dl) ((0 : Int))) <= (n - 1))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m))) (PreH25 : (((@Zlength Int) (dl)) = 100005)) (PreH26 : ((e ≠ (-1)) -> ((1 <= ((@Znth Int) (e) (tlst) ((0 : Int)))) ∧ (((@Znth Int) (e) (tlst) ((0 : Int))) <= n)))) (PreH27 : (((e ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) (e) (tlst) ((0 : Int)))) (dl) ((0 : Int))) < (0 : Int))) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl)) (PreH29 : (BfsExpanded n edges Q dl (qh - 1))) (PreH30 : (BfsBounded Q dl (((@Znth Int) (u) (dl) ((0 : Int))) + 1))) (PreH31 : (BfsScan m edges nx tlst Q dl u e)) ,
  (BfsCore n edges goods c (Q ++ ((Znth e tlst (0 : Int)) :: (@List.nil Int))) ((@replace_Znth Int) ((Znth e tlst (0 : Int))) (((Znth u dl (0 : Int)) + 1)) (dl)))

noncomputable def bfs_type_entail_wit_8_1_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (c : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) (u : Int) (e : Int) ,
forall (PreH1 : ((Znth (Znth e tlst (0 : Int)) dl (0 : Int)) < (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Int) (goods)))) (PreH10 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst)) (PreH12 : (NxtRange m nx)) (PreH13 : (ArcToRange n m tlst)) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Int) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Int) ((qh - 1)) (Q) ((0 : Int))))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : ((0 : Int) <= ((@Znth Int) (u) (dl) ((0 : Int))))) (PreH22 : (((@Znth Int) (u) (dl) ((0 : Int))) <= (n - 1))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m))) (PreH25 : (((@Zlength Int) (dl)) = 100005)) (PreH26 : ((e ≠ (-1)) -> ((1 <= ((@Znth Int) (e) (tlst) ((0 : Int)))) ∧ (((@Znth Int) (e) (tlst) ((0 : Int))) <= n)))) (PreH27 : (((e ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) (e) (tlst) ((0 : Int)))) (dl) ((0 : Int))) < (0 : Int))) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl)) (PreH29 : (BfsExpanded n edges Q dl (qh - 1))) (PreH30 : (BfsBounded Q dl (((@Znth Int) (u) (dl) ((0 : Int))) + 1))) (PreH31 : (BfsScan m edges nx tlst Q dl u e)) ,
  ((((Znth e nx (0 : Int)) ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) ((Znth e nx (0 : Int))) (tlst) ((0 : Int)))) (((@replace_Znth Int) ((Znth e tlst (0 : Int))) (((Znth u dl (0 : Int)) + 1)) (dl))) ((0 : Int))) < (0 : Int))) -> ((qt + 1) < n))

noncomputable def bfs_type_entail_wit_8_1_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (c : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) (u : Int) (e : Int) ,
forall (PreH1 : ((Znth (Znth e tlst (0 : Int)) dl (0 : Int)) < (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Int) (goods)))) (PreH10 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst)) (PreH12 : (NxtRange m nx)) (PreH13 : (ArcToRange n m tlst)) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Int) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Int) ((qh - 1)) (Q) ((0 : Int))))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : ((0 : Int) <= ((@Znth Int) (u) (dl) ((0 : Int))))) (PreH22 : (((@Znth Int) (u) (dl) ((0 : Int))) <= (n - 1))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m))) (PreH25 : (((@Zlength Int) (dl)) = 100005)) (PreH26 : ((e ≠ (-1)) -> ((1 <= ((@Znth Int) (e) (tlst) ((0 : Int)))) ∧ (((@Znth Int) (e) (tlst) ((0 : Int))) <= n)))) (PreH27 : (((e ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) (e) (tlst) ((0 : Int)))) (dl) ((0 : Int))) < (0 : Int))) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl)) (PreH29 : (BfsExpanded n edges Q dl (qh - 1))) (PreH30 : (BfsBounded Q dl (((@Znth Int) (u) (dl) ((0 : Int))) + 1))) (PreH31 : (BfsScan m edges nx tlst Q dl u e)) ,
  (((Znth e nx (0 : Int)) ≠ (-1)) -> ((1 <= ((@Znth Int) ((Znth e nx (0 : Int))) (tlst) ((0 : Int)))) ∧ (((@Znth Int) ((Znth e nx (0 : Int))) (tlst) ((0 : Int))) <= n)))

noncomputable def bfs_type_entail_wit_8_1_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (c : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) (u : Int) (e : Int) ,
forall (PreH1 : ((Znth (Znth e tlst (0 : Int)) dl (0 : Int)) < (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Int) (goods)))) (PreH10 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst)) (PreH12 : (NxtRange m nx)) (PreH13 : (ArcToRange n m tlst)) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Int) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Int) ((qh - 1)) (Q) ((0 : Int))))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : ((0 : Int) <= ((@Znth Int) (u) (dl) ((0 : Int))))) (PreH22 : (((@Znth Int) (u) (dl) ((0 : Int))) <= (n - 1))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m))) (PreH25 : (((@Zlength Int) (dl)) = 100005)) (PreH26 : ((e ≠ (-1)) -> ((1 <= ((@Znth Int) (e) (tlst) ((0 : Int)))) ∧ (((@Znth Int) (e) (tlst) ((0 : Int))) <= n)))) (PreH27 : (((e ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) (e) (tlst) ((0 : Int)))) (dl) ((0 : Int))) < (0 : Int))) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl)) (PreH29 : (BfsExpanded n edges Q dl (qh - 1))) (PreH30 : (BfsBounded Q dl (((@Znth Int) (u) (dl) ((0 : Int))) + 1))) (PreH31 : (BfsScan m edges nx tlst Q dl u e)) ,
  (((@Zlength Int) (((@replace_Znth Int) ((Znth e tlst (0 : Int))) (((Znth u dl (0 : Int)) + 1)) (dl)))) = 100005)

noncomputable def bfs_type_entail_wit_8_1_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (c : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) (u : Int) (e : Int) ,
forall (PreH1 : ((Znth (Znth e tlst (0 : Int)) dl (0 : Int)) < (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Int) (goods)))) (PreH10 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst)) (PreH12 : (NxtRange m nx)) (PreH13 : (ArcToRange n m tlst)) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Int) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Int) ((qh - 1)) (Q) ((0 : Int))))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : ((0 : Int) <= ((@Znth Int) (u) (dl) ((0 : Int))))) (PreH22 : (((@Znth Int) (u) (dl) ((0 : Int))) <= (n - 1))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m))) (PreH25 : (((@Zlength Int) (dl)) = 100005)) (PreH26 : ((e ≠ (-1)) -> ((1 <= ((@Znth Int) (e) (tlst) ((0 : Int)))) ∧ (((@Znth Int) (e) (tlst) ((0 : Int))) <= n)))) (PreH27 : (((e ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) (e) (tlst) ((0 : Int)))) (dl) ((0 : Int))) < (0 : Int))) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl)) (PreH29 : (BfsExpanded n edges Q dl (qh - 1))) (PreH30 : (BfsBounded Q dl (((@Znth Int) (u) (dl) ((0 : Int))) + 1))) (PreH31 : (BfsScan m edges nx tlst Q dl u e)) ,
  ((Znth e nx (0 : Int)) < (2 * m))

noncomputable def bfs_type_entail_wit_8_1_split_goal_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (c : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) (u : Int) (e : Int) ,
forall (PreH1 : ((Znth (Znth e tlst (0 : Int)) dl (0 : Int)) < (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Int) (goods)))) (PreH10 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst)) (PreH12 : (NxtRange m nx)) (PreH13 : (ArcToRange n m tlst)) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Int) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Int) ((qh - 1)) (Q) ((0 : Int))))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : ((0 : Int) <= ((@Znth Int) (u) (dl) ((0 : Int))))) (PreH22 : (((@Znth Int) (u) (dl) ((0 : Int))) <= (n - 1))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m))) (PreH25 : (((@Zlength Int) (dl)) = 100005)) (PreH26 : ((e ≠ (-1)) -> ((1 <= ((@Znth Int) (e) (tlst) ((0 : Int)))) ∧ (((@Znth Int) (e) (tlst) ((0 : Int))) <= n)))) (PreH27 : (((e ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) (e) (tlst) ((0 : Int)))) (dl) ((0 : Int))) < (0 : Int))) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl)) (PreH29 : (BfsExpanded n edges Q dl (qh - 1))) (PreH30 : (BfsBounded Q dl (((@Znth Int) (u) (dl) ((0 : Int))) + 1))) (PreH31 : (BfsScan m edges nx tlst Q dl u e)) ,
  ((-1) <= (Znth e nx (0 : Int)))

noncomputable def bfs_type_entail_wit_8_1_split_goal_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (c : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) (u : Int) (e : Int) ,
forall (PreH1 : ((Znth (Znth e tlst (0 : Int)) dl (0 : Int)) < (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Int) (goods)))) (PreH10 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst)) (PreH12 : (NxtRange m nx)) (PreH13 : (ArcToRange n m tlst)) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Int) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Int) ((qh - 1)) (Q) ((0 : Int))))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : ((0 : Int) <= ((@Znth Int) (u) (dl) ((0 : Int))))) (PreH22 : (((@Znth Int) (u) (dl) ((0 : Int))) <= (n - 1))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m))) (PreH25 : (((@Zlength Int) (dl)) = 100005)) (PreH26 : ((e ≠ (-1)) -> ((1 <= ((@Znth Int) (e) (tlst) ((0 : Int)))) ∧ (((@Znth Int) (e) (tlst) ((0 : Int))) <= n)))) (PreH27 : (((e ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) (e) (tlst) ((0 : Int)))) (dl) ((0 : Int))) < (0 : Int))) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl)) (PreH29 : (BfsExpanded n edges Q dl (qh - 1))) (PreH30 : (BfsBounded Q dl (((@Znth Int) (u) (dl) ((0 : Int))) + 1))) (PreH31 : (BfsScan m edges nx tlst Q dl u e)) ,
  (((@Znth Int) (u) (((@replace_Znth Int) ((Znth e tlst (0 : Int))) (((Znth u dl (0 : Int)) + 1)) (dl))) ((0 : Int))) <= (n - 1))

noncomputable def bfs_type_entail_wit_8_1_split_goal_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (c : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) (u : Int) (e : Int) ,
forall (PreH1 : ((Znth (Znth e tlst (0 : Int)) dl (0 : Int)) < (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Int) (goods)))) (PreH10 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst)) (PreH12 : (NxtRange m nx)) (PreH13 : (ArcToRange n m tlst)) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Int) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Int) ((qh - 1)) (Q) ((0 : Int))))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : ((0 : Int) <= ((@Znth Int) (u) (dl) ((0 : Int))))) (PreH22 : (((@Znth Int) (u) (dl) ((0 : Int))) <= (n - 1))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m))) (PreH25 : (((@Zlength Int) (dl)) = 100005)) (PreH26 : ((e ≠ (-1)) -> ((1 <= ((@Znth Int) (e) (tlst) ((0 : Int)))) ∧ (((@Znth Int) (e) (tlst) ((0 : Int))) <= n)))) (PreH27 : (((e ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) (e) (tlst) ((0 : Int)))) (dl) ((0 : Int))) < (0 : Int))) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl)) (PreH29 : (BfsExpanded n edges Q dl (qh - 1))) (PreH30 : (BfsBounded Q dl (((@Znth Int) (u) (dl) ((0 : Int))) + 1))) (PreH31 : (BfsScan m edges nx tlst Q dl u e)) ,
  ((0 : Int) <= ((@Znth Int) (u) (((@replace_Znth Int) ((Znth e tlst (0 : Int))) (((Znth u dl (0 : Int)) + 1)) (dl))) ((0 : Int))))

noncomputable def bfs_type_entail_wit_8_1_split_goal_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (c : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) (u : Int) (e : Int) ,
forall (PreH1 : ((Znth (Znth e tlst (0 : Int)) dl (0 : Int)) < (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Int) (goods)))) (PreH10 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst)) (PreH12 : (NxtRange m nx)) (PreH13 : (ArcToRange n m tlst)) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Int) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Int) ((qh - 1)) (Q) ((0 : Int))))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : ((0 : Int) <= ((@Znth Int) (u) (dl) ((0 : Int))))) (PreH22 : (((@Znth Int) (u) (dl) ((0 : Int))) <= (n - 1))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m))) (PreH25 : (((@Zlength Int) (dl)) = 100005)) (PreH26 : ((e ≠ (-1)) -> ((1 <= ((@Znth Int) (e) (tlst) ((0 : Int)))) ∧ (((@Znth Int) (e) (tlst) ((0 : Int))) <= n)))) (PreH27 : (((e ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) (e) (tlst) ((0 : Int)))) (dl) ((0 : Int))) < (0 : Int))) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl)) (PreH29 : (BfsExpanded n edges Q dl (qh - 1))) (PreH30 : (BfsBounded Q dl (((@Znth Int) (u) (dl) ((0 : Int))) + 1))) (PreH31 : (BfsScan m edges nx tlst Q dl u e)) ,
  (u = ((@Znth Int) ((qh - 1)) ((Q ++ ((Znth e tlst (0 : Int)) :: (@List.nil Int)))) ((0 : Int))))

noncomputable def bfs_type_entail_wit_8_1_split_goal_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (c : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) (u : Int) (e : Int) ,
forall (PreH1 : ((Znth (Znth e tlst (0 : Int)) dl (0 : Int)) < (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Int) (goods)))) (PreH10 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst)) (PreH12 : (NxtRange m nx)) (PreH13 : (ArcToRange n m tlst)) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Int) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Int) ((qh - 1)) (Q) ((0 : Int))))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : ((0 : Int) <= ((@Znth Int) (u) (dl) ((0 : Int))))) (PreH22 : (((@Znth Int) (u) (dl) ((0 : Int))) <= (n - 1))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m))) (PreH25 : (((@Zlength Int) (dl)) = 100005)) (PreH26 : ((e ≠ (-1)) -> ((1 <= ((@Znth Int) (e) (tlst) ((0 : Int)))) ∧ (((@Znth Int) (e) (tlst) ((0 : Int))) <= n)))) (PreH27 : (((e ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) (e) (tlst) ((0 : Int)))) (dl) ((0 : Int))) < (0 : Int))) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl)) (PreH29 : (BfsExpanded n edges Q dl (qh - 1))) (PreH30 : (BfsBounded Q dl (((@Znth Int) (u) (dl) ((0 : Int))) + 1))) (PreH31 : (BfsScan m edges nx tlst Q dl u e)) ,
  ((qt + 1) = ((@Zlength Int) ((Q ++ ((Znth e tlst (0 : Int)) :: (@List.nil Int))))))

noncomputable def bfs_type_entail_wit_8_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (a : Int) (c : Int) (dist : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) (u : Int) (e : Int) ,
forall (PreH1 : ((Znth (Znth e tlst (0 : Int)) dl (0 : Int)) >= (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Int) (goods)))) (PreH10 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst)) (PreH12 : (NxtRange m nx)) (PreH13 : (ArcToRange n m tlst)) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Int) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Int) ((qh - 1)) (Q) ((0 : Int))))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : ((0 : Int) <= ((@Znth Int) (u) (dl) ((0 : Int))))) (PreH22 : (((@Znth Int) (u) (dl) ((0 : Int))) <= (n - 1))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m))) (PreH25 : (((@Zlength Int) (dl)) = 100005)) (PreH26 : ((e ≠ (-1)) -> ((1 <= ((@Znth Int) (e) (tlst) ((0 : Int)))) ∧ (((@Znth Int) (e) (tlst) ((0 : Int))) <= n)))) (PreH27 : (((e ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) (e) (tlst) ((0 : Int)))) (dl) ((0 : Int))) < (0 : Int))) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl)) (PreH29 : (BfsExpanded n edges Q dl (qh - 1))) (PreH30 : (BfsBounded Q dl (((@Znth Int) (u) (dl) ((0 : Int))) + 1))) (PreH31 : (BfsScan m edges nx tlst Q dl u e)) ,
  (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full dist 100005 dl)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.seg ( &( "queue_" ) ) (0 : Int) qt Q)
  ** (intArray.undef_seg ( &( "queue_" ) ) qt n)
|--
  EX dl_2 : (List Int), EX Q_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= c) ” &&
  “ (c <= 100) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (edges))) ” &&
  “ (AdjBuild n m edges hd nx tlst) ” &&
  “ (NxtRange m nx) ” &&
  “ (ArcToRange n m tlst) ” &&
  “ (1 <= qh) ” &&
  “ (qh <= qt) ” &&
  “ (qt = ((@Zlength Int) (Q_2))) ” &&
  “ (qt <= n) ” &&
  “ (u = ((@Znth Int) ((qh - 1)) (Q_2) ((0 : Int)))) ” &&
  “ (1 <= u) ” &&
  “ (u <= n) ” &&
  “ ((0 : Int) <= ((@Znth Int) (u) (dl_2) ((0 : Int)))) ” &&
  “ (((@Znth Int) (u) (dl_2) ((0 : Int))) <= (n - 1)) ” &&
  “ ((-1) <= (Znth e nx (0 : Int))) ” &&
  “ ((Znth e nx (0 : Int)) < (2 * m)) ” &&
  “ (((@Zlength Int) (dl_2)) = 100005) ” &&
  “ (((Znth e nx (0 : Int)) ≠ (-1)) -> ((1 <= ((@Znth Int) ((Znth e nx (0 : Int))) (tlst) ((0 : Int)))) ∧ (((@Znth Int) ((Znth e nx (0 : Int))) (tlst) ((0 : Int))) <= n))) ” &&
  “ ((((Znth e nx (0 : Int)) ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) ((Znth e nx (0 : Int))) (tlst) ((0 : Int)))) (dl_2) ((0 : Int))) < (0 : Int))) -> (qt < n)) ” &&
  “ (BfsCore n edges goods c Q_2 dl_2) ” &&
  “ (BfsExpanded n edges Q_2 dl_2 (qh - 1)) ” &&
  “ (BfsBounded Q_2 dl_2 (((@Znth Int) (u) (dl_2) ((0 : Int))) + 1)) ” &&
  “ (BfsScan m edges nx tlst Q_2 dl_2 u (Znth e nx (0 : Int))) ”
  &&  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.seg ( &( "queue_" ) ) (0 : Int) qt Q_2)
  ** (intArray.undef_seg ( &( "queue_" ) ) qt n)
  ** (intArray.full dist 100005 dl_2)
) ∨
(
forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (c : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) (u : Int) (e : Int) ,
forall (PreH1 : ((Znth (Znth e tlst (0 : Int)) dl (0 : Int)) >= (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Int) (goods)))) (PreH10 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst)) (PreH12 : (NxtRange m nx)) (PreH13 : (ArcToRange n m tlst)) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Int) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Int) ((qh - 1)) (Q) ((0 : Int))))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : ((0 : Int) <= ((@Znth Int) (u) (dl) ((0 : Int))))) (PreH22 : (((@Znth Int) (u) (dl) ((0 : Int))) <= (n - 1))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m))) (PreH25 : (((@Zlength Int) (dl)) = 100005)) (PreH26 : ((e ≠ (-1)) -> ((1 <= ((@Znth Int) (e) (tlst) ((0 : Int)))) ∧ (((@Znth Int) (e) (tlst) ((0 : Int))) <= n)))) (PreH27 : (((e ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) (e) (tlst) ((0 : Int)))) (dl) ((0 : Int))) < (0 : Int))) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl)) (PreH29 : (BfsExpanded n edges Q dl (qh - 1))) (PreH30 : (BfsBounded Q dl (((@Znth Int) (u) (dl) ((0 : Int))) + 1))) (PreH31 : (BfsScan m edges nx tlst Q dl u e)) ,
  TT && emp 
|--
  “ (BfsScan m edges nx tlst Q dl u (Znth e nx (0 : Int))) ” &&
  “ ((((Znth e nx (0 : Int)) ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) ((Znth e nx (0 : Int))) (tlst) ((0 : Int)))) (dl) ((0 : Int))) < (0 : Int))) -> (qt < n)) ” &&
  “ (((Znth e nx (0 : Int)) ≠ (-1)) -> ((1 <= ((@Znth Int) ((Znth e nx (0 : Int))) (tlst) ((0 : Int)))) ∧ (((@Znth Int) ((Znth e nx (0 : Int))) (tlst) ((0 : Int))) <= n))) ” &&
  “ ((Znth e nx (0 : Int)) < (2 * m)) ” &&
  “ ((-1) <= (Znth e nx (0 : Int))) ”
  &&  emp
)

noncomputable def bfs_type_entail_wit_8_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (c : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) (u : Int) (e : Int) ,
forall (PreH1 : ((Znth (Znth e tlst (0 : Int)) dl (0 : Int)) >= (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Int) (goods)))) (PreH10 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst)) (PreH12 : (NxtRange m nx)) (PreH13 : (ArcToRange n m tlst)) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Int) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Int) ((qh - 1)) (Q) ((0 : Int))))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : ((0 : Int) <= ((@Znth Int) (u) (dl) ((0 : Int))))) (PreH22 : (((@Znth Int) (u) (dl) ((0 : Int))) <= (n - 1))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m))) (PreH25 : (((@Zlength Int) (dl)) = 100005)) (PreH26 : ((e ≠ (-1)) -> ((1 <= ((@Znth Int) (e) (tlst) ((0 : Int)))) ∧ (((@Znth Int) (e) (tlst) ((0 : Int))) <= n)))) (PreH27 : (((e ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) (e) (tlst) ((0 : Int)))) (dl) ((0 : Int))) < (0 : Int))) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl)) (PreH29 : (BfsExpanded n edges Q dl (qh - 1))) (PreH30 : (BfsBounded Q dl (((@Znth Int) (u) (dl) ((0 : Int))) + 1))) (PreH31 : (BfsScan m edges nx tlst Q dl u e)) ,
  (BfsScan m edges nx tlst Q dl u (Znth e nx (0 : Int)))

noncomputable def bfs_type_entail_wit_8_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (c : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) (u : Int) (e : Int) ,
forall (PreH1 : ((Znth (Znth e tlst (0 : Int)) dl (0 : Int)) >= (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Int) (goods)))) (PreH10 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst)) (PreH12 : (NxtRange m nx)) (PreH13 : (ArcToRange n m tlst)) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Int) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Int) ((qh - 1)) (Q) ((0 : Int))))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : ((0 : Int) <= ((@Znth Int) (u) (dl) ((0 : Int))))) (PreH22 : (((@Znth Int) (u) (dl) ((0 : Int))) <= (n - 1))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m))) (PreH25 : (((@Zlength Int) (dl)) = 100005)) (PreH26 : ((e ≠ (-1)) -> ((1 <= ((@Znth Int) (e) (tlst) ((0 : Int)))) ∧ (((@Znth Int) (e) (tlst) ((0 : Int))) <= n)))) (PreH27 : (((e ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) (e) (tlst) ((0 : Int)))) (dl) ((0 : Int))) < (0 : Int))) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl)) (PreH29 : (BfsExpanded n edges Q dl (qh - 1))) (PreH30 : (BfsBounded Q dl (((@Znth Int) (u) (dl) ((0 : Int))) + 1))) (PreH31 : (BfsScan m edges nx tlst Q dl u e)) ,
  ((((Znth e nx (0 : Int)) ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) ((Znth e nx (0 : Int))) (tlst) ((0 : Int)))) (dl) ((0 : Int))) < (0 : Int))) -> (qt < n))

noncomputable def bfs_type_entail_wit_8_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (c : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) (u : Int) (e : Int) ,
forall (PreH1 : ((Znth (Znth e tlst (0 : Int)) dl (0 : Int)) >= (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Int) (goods)))) (PreH10 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst)) (PreH12 : (NxtRange m nx)) (PreH13 : (ArcToRange n m tlst)) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Int) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Int) ((qh - 1)) (Q) ((0 : Int))))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : ((0 : Int) <= ((@Znth Int) (u) (dl) ((0 : Int))))) (PreH22 : (((@Znth Int) (u) (dl) ((0 : Int))) <= (n - 1))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m))) (PreH25 : (((@Zlength Int) (dl)) = 100005)) (PreH26 : ((e ≠ (-1)) -> ((1 <= ((@Znth Int) (e) (tlst) ((0 : Int)))) ∧ (((@Znth Int) (e) (tlst) ((0 : Int))) <= n)))) (PreH27 : (((e ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) (e) (tlst) ((0 : Int)))) (dl) ((0 : Int))) < (0 : Int))) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl)) (PreH29 : (BfsExpanded n edges Q dl (qh - 1))) (PreH30 : (BfsBounded Q dl (((@Znth Int) (u) (dl) ((0 : Int))) + 1))) (PreH31 : (BfsScan m edges nx tlst Q dl u e)) ,
  (((Znth e nx (0 : Int)) ≠ (-1)) -> ((1 <= ((@Znth Int) ((Znth e nx (0 : Int))) (tlst) ((0 : Int)))) ∧ (((@Znth Int) ((Znth e nx (0 : Int))) (tlst) ((0 : Int))) <= n)))

noncomputable def bfs_type_entail_wit_8_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (c : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) (u : Int) (e : Int) ,
forall (PreH1 : ((Znth (Znth e tlst (0 : Int)) dl (0 : Int)) >= (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Int) (goods)))) (PreH10 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst)) (PreH12 : (NxtRange m nx)) (PreH13 : (ArcToRange n m tlst)) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Int) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Int) ((qh - 1)) (Q) ((0 : Int))))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : ((0 : Int) <= ((@Znth Int) (u) (dl) ((0 : Int))))) (PreH22 : (((@Znth Int) (u) (dl) ((0 : Int))) <= (n - 1))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m))) (PreH25 : (((@Zlength Int) (dl)) = 100005)) (PreH26 : ((e ≠ (-1)) -> ((1 <= ((@Znth Int) (e) (tlst) ((0 : Int)))) ∧ (((@Znth Int) (e) (tlst) ((0 : Int))) <= n)))) (PreH27 : (((e ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) (e) (tlst) ((0 : Int)))) (dl) ((0 : Int))) < (0 : Int))) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl)) (PreH29 : (BfsExpanded n edges Q dl (qh - 1))) (PreH30 : (BfsBounded Q dl (((@Znth Int) (u) (dl) ((0 : Int))) + 1))) (PreH31 : (BfsScan m edges nx tlst Q dl u e)) ,
  ((Znth e nx (0 : Int)) < (2 * m))

noncomputable def bfs_type_entail_wit_8_2_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (c : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) (u : Int) (e : Int) ,
forall (PreH1 : ((Znth (Znth e tlst (0 : Int)) dl (0 : Int)) >= (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Int) (goods)))) (PreH10 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst)) (PreH12 : (NxtRange m nx)) (PreH13 : (ArcToRange n m tlst)) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Int) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Int) ((qh - 1)) (Q) ((0 : Int))))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : ((0 : Int) <= ((@Znth Int) (u) (dl) ((0 : Int))))) (PreH22 : (((@Znth Int) (u) (dl) ((0 : Int))) <= (n - 1))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m))) (PreH25 : (((@Zlength Int) (dl)) = 100005)) (PreH26 : ((e ≠ (-1)) -> ((1 <= ((@Znth Int) (e) (tlst) ((0 : Int)))) ∧ (((@Znth Int) (e) (tlst) ((0 : Int))) <= n)))) (PreH27 : (((e ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) (e) (tlst) ((0 : Int)))) (dl) ((0 : Int))) < (0 : Int))) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl)) (PreH29 : (BfsExpanded n edges Q dl (qh - 1))) (PreH30 : (BfsBounded Q dl (((@Znth Int) (u) (dl) ((0 : Int))) + 1))) (PreH31 : (BfsScan m edges nx tlst Q dl u e)) ,
  ((-1) <= (Znth e nx (0 : Int)))

noncomputable def bfs_type_entail_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (a : Int) (c : Int) (dist : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) (u : Int) (e : Int) ,
forall (PreH1 : (e = (-1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Int) (goods)))) (PreH9 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst)) (PreH11 : (NxtRange m nx)) (PreH12 : (ArcToRange n m tlst)) (PreH13 : (1 <= qh)) (PreH14 : (qh <= qt)) (PreH15 : (qt = ((@Zlength Int) (Q)))) (PreH16 : (qt <= n)) (PreH17 : (u = ((@Znth Int) ((qh - 1)) (Q) ((0 : Int))))) (PreH18 : (1 <= u)) (PreH19 : (u <= n)) (PreH20 : ((0 : Int) <= ((@Znth Int) (u) (dl) ((0 : Int))))) (PreH21 : (((@Znth Int) (u) (dl) ((0 : Int))) <= (n - 1))) (PreH22 : ((-1) <= e)) (PreH23 : (e < (2 * m))) (PreH24 : (((@Zlength Int) (dl)) = 100005)) (PreH25 : ((e ≠ (-1)) -> ((1 <= ((@Znth Int) (e) (tlst) ((0 : Int)))) ∧ (((@Znth Int) (e) (tlst) ((0 : Int))) <= n)))) (PreH26 : (((e ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) (e) (tlst) ((0 : Int)))) (dl) ((0 : Int))) < (0 : Int))) -> (qt < n))) (PreH27 : (BfsCore n edges goods c Q dl)) (PreH28 : (BfsExpanded n edges Q dl (qh - 1))) (PreH29 : (BfsBounded Q dl (((@Znth Int) (u) (dl) ((0 : Int))) + 1))) (PreH30 : (BfsScan m edges nx tlst Q dl u e)) ,
  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.seg ( &( "queue_" ) ) (0 : Int) qt Q)
  ** (intArray.undef_seg ( &( "queue_" ) ) qt n)
  ** (intArray.full dist 100005 dl)
|--
  EX dl_2 : (List Int), EX Q_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= c) ” &&
  “ (c <= 100) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (edges))) ” &&
  “ (AdjBuild n m edges hd nx tlst) ” &&
  “ (NxtRange m nx) ” &&
  “ (ArcToRange n m tlst) ” &&
  “ ((0 : Int) <= qh) ” &&
  “ (qh <= qt) ” &&
  “ (qt = ((@Zlength Int) (Q_2))) ” &&
  “ (qt <= n) ” &&
  “ (((@Zlength Int) (dl_2)) = 100005) ” &&
  “ (BfsCore n edges goods c Q_2 dl_2) ” &&
  “ (BfsExpanded n edges Q_2 dl_2 qh) ” &&
  “ ((qh < qt) -> (BfsBounded Q_2 dl_2 (((@Znth Int) (((@Znth Int) (qh) (Q_2) ((0 : Int)))) (dl_2) ((0 : Int))) + 1))) ”
  &&  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.seg ( &( "queue_" ) ) (0 : Int) qt Q_2)
  ** (intArray.undef_seg ( &( "queue_" ) ) qt n)
  ** (intArray.full dist 100005 dl_2)
) ∨
(
forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (c : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) (u : Int) (e : Int) ,
forall (PreH1 : (e = (-1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Int) (goods)))) (PreH9 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst)) (PreH11 : (NxtRange m nx)) (PreH12 : (ArcToRange n m tlst)) (PreH13 : (1 <= qh)) (PreH14 : (qh <= qt)) (PreH15 : (qt = ((@Zlength Int) (Q)))) (PreH16 : (qt <= n)) (PreH17 : (u = ((@Znth Int) ((qh - 1)) (Q) ((0 : Int))))) (PreH18 : (1 <= u)) (PreH19 : (u <= n)) (PreH20 : ((0 : Int) <= ((@Znth Int) (u) (dl) ((0 : Int))))) (PreH21 : (((@Znth Int) (u) (dl) ((0 : Int))) <= (n - 1))) (PreH22 : ((-1) <= e)) (PreH23 : (e < (2 * m))) (PreH24 : (((@Zlength Int) (dl)) = 100005)) (PreH25 : ((e ≠ (-1)) -> ((1 <= ((@Znth Int) (e) (tlst) ((0 : Int)))) ∧ (((@Znth Int) (e) (tlst) ((0 : Int))) <= n)))) (PreH26 : (((e ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) (e) (tlst) ((0 : Int)))) (dl) ((0 : Int))) < (0 : Int))) -> (qt < n))) (PreH27 : (BfsCore n edges goods c Q dl)) (PreH28 : (BfsExpanded n edges Q dl (qh - 1))) (PreH29 : (BfsBounded Q dl (((@Znth Int) (u) (dl) ((0 : Int))) + 1))) (PreH30 : (BfsScan m edges nx tlst Q dl u e)) ,
  TT && emp 
|--
  “ ((qh < qt) -> (BfsBounded Q dl (((@Znth Int) (((@Znth Int) (qh) (Q) ((0 : Int)))) (dl) ((0 : Int))) + 1))) ” &&
  “ (BfsExpanded n edges Q dl qh) ”
  &&  emp
)

noncomputable def bfs_type_entail_wit_9_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (c : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) (u : Int) (e : Int) ,
forall (PreH1 : (e = (-1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Int) (goods)))) (PreH9 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst)) (PreH11 : (NxtRange m nx)) (PreH12 : (ArcToRange n m tlst)) (PreH13 : (1 <= qh)) (PreH14 : (qh <= qt)) (PreH15 : (qt = ((@Zlength Int) (Q)))) (PreH16 : (qt <= n)) (PreH17 : (u = ((@Znth Int) ((qh - 1)) (Q) ((0 : Int))))) (PreH18 : (1 <= u)) (PreH19 : (u <= n)) (PreH20 : ((0 : Int) <= ((@Znth Int) (u) (dl) ((0 : Int))))) (PreH21 : (((@Znth Int) (u) (dl) ((0 : Int))) <= (n - 1))) (PreH22 : ((-1) <= e)) (PreH23 : (e < (2 * m))) (PreH24 : (((@Zlength Int) (dl)) = 100005)) (PreH25 : ((e ≠ (-1)) -> ((1 <= ((@Znth Int) (e) (tlst) ((0 : Int)))) ∧ (((@Znth Int) (e) (tlst) ((0 : Int))) <= n)))) (PreH26 : (((e ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) (e) (tlst) ((0 : Int)))) (dl) ((0 : Int))) < (0 : Int))) -> (qt < n))) (PreH27 : (BfsCore n edges goods c Q dl)) (PreH28 : (BfsExpanded n edges Q dl (qh - 1))) (PreH29 : (BfsBounded Q dl (((@Znth Int) (u) (dl) ((0 : Int))) + 1))) (PreH30 : (BfsScan m edges nx tlst Q dl u e)) ,
  ((qh < qt) -> (BfsBounded Q dl (((@Znth Int) (((@Znth Int) (qh) (Q) ((0 : Int)))) (dl) ((0 : Int))) + 1)))

noncomputable def bfs_type_entail_wit_9_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (c : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) (u : Int) (e : Int) ,
forall (PreH1 : (e = (-1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Int) (goods)))) (PreH9 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst)) (PreH11 : (NxtRange m nx)) (PreH12 : (ArcToRange n m tlst)) (PreH13 : (1 <= qh)) (PreH14 : (qh <= qt)) (PreH15 : (qt = ((@Zlength Int) (Q)))) (PreH16 : (qt <= n)) (PreH17 : (u = ((@Znth Int) ((qh - 1)) (Q) ((0 : Int))))) (PreH18 : (1 <= u)) (PreH19 : (u <= n)) (PreH20 : ((0 : Int) <= ((@Znth Int) (u) (dl) ((0 : Int))))) (PreH21 : (((@Znth Int) (u) (dl) ((0 : Int))) <= (n - 1))) (PreH22 : ((-1) <= e)) (PreH23 : (e < (2 * m))) (PreH24 : (((@Zlength Int) (dl)) = 100005)) (PreH25 : ((e ≠ (-1)) -> ((1 <= ((@Znth Int) (e) (tlst) ((0 : Int)))) ∧ (((@Znth Int) (e) (tlst) ((0 : Int))) <= n)))) (PreH26 : (((e ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) (e) (tlst) ((0 : Int)))) (dl) ((0 : Int))) < (0 : Int))) -> (qt < n))) (PreH27 : (BfsCore n edges goods c Q dl)) (PreH28 : (BfsExpanded n edges Q dl (qh - 1))) (PreH29 : (BfsBounded Q dl (((@Znth Int) (u) (dl) ((0 : Int))) + 1))) (PreH30 : (BfsScan m edges nx tlst Q dl u e)) ,
  (BfsExpanded n edges Q dl qh)

noncomputable def bfs_type_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (a : Int) (c : Int) (dist : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) ,
forall (PreH1 : (qh >= qt)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Int) (goods)))) (PreH9 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst)) (PreH11 : (NxtRange m nx)) (PreH12 : (ArcToRange n m tlst)) (PreH13 : ((0 : Int) <= qh)) (PreH14 : (qh <= qt)) (PreH15 : (qt = ((@Zlength Int) (Q)))) (PreH16 : (qt <= n)) (PreH17 : (((@Zlength Int) (dl)) = 100005)) (PreH18 : (BfsCore n edges goods c Q dl)) (PreH19 : (BfsExpanded n edges Q dl qh)) (PreH20 : ((qh < qt) -> (BfsBounded Q dl (((@Znth Int) (((@Znth Int) (qh) (Q) ((0 : Int)))) (dl) ((0 : Int))) + 1)))) ,
  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.seg ( &( "queue_" ) ) (0 : Int) qt Q)
  ** (intArray.undef_seg ( &( "queue_" ) ) qt n)
  ** (intArray.full dist 100005 dl)
|--
  EX dist_after : (List Int),
  “ (((@Zlength Int) (dist_after)) = 100005) ” &&
  “ (BfsRowResult n edges goods c dist_after) ”
  &&  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.full dist 100005 dist_after)
) ∨
(
forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (c : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) ,
forall (PreH1 : (qh >= qt)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Int) (goods)))) (PreH9 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst)) (PreH11 : (NxtRange m nx)) (PreH12 : (ArcToRange n m tlst)) (PreH13 : ((0 : Int) <= qh)) (PreH14 : (qh <= qt)) (PreH15 : (qt = ((@Zlength Int) (Q)))) (PreH16 : (qt <= n)) (PreH17 : (((@Zlength Int) (dl)) = 100005)) (PreH18 : (BfsCore n edges goods c Q dl)) (PreH19 : (BfsExpanded n edges Q dl qh)) (PreH20 : ((qh < qt) -> (BfsBounded Q dl (((@Znth Int) (((@Znth Int) (qh) (Q) ((0 : Int)))) (dl) ((0 : Int))) + 1)))) ,
  (intArray.seg ( &( "queue_" ) ) (0 : Int) qt Q)
  ** (intArray.undef_seg ( &( "queue_" ) ) qt n)
|--
  “ (BfsRowResult n edges goods c dl) ”
  &&  (intArray.undef_full ( &( "queue_" ) ) n)
)

noncomputable def bfs_type_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (c : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) ,
forall (PreH1 : (qh >= qt)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Int) (goods)))) (PreH9 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst)) (PreH11 : (NxtRange m nx)) (PreH12 : (ArcToRange n m tlst)) (PreH13 : ((0 : Int) <= qh)) (PreH14 : (qh <= qt)) (PreH15 : (qt = ((@Zlength Int) (Q)))) (PreH16 : (qt <= n)) (PreH17 : (((@Zlength Int) (dl)) = 100005)) (PreH18 : (BfsCore n edges goods c Q dl)) (PreH19 : (BfsExpanded n edges Q dl qh)) (PreH20 : ((qh < qt) -> (BfsBounded Q dl (((@Znth Int) (((@Znth Int) (qh) (Q) ((0 : Int)))) (dl) ((0 : Int))) + 1)))) ,
  (intArray.seg ( &( "queue_" ) ) (0 : Int) qt Q)
  ** (intArray.undef_seg ( &( "queue_" ) ) qt n)
|--
  “ (BfsRowResult n edges goods c dl) ”

noncomputable def bfs_type_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (c : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) ,
forall (PreH1 : (qh >= qt)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Int) (goods)))) (PreH9 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst)) (PreH11 : (NxtRange m nx)) (PreH12 : (ArcToRange n m tlst)) (PreH13 : ((0 : Int) <= qh)) (PreH14 : (qh <= qt)) (PreH15 : (qt = ((@Zlength Int) (Q)))) (PreH16 : (qt <= n)) (PreH17 : (((@Zlength Int) (dl)) = 100005)) (PreH18 : (BfsCore n edges goods c Q dl)) (PreH19 : (BfsExpanded n edges Q dl qh)) (PreH20 : ((qh < qt) -> (BfsBounded Q dl (((@Znth Int) (((@Znth Int) (qh) (Q) ((0 : Int)))) (dl) ((0 : Int))) + 1)))) ,
  (intArray.seg ( &( "queue_" ) ) (0 : Int) qt Q)
  ** (intArray.undef_seg ( &( "queue_" ) ) qt n)
|--
  (intArray.undef_full ( &( "queue_" ) ) n)

noncomputable def bfs_type_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (a : Int) (c : Int) (dist : Int) (dl : (List Int)) (v : Int) ,
forall (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Int) (goods)))) (PreH9 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst)) (PreH11 : (NxtRange m nx)) (PreH12 : (ArcToRange n m tlst)) (PreH13 : (1 <= v)) (PreH14 : (v <= (n + 1))) (PreH15 : (((@Zlength Int) (dl)) = 100005)) (PreH16 : forall (w : Int), (((1 <= w) ∧ (w < v)) -> (((@Znth Int) (w) (dl) ((0 : Int))) = (-1)))) ,
  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.full dist 100005 dl)
|--
  “ (v <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= c) ” &&
  “ (c <= 100) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (edges))) ” &&
  “ (AdjBuild n m edges hd nx tlst) ” &&
  “ (NxtRange m nx) ” &&
  “ (ArcToRange n m tlst) ” &&
  “ (1 <= v) ” &&
  “ (v <= (n + 1)) ” &&
  “ (((@Zlength Int) (dl)) = 100005) ” &&
  “ forall (w : Int), (((1 <= w) ∧ (w < v)) -> (((@Znth Int) (w) (dl) ((0 : Int))) = (-1))) ”
  &&  (((dist + (v * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i dist v (0 : Int) 100005 dl)
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)

noncomputable def bfs_type_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (a : Int) (c : Int) (dist : Int) (dl : (List Int)) (Q : (List Int)) (v : Int) (qh : Int) (qt : Int) ,
forall (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Int) (goods)))) (PreH9 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst)) (PreH11 : (NxtRange m nx)) (PreH12 : (ArcToRange n m tlst)) (PreH13 : (1 <= v)) (PreH14 : (v <= (n + 1))) (PreH15 : (qh = (0 : Int))) (PreH16 : ((0 : Int) <= qt)) (PreH17 : (qt = ((@Zlength Int) (Q)))) (PreH18 : (qt <= (v - 1))) (PreH19 : (((@Zlength Int) (dl)) = 100005)) (PreH20 : (BfsInit n goods c Q dl v)) ,
  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.seg ( &( "queue_" ) ) (0 : Int) qt Q)
  ** (intArray.undef_seg ( &( "queue_" ) ) qt n)
  ** (intArray.full dist 100005 dl)
|--
  “ (v <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= c) ” &&
  “ (c <= 100) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (edges))) ” &&
  “ (AdjBuild n m edges hd nx tlst) ” &&
  “ (NxtRange m nx) ” &&
  “ (ArcToRange n m tlst) ” &&
  “ (1 <= v) ” &&
  “ (v <= (n + 1)) ” &&
  “ (qh = (0 : Int)) ” &&
  “ ((0 : Int) <= qt) ” &&
  “ (qt = ((@Zlength Int) (Q))) ” &&
  “ (qt <= (v - 1)) ” &&
  “ (((@Zlength Int) (dl)) = 100005) ” &&
  “ (BfsInit n goods c Q dl v) ”
  &&  (((a + (v * sizeof(INT)))) # Int |-> ((Znth (v - 1) goods (0 : Int))))
  ** (intArray.missing_i a v 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.seg ( &( "queue_" ) ) (0 : Int) qt Q)
  ** (intArray.undef_seg ( &( "queue_" ) ) qt n)
  ** (intArray.full dist 100005 dl)

noncomputable def bfs_type_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (a : Int) (c : Int) (dist : Int) (dl : (List Int)) (Q : (List Int)) (v : Int) (qh : Int) (qt : Int) ,
forall (PreH1 : ((Znth (v - 1) goods (0 : Int)) = c)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Int) (goods)))) (PreH10 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst)) (PreH12 : (NxtRange m nx)) (PreH13 : (ArcToRange n m tlst)) (PreH14 : (1 <= v)) (PreH15 : (v <= (n + 1))) (PreH16 : (qh = (0 : Int))) (PreH17 : ((0 : Int) <= qt)) (PreH18 : (qt = ((@Zlength Int) (Q)))) (PreH19 : (qt <= (v - 1))) (PreH20 : (((@Zlength Int) (dl)) = 100005)) (PreH21 : (BfsInit n goods c Q dl v)) ,
  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.seg ( &( "queue_" ) ) (0 : Int) qt Q)
  ** (intArray.undef_seg ( &( "queue_" ) ) qt n)
  ** (intArray.full dist 100005 dl)
|--
  “ ((Znth (v - 1) goods (0 : Int)) = c) ” &&
  “ (v <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= c) ” &&
  “ (c <= 100) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (edges))) ” &&
  “ (AdjBuild n m edges hd nx tlst) ” &&
  “ (NxtRange m nx) ” &&
  “ (ArcToRange n m tlst) ” &&
  “ (1 <= v) ” &&
  “ (v <= (n + 1)) ” &&
  “ (qh = (0 : Int)) ” &&
  “ ((0 : Int) <= qt) ” &&
  “ (qt = ((@Zlength Int) (Q))) ” &&
  “ (qt <= (v - 1)) ” &&
  “ (((@Zlength Int) (dl)) = 100005) ” &&
  “ (BfsInit n goods c Q dl v) ”
  &&  (((dist + (v * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i dist v (0 : Int) 100005 dl)
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.seg ( &( "queue_" ) ) (0 : Int) qt Q)
  ** (intArray.undef_seg ( &( "queue_" ) ) qt n)

noncomputable def bfs_type_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (a : Int) (c : Int) (dist : Int) (dl : (List Int)) (Q : (List Int)) (v : Int) (qh : Int) (qt : Int) ,
forall (PreH1 : ((Znth (v - 1) goods (0 : Int)) = c)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Int) (goods)))) (PreH10 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst)) (PreH12 : (NxtRange m nx)) (PreH13 : (ArcToRange n m tlst)) (PreH14 : (1 <= v)) (PreH15 : (v <= (n + 1))) (PreH16 : (qh = (0 : Int))) (PreH17 : ((0 : Int) <= qt)) (PreH18 : (qt = ((@Zlength Int) (Q)))) (PreH19 : (qt <= (v - 1))) (PreH20 : (((@Zlength Int) (dl)) = 100005)) (PreH21 : (BfsInit n goods c Q dl v)) ,
  (intArray.full dist 100005 ((@replace_Znth Int) (v) ((0 : Int)) (dl)))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.seg ( &( "queue_" ) ) (0 : Int) qt Q)
  ** (intArray.undef_seg ( &( "queue_" ) ) qt n)
|--
  “ ((Znth (v - 1) goods (0 : Int)) = c) ” &&
  “ (v <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= c) ” &&
  “ (c <= 100) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (edges))) ” &&
  “ (AdjBuild n m edges hd nx tlst) ” &&
  “ (NxtRange m nx) ” &&
  “ (ArcToRange n m tlst) ” &&
  “ (1 <= v) ” &&
  “ (v <= (n + 1)) ” &&
  “ (qh = (0 : Int)) ” &&
  “ ((0 : Int) <= qt) ” &&
  “ (qt = ((@Zlength Int) (Q))) ” &&
  “ (qt <= (v - 1)) ” &&
  “ (((@Zlength Int) (dl)) = 100005) ” &&
  “ (BfsInit n goods c Q dl v) ”
  &&  (((( &( "queue_" ) ) + (qt * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "queue_" ) ) (qt + 1) n)
  ** (intArray.full dist 100005 ((@replace_Znth Int) (v) ((0 : Int)) (dl)))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.seg ( &( "queue_" ) ) (0 : Int) qt Q)

noncomputable def bfs_type_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (a : Int) (c : Int) (dist : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) ,
forall (PreH1 : (qh < qt)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Int) (goods)))) (PreH9 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst)) (PreH11 : (NxtRange m nx)) (PreH12 : (ArcToRange n m tlst)) (PreH13 : ((0 : Int) <= qh)) (PreH14 : (qh <= qt)) (PreH15 : (qt = ((@Zlength Int) (Q)))) (PreH16 : (qt <= n)) (PreH17 : (((@Zlength Int) (dl)) = 100005)) (PreH18 : (BfsCore n edges goods c Q dl)) (PreH19 : (BfsExpanded n edges Q dl qh)) (PreH20 : ((qh < qt) -> (BfsBounded Q dl (((@Znth Int) (((@Znth Int) (qh) (Q) ((0 : Int)))) (dl) ((0 : Int))) + 1)))) ,
  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.seg ( &( "queue_" ) ) (0 : Int) qt Q)
  ** (intArray.undef_seg ( &( "queue_" ) ) qt n)
  ** (intArray.full dist 100005 dl)
|--
  “ (qh < qt) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= c) ” &&
  “ (c <= 100) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (edges))) ” &&
  “ (AdjBuild n m edges hd nx tlst) ” &&
  “ (NxtRange m nx) ” &&
  “ (ArcToRange n m tlst) ” &&
  “ ((0 : Int) <= qh) ” &&
  “ (qh <= qt) ” &&
  “ (qt = ((@Zlength Int) (Q))) ” &&
  “ (qt <= n) ” &&
  “ (((@Zlength Int) (dl)) = 100005) ” &&
  “ (BfsCore n edges goods c Q dl) ” &&
  “ (BfsExpanded n edges Q dl qh) ” &&
  “ ((qh < qt) -> (BfsBounded Q dl (((@Znth Int) (((@Znth Int) (qh) (Q) ((0 : Int)))) (dl) ((0 : Int))) + 1))) ”
  &&  (((( &( "queue_" ) ) + (qh * sizeof(INT)))) # Int |-> ((Znth (qh - (0 : Int)) Q (0 : Int))))
  ** (intArray.missing_i ( &( "queue_" ) ) qh (0 : Int) qt Q)
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_seg ( &( "queue_" ) ) qt n)
  ** (intArray.full dist 100005 dl)

noncomputable def bfs_type_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (a : Int) (c : Int) (dist : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) (u : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 100000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 100)) (PreH7 : (n = ((@Zlength Int) (goods)))) (PreH8 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH9 : (AdjBuild n m edges hd nx tlst)) (PreH10 : (NxtRange m nx)) (PreH11 : (ArcToRange n m tlst)) (PreH12 : (1 <= qh)) (PreH13 : (qh <= qt)) (PreH14 : (qt = ((@Zlength Int) (Q)))) (PreH15 : (qt <= n)) (PreH16 : (u = ((@Znth Int) ((qh - 1)) (Q) ((0 : Int))))) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : ((0 : Int) <= ((@Znth Int) (u) (dl) ((0 : Int))))) (PreH20 : (((@Znth Int) (u) (dl) ((0 : Int))) <= (n - 1))) (PreH21 : (((@Zlength Int) (dl)) = 100005)) (PreH22 : (BfsCore n edges goods c Q dl)) (PreH23 : (BfsExpanded n edges Q dl (qh - 1))) (PreH24 : (BfsBounded Q dl (((@Znth Int) (u) (dl) ((0 : Int))) + 1))) ,
  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.seg ( &( "queue_" ) ) (0 : Int) qt Q)
  ** (intArray.undef_seg ( &( "queue_" ) ) qt n)
  ** (intArray.full dist 100005 dl)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= c) ” &&
  “ (c <= 100) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (edges))) ” &&
  “ (AdjBuild n m edges hd nx tlst) ” &&
  “ (NxtRange m nx) ” &&
  “ (ArcToRange n m tlst) ” &&
  “ (1 <= qh) ” &&
  “ (qh <= qt) ” &&
  “ (qt = ((@Zlength Int) (Q))) ” &&
  “ (qt <= n) ” &&
  “ (u = ((@Znth Int) ((qh - 1)) (Q) ((0 : Int)))) ” &&
  “ (1 <= u) ” &&
  “ (u <= n) ” &&
  “ ((0 : Int) <= ((@Znth Int) (u) (dl) ((0 : Int)))) ” &&
  “ (((@Znth Int) (u) (dl) ((0 : Int))) <= (n - 1)) ” &&
  “ (((@Zlength Int) (dl)) = 100005) ” &&
  “ (BfsCore n edges goods c Q dl) ” &&
  “ (BfsExpanded n edges Q dl (qh - 1)) ” &&
  “ (BfsBounded Q dl (((@Znth Int) (u) (dl) ((0 : Int))) + 1)) ”
  &&  (((( &( "head_" ) ) + (u * sizeof(INT)))) # Int |-> ((Znth (u - 1) hd (0 : Int))))
  ** (intArray.missing_i ( &( "head_" ) ) u 1 (n + 1) hd)
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.seg ( &( "queue_" ) ) (0 : Int) qt Q)
  ** (intArray.undef_seg ( &( "queue_" ) ) qt n)
  ** (intArray.full dist 100005 dl)

noncomputable def bfs_type_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (a : Int) (c : Int) (dist : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) (u : Int) (e : Int) ,
forall (PreH1 : (e ≠ (-1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Int) (goods)))) (PreH9 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst)) (PreH11 : (NxtRange m nx)) (PreH12 : (ArcToRange n m tlst)) (PreH13 : (1 <= qh)) (PreH14 : (qh <= qt)) (PreH15 : (qt = ((@Zlength Int) (Q)))) (PreH16 : (qt <= n)) (PreH17 : (u = ((@Znth Int) ((qh - 1)) (Q) ((0 : Int))))) (PreH18 : (1 <= u)) (PreH19 : (u <= n)) (PreH20 : ((0 : Int) <= ((@Znth Int) (u) (dl) ((0 : Int))))) (PreH21 : (((@Znth Int) (u) (dl) ((0 : Int))) <= (n - 1))) (PreH22 : ((-1) <= e)) (PreH23 : (e < (2 * m))) (PreH24 : (((@Zlength Int) (dl)) = 100005)) (PreH25 : ((e ≠ (-1)) -> ((1 <= ((@Znth Int) (e) (tlst) ((0 : Int)))) ∧ (((@Znth Int) (e) (tlst) ((0 : Int))) <= n)))) (PreH26 : (((e ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) (e) (tlst) ((0 : Int)))) (dl) ((0 : Int))) < (0 : Int))) -> (qt < n))) (PreH27 : (BfsCore n edges goods c Q dl)) (PreH28 : (BfsExpanded n edges Q dl (qh - 1))) (PreH29 : (BfsBounded Q dl (((@Znth Int) (u) (dl) ((0 : Int))) + 1))) (PreH30 : (BfsScan m edges nx tlst Q dl u e)) ,
  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.seg ( &( "queue_" ) ) (0 : Int) qt Q)
  ** (intArray.undef_seg ( &( "queue_" ) ) qt n)
  ** (intArray.full dist 100005 dl)
|--
  “ (e ≠ (-1)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= c) ” &&
  “ (c <= 100) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (edges))) ” &&
  “ (AdjBuild n m edges hd nx tlst) ” &&
  “ (NxtRange m nx) ” &&
  “ (ArcToRange n m tlst) ” &&
  “ (1 <= qh) ” &&
  “ (qh <= qt) ” &&
  “ (qt = ((@Zlength Int) (Q))) ” &&
  “ (qt <= n) ” &&
  “ (u = ((@Znth Int) ((qh - 1)) (Q) ((0 : Int)))) ” &&
  “ (1 <= u) ” &&
  “ (u <= n) ” &&
  “ ((0 : Int) <= ((@Znth Int) (u) (dl) ((0 : Int)))) ” &&
  “ (((@Znth Int) (u) (dl) ((0 : Int))) <= (n - 1)) ” &&
  “ ((-1) <= e) ” &&
  “ (e < (2 * m)) ” &&
  “ (((@Zlength Int) (dl)) = 100005) ” &&
  “ ((e ≠ (-1)) -> ((1 <= ((@Znth Int) (e) (tlst) ((0 : Int)))) ∧ (((@Znth Int) (e) (tlst) ((0 : Int))) <= n))) ” &&
  “ (((e ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) (e) (tlst) ((0 : Int)))) (dl) ((0 : Int))) < (0 : Int))) -> (qt < n)) ” &&
  “ (BfsCore n edges goods c Q dl) ” &&
  “ (BfsExpanded n edges Q dl (qh - 1)) ” &&
  “ (BfsBounded Q dl (((@Znth Int) (u) (dl) ((0 : Int))) + 1)) ” &&
  “ (BfsScan m edges nx tlst Q dl u e) ”
  &&  (((( &( "to_" ) ) + (e * sizeof(INT)))) # Int |-> ((Znth e tlst (0 : Int))))
  ** (intArray.missing_i ( &( "to_" ) ) e (0 : Int) (2 * m) tlst)
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.seg ( &( "queue_" ) ) (0 : Int) qt Q)
  ** (intArray.undef_seg ( &( "queue_" ) ) qt n)
  ** (intArray.full dist 100005 dl)

noncomputable def bfs_type_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (a : Int) (c : Int) (dist : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) (u : Int) (e : Int) ,
forall (PreH1 : (e ≠ (-1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Int) (goods)))) (PreH9 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst)) (PreH11 : (NxtRange m nx)) (PreH12 : (ArcToRange n m tlst)) (PreH13 : (1 <= qh)) (PreH14 : (qh <= qt)) (PreH15 : (qt = ((@Zlength Int) (Q)))) (PreH16 : (qt <= n)) (PreH17 : (u = ((@Znth Int) ((qh - 1)) (Q) ((0 : Int))))) (PreH18 : (1 <= u)) (PreH19 : (u <= n)) (PreH20 : ((0 : Int) <= ((@Znth Int) (u) (dl) ((0 : Int))))) (PreH21 : (((@Znth Int) (u) (dl) ((0 : Int))) <= (n - 1))) (PreH22 : ((-1) <= e)) (PreH23 : (e < (2 * m))) (PreH24 : (((@Zlength Int) (dl)) = 100005)) (PreH25 : ((e ≠ (-1)) -> ((1 <= ((@Znth Int) (e) (tlst) ((0 : Int)))) ∧ (((@Znth Int) (e) (tlst) ((0 : Int))) <= n)))) (PreH26 : (((e ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) (e) (tlst) ((0 : Int)))) (dl) ((0 : Int))) < (0 : Int))) -> (qt < n))) (PreH27 : (BfsCore n edges goods c Q dl)) (PreH28 : (BfsExpanded n edges Q dl (qh - 1))) (PreH29 : (BfsBounded Q dl (((@Znth Int) (u) (dl) ((0 : Int))) + 1))) (PreH30 : (BfsScan m edges nx tlst Q dl u e)) ,
  (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.seg ( &( "queue_" ) ) (0 : Int) qt Q)
  ** (intArray.undef_seg ( &( "queue_" ) ) qt n)
  ** (intArray.full dist 100005 dl)
|--
  “ (e ≠ (-1)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= c) ” &&
  “ (c <= 100) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (edges))) ” &&
  “ (AdjBuild n m edges hd nx tlst) ” &&
  “ (NxtRange m nx) ” &&
  “ (ArcToRange n m tlst) ” &&
  “ (1 <= qh) ” &&
  “ (qh <= qt) ” &&
  “ (qt = ((@Zlength Int) (Q))) ” &&
  “ (qt <= n) ” &&
  “ (u = ((@Znth Int) ((qh - 1)) (Q) ((0 : Int)))) ” &&
  “ (1 <= u) ” &&
  “ (u <= n) ” &&
  “ ((0 : Int) <= ((@Znth Int) (u) (dl) ((0 : Int)))) ” &&
  “ (((@Znth Int) (u) (dl) ((0 : Int))) <= (n - 1)) ” &&
  “ ((-1) <= e) ” &&
  “ (e < (2 * m)) ” &&
  “ (((@Zlength Int) (dl)) = 100005) ” &&
  “ ((e ≠ (-1)) -> ((1 <= ((@Znth Int) (e) (tlst) ((0 : Int)))) ∧ (((@Znth Int) (e) (tlst) ((0 : Int))) <= n))) ” &&
  “ (((e ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) (e) (tlst) ((0 : Int)))) (dl) ((0 : Int))) < (0 : Int))) -> (qt < n)) ” &&
  “ (BfsCore n edges goods c Q dl) ” &&
  “ (BfsExpanded n edges Q dl (qh - 1)) ” &&
  “ (BfsBounded Q dl (((@Znth Int) (u) (dl) ((0 : Int))) + 1)) ” &&
  “ (BfsScan m edges nx tlst Q dl u e) ”
  &&  (((dist + ((Znth e tlst (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth (Znth e tlst (0 : Int)) dl (0 : Int))))
  ** (intArray.missing_i dist (Znth e tlst (0 : Int)) (0 : Int) 100005 dl)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.seg ( &( "queue_" ) ) (0 : Int) qt Q)
  ** (intArray.undef_seg ( &( "queue_" ) ) qt n)

noncomputable def bfs_type_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (a : Int) (c : Int) (dist : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) (u : Int) (e : Int) ,
forall (PreH1 : ((Znth (Znth e tlst (0 : Int)) dl (0 : Int)) < (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Int) (goods)))) (PreH10 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst)) (PreH12 : (NxtRange m nx)) (PreH13 : (ArcToRange n m tlst)) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Int) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Int) ((qh - 1)) (Q) ((0 : Int))))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : ((0 : Int) <= ((@Znth Int) (u) (dl) ((0 : Int))))) (PreH22 : (((@Znth Int) (u) (dl) ((0 : Int))) <= (n - 1))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m))) (PreH25 : (((@Zlength Int) (dl)) = 100005)) (PreH26 : ((e ≠ (-1)) -> ((1 <= ((@Znth Int) (e) (tlst) ((0 : Int)))) ∧ (((@Znth Int) (e) (tlst) ((0 : Int))) <= n)))) (PreH27 : (((e ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) (e) (tlst) ((0 : Int)))) (dl) ((0 : Int))) < (0 : Int))) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl)) (PreH29 : (BfsExpanded n edges Q dl (qh - 1))) (PreH30 : (BfsBounded Q dl (((@Znth Int) (u) (dl) ((0 : Int))) + 1))) (PreH31 : (BfsScan m edges nx tlst Q dl u e)) ,
  (intArray.full dist 100005 dl)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.seg ( &( "queue_" ) ) (0 : Int) qt Q)
  ** (intArray.undef_seg ( &( "queue_" ) ) qt n)
|--
  “ ((Znth (Znth e tlst (0 : Int)) dl (0 : Int)) < (0 : Int)) ” &&
  “ (e ≠ (-1)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= c) ” &&
  “ (c <= 100) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (edges))) ” &&
  “ (AdjBuild n m edges hd nx tlst) ” &&
  “ (NxtRange m nx) ” &&
  “ (ArcToRange n m tlst) ” &&
  “ (1 <= qh) ” &&
  “ (qh <= qt) ” &&
  “ (qt = ((@Zlength Int) (Q))) ” &&
  “ (qt <= n) ” &&
  “ (u = ((@Znth Int) ((qh - 1)) (Q) ((0 : Int)))) ” &&
  “ (1 <= u) ” &&
  “ (u <= n) ” &&
  “ ((0 : Int) <= ((@Znth Int) (u) (dl) ((0 : Int)))) ” &&
  “ (((@Znth Int) (u) (dl) ((0 : Int))) <= (n - 1)) ” &&
  “ ((-1) <= e) ” &&
  “ (e < (2 * m)) ” &&
  “ (((@Zlength Int) (dl)) = 100005) ” &&
  “ ((e ≠ (-1)) -> ((1 <= ((@Znth Int) (e) (tlst) ((0 : Int)))) ∧ (((@Znth Int) (e) (tlst) ((0 : Int))) <= n))) ” &&
  “ (((e ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) (e) (tlst) ((0 : Int)))) (dl) ((0 : Int))) < (0 : Int))) -> (qt < n)) ” &&
  “ (BfsCore n edges goods c Q dl) ” &&
  “ (BfsExpanded n edges Q dl (qh - 1)) ” &&
  “ (BfsBounded Q dl (((@Znth Int) (u) (dl) ((0 : Int))) + 1)) ” &&
  “ (BfsScan m edges nx tlst Q dl u e) ”
  &&  (((dist + (u * sizeof(INT)))) # Int |-> ((Znth u dl (0 : Int))))
  ** (intArray.missing_i dist u (0 : Int) 100005 dl)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.seg ( &( "queue_" ) ) (0 : Int) qt Q)
  ** (intArray.undef_seg ( &( "queue_" ) ) qt n)

noncomputable def bfs_type_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (a : Int) (c : Int) (dist : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) (u : Int) (e : Int) ,
forall (PreH1 : ((Znth (Znth e tlst (0 : Int)) dl (0 : Int)) < (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Int) (goods)))) (PreH10 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst)) (PreH12 : (NxtRange m nx)) (PreH13 : (ArcToRange n m tlst)) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Int) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Int) ((qh - 1)) (Q) ((0 : Int))))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : ((0 : Int) <= ((@Znth Int) (u) (dl) ((0 : Int))))) (PreH22 : (((@Znth Int) (u) (dl) ((0 : Int))) <= (n - 1))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m))) (PreH25 : (((@Zlength Int) (dl)) = 100005)) (PreH26 : ((e ≠ (-1)) -> ((1 <= ((@Znth Int) (e) (tlst) ((0 : Int)))) ∧ (((@Znth Int) (e) (tlst) ((0 : Int))) <= n)))) (PreH27 : (((e ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) (e) (tlst) ((0 : Int)))) (dl) ((0 : Int))) < (0 : Int))) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl)) (PreH29 : (BfsExpanded n edges Q dl (qh - 1))) (PreH30 : (BfsBounded Q dl (((@Znth Int) (u) (dl) ((0 : Int))) + 1))) (PreH31 : (BfsScan m edges nx tlst Q dl u e)) ,
  (intArray.full dist 100005 dl)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.seg ( &( "queue_" ) ) (0 : Int) qt Q)
  ** (intArray.undef_seg ( &( "queue_" ) ) qt n)
|--
  “ ((Znth (Znth e tlst (0 : Int)) dl (0 : Int)) < (0 : Int)) ” &&
  “ (e ≠ (-1)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= c) ” &&
  “ (c <= 100) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (edges))) ” &&
  “ (AdjBuild n m edges hd nx tlst) ” &&
  “ (NxtRange m nx) ” &&
  “ (ArcToRange n m tlst) ” &&
  “ (1 <= qh) ” &&
  “ (qh <= qt) ” &&
  “ (qt = ((@Zlength Int) (Q))) ” &&
  “ (qt <= n) ” &&
  “ (u = ((@Znth Int) ((qh - 1)) (Q) ((0 : Int)))) ” &&
  “ (1 <= u) ” &&
  “ (u <= n) ” &&
  “ ((0 : Int) <= ((@Znth Int) (u) (dl) ((0 : Int)))) ” &&
  “ (((@Znth Int) (u) (dl) ((0 : Int))) <= (n - 1)) ” &&
  “ ((-1) <= e) ” &&
  “ (e < (2 * m)) ” &&
  “ (((@Zlength Int) (dl)) = 100005) ” &&
  “ ((e ≠ (-1)) -> ((1 <= ((@Znth Int) (e) (tlst) ((0 : Int)))) ∧ (((@Znth Int) (e) (tlst) ((0 : Int))) <= n))) ” &&
  “ (((e ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) (e) (tlst) ((0 : Int)))) (dl) ((0 : Int))) < (0 : Int))) -> (qt < n)) ” &&
  “ (BfsCore n edges goods c Q dl) ” &&
  “ (BfsExpanded n edges Q dl (qh - 1)) ” &&
  “ (BfsBounded Q dl (((@Znth Int) (u) (dl) ((0 : Int))) + 1)) ” &&
  “ (BfsScan m edges nx tlst Q dl u e) ”
  &&  (((dist + ((Znth e tlst (0 : Int)) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i dist (Znth e tlst (0 : Int)) (0 : Int) 100005 dl)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.seg ( &( "queue_" ) ) (0 : Int) qt Q)
  ** (intArray.undef_seg ( &( "queue_" ) ) qt n)

noncomputable def bfs_type_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (a : Int) (c : Int) (dist : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) (u : Int) (e : Int) ,
forall (PreH1 : ((Znth (Znth e tlst (0 : Int)) dl (0 : Int)) < (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Int) (goods)))) (PreH10 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst)) (PreH12 : (NxtRange m nx)) (PreH13 : (ArcToRange n m tlst)) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Int) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Int) ((qh - 1)) (Q) ((0 : Int))))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : ((0 : Int) <= ((@Znth Int) (u) (dl) ((0 : Int))))) (PreH22 : (((@Znth Int) (u) (dl) ((0 : Int))) <= (n - 1))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m))) (PreH25 : (((@Zlength Int) (dl)) = 100005)) (PreH26 : ((e ≠ (-1)) -> ((1 <= ((@Znth Int) (e) (tlst) ((0 : Int)))) ∧ (((@Znth Int) (e) (tlst) ((0 : Int))) <= n)))) (PreH27 : (((e ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) (e) (tlst) ((0 : Int)))) (dl) ((0 : Int))) < (0 : Int))) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl)) (PreH29 : (BfsExpanded n edges Q dl (qh - 1))) (PreH30 : (BfsBounded Q dl (((@Znth Int) (u) (dl) ((0 : Int))) + 1))) (PreH31 : (BfsScan m edges nx tlst Q dl u e)) ,
  (intArray.full dist 100005 ((@replace_Znth Int) ((Znth e tlst (0 : Int))) (((Znth u dl (0 : Int)) + 1)) (dl)))
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.seg ( &( "queue_" ) ) (0 : Int) qt Q)
  ** (intArray.undef_seg ( &( "queue_" ) ) qt n)
|--
  “ ((Znth (Znth e tlst (0 : Int)) dl (0 : Int)) < (0 : Int)) ” &&
  “ (e ≠ (-1)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= c) ” &&
  “ (c <= 100) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (edges))) ” &&
  “ (AdjBuild n m edges hd nx tlst) ” &&
  “ (NxtRange m nx) ” &&
  “ (ArcToRange n m tlst) ” &&
  “ (1 <= qh) ” &&
  “ (qh <= qt) ” &&
  “ (qt = ((@Zlength Int) (Q))) ” &&
  “ (qt <= n) ” &&
  “ (u = ((@Znth Int) ((qh - 1)) (Q) ((0 : Int)))) ” &&
  “ (1 <= u) ” &&
  “ (u <= n) ” &&
  “ ((0 : Int) <= ((@Znth Int) (u) (dl) ((0 : Int)))) ” &&
  “ (((@Znth Int) (u) (dl) ((0 : Int))) <= (n - 1)) ” &&
  “ ((-1) <= e) ” &&
  “ (e < (2 * m)) ” &&
  “ (((@Zlength Int) (dl)) = 100005) ” &&
  “ ((e ≠ (-1)) -> ((1 <= ((@Znth Int) (e) (tlst) ((0 : Int)))) ∧ (((@Znth Int) (e) (tlst) ((0 : Int))) <= n))) ” &&
  “ (((e ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) (e) (tlst) ((0 : Int)))) (dl) ((0 : Int))) < (0 : Int))) -> (qt < n)) ” &&
  “ (BfsCore n edges goods c Q dl) ” &&
  “ (BfsExpanded n edges Q dl (qh - 1)) ” &&
  “ (BfsBounded Q dl (((@Znth Int) (u) (dl) ((0 : Int))) + 1)) ” &&
  “ (BfsScan m edges nx tlst Q dl u e) ”
  &&  (((( &( "queue_" ) ) + (qt * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "queue_" ) ) (qt + 1) n)
  ** (intArray.full dist 100005 ((@replace_Znth Int) ((Znth e tlst (0 : Int))) (((Znth u dl (0 : Int)) + 1)) (dl)))
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.seg ( &( "queue_" ) ) (0 : Int) qt Q)

noncomputable def bfs_type_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (a : Int) (c : Int) (dist : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) (u : Int) (e : Int) ,
forall (PreH1 : ((Znth (Znth e tlst (0 : Int)) dl (0 : Int)) < (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Int) (goods)))) (PreH10 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst)) (PreH12 : (NxtRange m nx)) (PreH13 : (ArcToRange n m tlst)) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Int) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Int) ((qh - 1)) (Q) ((0 : Int))))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : ((0 : Int) <= ((@Znth Int) (u) (dl) ((0 : Int))))) (PreH22 : (((@Znth Int) (u) (dl) ((0 : Int))) <= (n - 1))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m))) (PreH25 : (((@Zlength Int) (dl)) = 100005)) (PreH26 : ((e ≠ (-1)) -> ((1 <= ((@Znth Int) (e) (tlst) ((0 : Int)))) ∧ (((@Znth Int) (e) (tlst) ((0 : Int))) <= n)))) (PreH27 : (((e ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) (e) (tlst) ((0 : Int)))) (dl) ((0 : Int))) < (0 : Int))) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl)) (PreH29 : (BfsExpanded n edges Q dl (qh - 1))) (PreH30 : (BfsBounded Q dl (((@Znth Int) (u) (dl) ((0 : Int))) + 1))) (PreH31 : (BfsScan m edges nx tlst Q dl u e)) ,
  (intArray.seg ( &( "queue_" ) ) (0 : Int) (qt + 1) (Q ++ ((Znth e tlst (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "queue_" ) ) (qt + 1) n)
  ** (intArray.full dist 100005 ((@replace_Znth Int) ((Znth e tlst (0 : Int))) (((Znth u dl (0 : Int)) + 1)) (dl)))
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
|--
  “ ((Znth (Znth e tlst (0 : Int)) dl (0 : Int)) < (0 : Int)) ” &&
  “ (e ≠ (-1)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= c) ” &&
  “ (c <= 100) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (edges))) ” &&
  “ (AdjBuild n m edges hd nx tlst) ” &&
  “ (NxtRange m nx) ” &&
  “ (ArcToRange n m tlst) ” &&
  “ (1 <= qh) ” &&
  “ (qh <= qt) ” &&
  “ (qt = ((@Zlength Int) (Q))) ” &&
  “ (qt <= n) ” &&
  “ (u = ((@Znth Int) ((qh - 1)) (Q) ((0 : Int)))) ” &&
  “ (1 <= u) ” &&
  “ (u <= n) ” &&
  “ ((0 : Int) <= ((@Znth Int) (u) (dl) ((0 : Int)))) ” &&
  “ (((@Znth Int) (u) (dl) ((0 : Int))) <= (n - 1)) ” &&
  “ ((-1) <= e) ” &&
  “ (e < (2 * m)) ” &&
  “ (((@Zlength Int) (dl)) = 100005) ” &&
  “ ((e ≠ (-1)) -> ((1 <= ((@Znth Int) (e) (tlst) ((0 : Int)))) ∧ (((@Znth Int) (e) (tlst) ((0 : Int))) <= n))) ” &&
  “ (((e ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) (e) (tlst) ((0 : Int)))) (dl) ((0 : Int))) < (0 : Int))) -> (qt < n)) ” &&
  “ (BfsCore n edges goods c Q dl) ” &&
  “ (BfsExpanded n edges Q dl (qh - 1)) ” &&
  “ (BfsBounded Q dl (((@Znth Int) (u) (dl) ((0 : Int))) + 1)) ” &&
  “ (BfsScan m edges nx tlst Q dl u e) ”
  &&  (((( &( "nxt_" ) ) + (e * sizeof(INT)))) # Int |-> ((Znth e nx (0 : Int))))
  ** (intArray.missing_i ( &( "nxt_" ) ) e (0 : Int) (2 * m) nx)
  ** (intArray.seg ( &( "queue_" ) ) (0 : Int) (qt + 1) (Q ++ ((Znth e tlst (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "queue_" ) ) (qt + 1) n)
  ** (intArray.full dist 100005 ((@replace_Znth Int) ((Znth e tlst (0 : Int))) (((Znth u dl (0 : Int)) + 1)) (dl)))
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)

noncomputable def bfs_type_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (edges : (List (Int × Int))) (goods : (List Int)) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (n : Int) (a : Int) (c : Int) (dist : Int) (dl : (List Int)) (Q : (List Int)) (qh : Int) (qt : Int) (u : Int) (e : Int) ,
forall (PreH1 : ((Znth (Znth e tlst (0 : Int)) dl (0 : Int)) >= (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Int) (goods)))) (PreH10 : (m = ((@Zlength (Int × Int)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst)) (PreH12 : (NxtRange m nx)) (PreH13 : (ArcToRange n m tlst)) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Int) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Int) ((qh - 1)) (Q) ((0 : Int))))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : ((0 : Int) <= ((@Znth Int) (u) (dl) ((0 : Int))))) (PreH22 : (((@Znth Int) (u) (dl) ((0 : Int))) <= (n - 1))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m))) (PreH25 : (((@Zlength Int) (dl)) = 100005)) (PreH26 : ((e ≠ (-1)) -> ((1 <= ((@Znth Int) (e) (tlst) ((0 : Int)))) ∧ (((@Znth Int) (e) (tlst) ((0 : Int))) <= n)))) (PreH27 : (((e ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) (e) (tlst) ((0 : Int)))) (dl) ((0 : Int))) < (0 : Int))) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl)) (PreH29 : (BfsExpanded n edges Q dl (qh - 1))) (PreH30 : (BfsBounded Q dl (((@Znth Int) (u) (dl) ((0 : Int))) + 1))) (PreH31 : (BfsScan m edges nx tlst Q dl u e)) ,
  (intArray.full dist 100005 dl)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.seg ( &( "queue_" ) ) (0 : Int) qt Q)
  ** (intArray.undef_seg ( &( "queue_" ) ) qt n)
|--
  “ ((Znth (Znth e tlst (0 : Int)) dl (0 : Int)) >= (0 : Int)) ” &&
  “ (e ≠ (-1)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= c) ” &&
  “ (c <= 100) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (edges))) ” &&
  “ (AdjBuild n m edges hd nx tlst) ” &&
  “ (NxtRange m nx) ” &&
  “ (ArcToRange n m tlst) ” &&
  “ (1 <= qh) ” &&
  “ (qh <= qt) ” &&
  “ (qt = ((@Zlength Int) (Q))) ” &&
  “ (qt <= n) ” &&
  “ (u = ((@Znth Int) ((qh - 1)) (Q) ((0 : Int)))) ” &&
  “ (1 <= u) ” &&
  “ (u <= n) ” &&
  “ ((0 : Int) <= ((@Znth Int) (u) (dl) ((0 : Int)))) ” &&
  “ (((@Znth Int) (u) (dl) ((0 : Int))) <= (n - 1)) ” &&
  “ ((-1) <= e) ” &&
  “ (e < (2 * m)) ” &&
  “ (((@Zlength Int) (dl)) = 100005) ” &&
  “ ((e ≠ (-1)) -> ((1 <= ((@Znth Int) (e) (tlst) ((0 : Int)))) ∧ (((@Znth Int) (e) (tlst) ((0 : Int))) <= n))) ” &&
  “ (((e ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) (e) (tlst) ((0 : Int)))) (dl) ((0 : Int))) < (0 : Int))) -> (qt < n)) ” &&
  “ (BfsCore n edges goods c Q dl) ” &&
  “ (BfsExpanded n edges Q dl (qh - 1)) ” &&
  “ (BfsBounded Q dl (((@Znth Int) (u) (dl) ((0 : Int))) + 1)) ” &&
  “ (BfsScan m edges nx tlst Q dl u e) ”
  &&  (((( &( "nxt_" ) ) + (e * sizeof(INT)))) # Int |-> ((Znth e nx (0 : Int))))
  ** (intArray.missing_i ( &( "nxt_" ) ) e (0 : Int) (2 * m) nx)
  ** (intArray.full dist 100005 dl)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.seg ( &( "queue_" ) ) (0 : Int) qt Q)
  ** (intArray.undef_seg ( &( "queue_" ) ) qt n)

noncomputable def solver_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (dist_before : (List (List Int))) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (Pre k s tree_edges goods)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= s)) (PreH7 : (s <= k)) (PreH8 : (k <= 100)) (PreH9 : (k <= n)) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k)))) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (tree_edges)))) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH12 : (n = ((@Zlength Int) (goods)))) (PreH13 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH14 : (((@Zlength Int) (edge_u)) = m)) (PreH15 : (((@Zlength Int) (edge_v)) = m)) (PreH16 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH17 : (((@Zlength (List Int)) (dist_before)) = 105)) (PreH18 : forall (c : Int), ((((0 : Int) <= c) ∧ (c < 105)) -> (((@Zlength Int) ((Znth c dist_before __default_2))) = 100005))) ,
  ((( &( "v" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "cost" ) )) # Ptr |-> (cost))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.undef_seg ( &( "head_" ) ) 1 (n + 1))
  ** (intArray.undef_full ( &( "nxt_" ) ) (2 * m))
  ** (intArray.undef_full ( &( "to_" ) ) (2 * m))
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (dist_before : (List (List Int))) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd0 : (List Int)) (v : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (v <= n)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k)))) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= (n + 1))) (PreH20 : (((@Zlength Int) (hd0)) = (v - 1))) (PreH21 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (v - 1))) -> ((Znth j hd0 (0 : Int)) = (-1)))) (PreH22 : (((@Zlength (List Int)) (dist_before)) = 105)) (PreH23 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005))) ,
  (intArray.seg ( &( "head_" ) ) 1 (v + 1) (hd0 ++ ((-1) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "head_" ) ) (v + 1) (n + 1))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "cost" ) )) # Ptr |-> (cost))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.undef_full ( &( "nxt_" ) ) (2 * m))
  ** (intArray.undef_full ( &( "to_" ) ) (2 * m))
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)
|--
  “ ((v + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (v + 1)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (dist_before : (List (List Int))) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd0 : (List Int)) (v : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (v <= n)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k)))) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= (n + 1))) (PreH20 : (((@Zlength Int) (hd0)) = (v - 1))) (PreH21 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (v - 1))) -> ((Znth j hd0 (0 : Int)) = (-1)))) (PreH22 : (((@Zlength (List Int)) (dist_before)) = 105)) (PreH23 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005))) ,
  (intArray.seg ( &( "head_" ) ) 1 (v + 1) (hd0 ++ ((-1) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "head_" ) ) (v + 1) (n + 1))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "cost" ) )) # Ptr |-> (cost))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.undef_full ( &( "nxt_" ) ) (2 * m))
  ** (intArray.undef_full ( &( "to_" ) ) (2 * m))
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (dist_before : (List (List Int))) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd0 : (List Int)) (v : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (v <= n)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k)))) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= (n + 1))) (PreH20 : (((@Zlength Int) (hd0)) = (v - 1))) (PreH21 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (v - 1))) -> ((Znth j hd0 (0 : Int)) = (-1)))) (PreH22 : (((@Zlength (List Int)) (dist_before)) = 105)) (PreH23 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "cost" ) )) # Ptr |-> (cost))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 v hd0)
  ** (intArray.undef_seg ( &( "head_" ) ) v (n + 1))
  ** (intArray.undef_full ( &( "nxt_" ) ) (2 * m))
  ** (intArray.undef_full ( &( "to_" ) ) (2 * m))
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (dist_before : (List (List Int))) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd0 : (List Int)) (v : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (v <= n)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k)))) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= (n + 1))) (PreH20 : (((@Zlength Int) (hd0)) = (v - 1))) (PreH21 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (v - 1))) -> ((Znth j hd0 (0 : Int)) = (-1)))) (PreH22 : (((@Zlength (List Int)) (dist_before)) = 105)) (PreH23 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "cost" ) )) # Ptr |-> (cost))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 v hd0)
  ** (intArray.undef_seg ( &( "head_" ) ) v (n + 1))
  ** (intArray.undef_full ( &( "nxt_" ) ) (2 * m))
  ** (intArray.undef_full ( &( "to_" ) ) (2 * m))
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (dist_before : (List (List Int))) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd0 : (List Int)) (v : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (v > n)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k)))) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= (n + 1))) (PreH20 : (((@Zlength Int) (hd0)) = (v - 1))) (PreH21 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (v - 1))) -> ((Znth j hd0 (0 : Int)) = (-1)))) (PreH22 : (((@Zlength (List Int)) (dist_before)) = 105)) (PreH23 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "cost" ) )) # Ptr |-> (cost))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 v hd0)
  ** (intArray.undef_seg ( &( "head_" ) ) v (n + 1))
  ** (intArray.undef_full ( &( "nxt_" ) ) (2 * m))
  ** (intArray.undef_full ( &( "to_" ) ) (2 * m))
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (dist_before : (List (List Int))) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < m)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k)))) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u (0 : Int))) ∧ ((Znth i edge_u (0 : Int)) <= n)) ∧ (1 <= (Znth i edge_v (0 : Int)))) ∧ ((Znth i edge_v (0 : Int)) <= n)))) (PreH21 : (((@Zlength Int) (hd)) = n)) (PreH22 : (((@Zlength Int) (nx)) = (2 * i))) (PreH23 : (((@Zlength Int) (tlst)) = (2 * i))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst)) (PreH25 : (NxtRange i nx)) (PreH26 : (ArcToRange n i tlst)) (PreH27 : (((@Zlength (List Int)) (dist_before)) = 105)) (PreH28 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005))) ,
  ((( &( "e" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "cost" ) )) # Ptr |-> (cost))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.seg ( &( "nxt_" ) ) (0 : Int) (2 * i) nx)
  ** (intArray.undef_seg ( &( "nxt_" ) ) (2 * i) (2 * m))
  ** (intArray.seg ( &( "to_" ) ) (0 : Int) (2 * i) tlst)
  ** (intArray.undef_seg ( &( "to_" ) ) (2 * i) (2 * m))
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)
|--
  “ ((2 * i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * i)) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (dist_before : (List (List Int))) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < m)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k)))) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u (0 : Int))) ∧ ((Znth i edge_u (0 : Int)) <= n)) ∧ (1 <= (Znth i edge_v (0 : Int)))) ∧ ((Znth i edge_v (0 : Int)) <= n)))) (PreH21 : (((@Zlength Int) (hd)) = n)) (PreH22 : (((@Zlength Int) (nx)) = (2 * i))) (PreH23 : (((@Zlength Int) (tlst)) = (2 * i))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst)) (PreH25 : (NxtRange i nx)) (PreH26 : (ArcToRange n i tlst)) (PreH27 : (((@Zlength (List Int)) (dist_before)) = 105)) (PreH28 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005))) ,
  ((( &( "e" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "cost" ) )) # Ptr |-> (cost))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.seg ( &( "nxt_" ) ) (0 : Int) (2 * i) nx)
  ** (intArray.undef_seg ( &( "nxt_" ) ) (2 * i) (2 * m))
  ** (intArray.seg ( &( "to_" ) ) (0 : Int) (2 * i) tlst)
  ** (intArray.undef_seg ( &( "to_" ) ) (2 * i) (2 * m))
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (dist_before : (List (List Int))) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < m)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k)))) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u (0 : Int))) ∧ ((Znth i edge_u (0 : Int)) <= n)) ∧ (1 <= (Znth i edge_v (0 : Int)))) ∧ ((Znth i edge_v (0 : Int)) <= n)))) (PreH21 : (((@Zlength Int) (hd)) = n)) (PreH22 : (((@Zlength Int) (nx)) = (2 * i))) (PreH23 : (((@Zlength Int) (tlst)) = (2 * i))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst)) (PreH25 : (NxtRange i nx)) (PreH26 : (ArcToRange n i tlst)) (PreH27 : (((@Zlength (List Int)) (dist_before)) = 105)) (PreH28 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005))) ,
  (intArray.seg ( &( "head_" ) ) 1 (n + 1) ((@replace_Znth Int) (((Znth i edge_u (0 : Int)) - 1)) ((2 * i)) (hd)))
  ** (intArray.full eu m edge_u)
  ** (intArray.seg ( &( "nxt_" ) ) (0 : Int) ((2 * i) + 1) (nx ++ ((Znth ((Znth i edge_u (0 : Int)) - 1) hd (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "nxt_" ) ) ((2 * i) + 1) (2 * m))
  ** (intArray.seg ( &( "to_" ) ) (0 : Int) ((2 * i) + 1) (tlst ++ ((Znth i edge_v (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "to_" ) ) ((2 * i) + 1) (2 * m))
  ** (intArray.full ev m edge_v)
  ** ((( &( "e" ) )) # Int |-> ((2 * i)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "cost" ) )) # Ptr |-> (cost))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)
|--
  “ (((2 * i) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * i) + 1)) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (dist_before : (List (List Int))) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < m)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k)))) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u (0 : Int))) ∧ ((Znth i edge_u (0 : Int)) <= n)) ∧ (1 <= (Znth i edge_v (0 : Int)))) ∧ ((Znth i edge_v (0 : Int)) <= n)))) (PreH21 : (((@Zlength Int) (hd)) = n)) (PreH22 : (((@Zlength Int) (nx)) = (2 * i))) (PreH23 : (((@Zlength Int) (tlst)) = (2 * i))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst)) (PreH25 : (NxtRange i nx)) (PreH26 : (ArcToRange n i tlst)) (PreH27 : (((@Zlength (List Int)) (dist_before)) = 105)) (PreH28 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005))) ,
  (intArray.seg ( &( "head_" ) ) 1 (n + 1) ((@replace_Znth Int) (((Znth i edge_u (0 : Int)) - 1)) ((2 * i)) (hd)))
  ** (intArray.full eu m edge_u)
  ** (intArray.seg ( &( "nxt_" ) ) (0 : Int) ((2 * i) + 1) (nx ++ ((Znth ((Znth i edge_u (0 : Int)) - 1) hd (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "nxt_" ) ) ((2 * i) + 1) (2 * m))
  ** (intArray.seg ( &( "to_" ) ) (0 : Int) ((2 * i) + 1) (tlst ++ ((Znth i edge_v (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "to_" ) ) ((2 * i) + 1) (2 * m))
  ** (intArray.full ev m edge_v)
  ** ((( &( "e" ) )) # Int |-> ((2 * i)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "cost" ) )) # Ptr |-> (cost))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (dist_before : (List (List Int))) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < m)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k)))) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u (0 : Int))) ∧ ((Znth i edge_u (0 : Int)) <= n)) ∧ (1 <= (Znth i edge_v (0 : Int)))) ∧ ((Znth i edge_v (0 : Int)) <= n)))) (PreH21 : (((@Zlength Int) (hd)) = n)) (PreH22 : (((@Zlength Int) (nx)) = (2 * i))) (PreH23 : (((@Zlength Int) (tlst)) = (2 * i))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst)) (PreH25 : (NxtRange i nx)) (PreH26 : (ArcToRange n i tlst)) (PreH27 : (((@Zlength (List Int)) (dist_before)) = 105)) (PreH28 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005))) ,
  (intArray.seg ( &( "to_" ) ) (0 : Int) (((2 * i) + 1) + 1) ((tlst ++ ((Znth i edge_v (0 : Int)) :: (@List.nil Int))) ++ ((Znth i edge_u (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "to_" ) ) (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.full eu m edge_u)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) ((@replace_Znth Int) (((Znth i edge_u (0 : Int)) - 1)) ((2 * i)) (hd)))
  ** (intArray.seg ( &( "nxt_" ) ) (0 : Int) ((2 * i) + 1) (nx ++ ((Znth ((Znth i edge_u (0 : Int)) - 1) hd (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "nxt_" ) ) ((2 * i) + 1) (2 * m))
  ** (intArray.full ev m edge_v)
  ** ((( &( "e" ) )) # Int |-> ((2 * i)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "cost" ) )) # Ptr |-> (cost))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)
|--
  “ (((2 * i) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * i) + 1)) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (dist_before : (List (List Int))) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < m)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k)))) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u (0 : Int))) ∧ ((Znth i edge_u (0 : Int)) <= n)) ∧ (1 <= (Znth i edge_v (0 : Int)))) ∧ ((Znth i edge_v (0 : Int)) <= n)))) (PreH21 : (((@Zlength Int) (hd)) = n)) (PreH22 : (((@Zlength Int) (nx)) = (2 * i))) (PreH23 : (((@Zlength Int) (tlst)) = (2 * i))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst)) (PreH25 : (NxtRange i nx)) (PreH26 : (ArcToRange n i tlst)) (PreH27 : (((@Zlength (List Int)) (dist_before)) = 105)) (PreH28 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005))) ,
  (intArray.seg ( &( "to_" ) ) (0 : Int) (((2 * i) + 1) + 1) ((tlst ++ ((Znth i edge_v (0 : Int)) :: (@List.nil Int))) ++ ((Znth i edge_u (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "to_" ) ) (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.full eu m edge_u)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) ((@replace_Znth Int) (((Znth i edge_u (0 : Int)) - 1)) ((2 * i)) (hd)))
  ** (intArray.seg ( &( "nxt_" ) ) (0 : Int) ((2 * i) + 1) (nx ++ ((Znth ((Znth i edge_u (0 : Int)) - 1) hd (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "nxt_" ) ) ((2 * i) + 1) (2 * m))
  ** (intArray.full ev m edge_v)
  ** ((( &( "e" ) )) # Int |-> ((2 * i)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "cost" ) )) # Ptr |-> (cost))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (dist_before : (List (List Int))) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < m)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k)))) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u (0 : Int))) ∧ ((Znth i edge_u (0 : Int)) <= n)) ∧ (1 <= (Znth i edge_v (0 : Int)))) ∧ ((Znth i edge_v (0 : Int)) <= n)))) (PreH21 : (((@Zlength Int) (hd)) = n)) (PreH22 : (((@Zlength Int) (nx)) = (2 * i))) (PreH23 : (((@Zlength Int) (tlst)) = (2 * i))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst)) (PreH25 : (NxtRange i nx)) (PreH26 : (ArcToRange n i tlst)) (PreH27 : (((@Zlength (List Int)) (dist_before)) = 105)) (PreH28 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005))) ,
  (intArray.full ev m edge_v)
  ** (intArray.seg ( &( "nxt_" ) ) (0 : Int) (((2 * i) + 1) + 1) ((nx ++ ((Znth ((Znth i edge_u (0 : Int)) - 1) hd (0 : Int)) :: (@List.nil Int))) ++ ((Znth ((Znth i edge_v (0 : Int)) - 1) ((@replace_Znth Int) (((Znth i edge_u (0 : Int)) - 1)) ((2 * i)) (hd)) (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "nxt_" ) ) (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) ((@replace_Znth Int) (((Znth i edge_u (0 : Int)) - 1)) ((2 * i)) (hd)))
  ** (intArray.seg ( &( "to_" ) ) (0 : Int) (((2 * i) + 1) + 1) ((tlst ++ ((Znth i edge_v (0 : Int)) :: (@List.nil Int))) ++ ((Znth i edge_u (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "to_" ) ) (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.full eu m edge_u)
  ** ((( &( "e" ) )) # Int |-> ((2 * i)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "cost" ) )) # Ptr |-> (cost))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)
|--
  “ (((2 * i) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * i) + 1)) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (dist_before : (List (List Int))) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < m)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k)))) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u (0 : Int))) ∧ ((Znth i edge_u (0 : Int)) <= n)) ∧ (1 <= (Znth i edge_v (0 : Int)))) ∧ ((Znth i edge_v (0 : Int)) <= n)))) (PreH21 : (((@Zlength Int) (hd)) = n)) (PreH22 : (((@Zlength Int) (nx)) = (2 * i))) (PreH23 : (((@Zlength Int) (tlst)) = (2 * i))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst)) (PreH25 : (NxtRange i nx)) (PreH26 : (ArcToRange n i tlst)) (PreH27 : (((@Zlength (List Int)) (dist_before)) = 105)) (PreH28 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005))) ,
  (intArray.full ev m edge_v)
  ** (intArray.seg ( &( "nxt_" ) ) (0 : Int) (((2 * i) + 1) + 1) ((nx ++ ((Znth ((Znth i edge_u (0 : Int)) - 1) hd (0 : Int)) :: (@List.nil Int))) ++ ((Znth ((Znth i edge_v (0 : Int)) - 1) ((@replace_Znth Int) (((Znth i edge_u (0 : Int)) - 1)) ((2 * i)) (hd)) (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "nxt_" ) ) (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) ((@replace_Znth Int) (((Znth i edge_u (0 : Int)) - 1)) ((2 * i)) (hd)))
  ** (intArray.seg ( &( "to_" ) ) (0 : Int) (((2 * i) + 1) + 1) ((tlst ++ ((Znth i edge_v (0 : Int)) :: (@List.nil Int))) ++ ((Znth i edge_u (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "to_" ) ) (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.full eu m edge_u)
  ** ((( &( "e" ) )) # Int |-> ((2 * i)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "cost" ) )) # Ptr |-> (cost))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (dist_before : (List (List Int))) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < m)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k)))) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u (0 : Int))) ∧ ((Znth i edge_u (0 : Int)) <= n)) ∧ (1 <= (Znth i edge_v (0 : Int)))) ∧ ((Znth i edge_v (0 : Int)) <= n)))) (PreH21 : (((@Zlength Int) (hd)) = n)) (PreH22 : (((@Zlength Int) (nx)) = (2 * i))) (PreH23 : (((@Zlength Int) (tlst)) = (2 * i))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst)) (PreH25 : (NxtRange i nx)) (PreH26 : (ArcToRange n i tlst)) (PreH27 : (((@Zlength (List Int)) (dist_before)) = 105)) (PreH28 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005))) ,
  (intArray.seg ( &( "head_" ) ) 1 (n + 1) ((@replace_Znth Int) (((Znth i edge_v (0 : Int)) - 1)) (((2 * i) + 1)) (((@replace_Znth Int) (((Znth i edge_u (0 : Int)) - 1)) ((2 * i)) (hd)))))
  ** (intArray.full ev m edge_v)
  ** (intArray.seg ( &( "nxt_" ) ) (0 : Int) (((2 * i) + 1) + 1) ((nx ++ ((Znth ((Znth i edge_u (0 : Int)) - 1) hd (0 : Int)) :: (@List.nil Int))) ++ ((Znth ((Znth i edge_v (0 : Int)) - 1) ((@replace_Znth Int) (((Znth i edge_u (0 : Int)) - 1)) ((2 * i)) (hd)) (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "nxt_" ) ) (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.seg ( &( "to_" ) ) (0 : Int) (((2 * i) + 1) + 1) ((tlst ++ ((Znth i edge_v (0 : Int)) :: (@List.nil Int))) ++ ((Znth i edge_u (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "to_" ) ) (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.full eu m edge_u)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "cost" ) )) # Ptr |-> (cost))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (dist_before : (List (List Int))) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < m)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k)))) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u (0 : Int))) ∧ ((Znth i edge_u (0 : Int)) <= n)) ∧ (1 <= (Znth i edge_v (0 : Int)))) ∧ ((Znth i edge_v (0 : Int)) <= n)))) (PreH21 : (((@Zlength Int) (hd)) = n)) (PreH22 : (((@Zlength Int) (nx)) = (2 * i))) (PreH23 : (((@Zlength Int) (tlst)) = (2 * i))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst)) (PreH25 : (NxtRange i nx)) (PreH26 : (ArcToRange n i tlst)) (PreH27 : (((@Zlength (List Int)) (dist_before)) = 105)) (PreH28 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005))) ,
  (intArray.seg ( &( "head_" ) ) 1 (n + 1) ((@replace_Znth Int) (((Znth i edge_v (0 : Int)) - 1)) (((2 * i) + 1)) (((@replace_Znth Int) (((Znth i edge_u (0 : Int)) - 1)) ((2 * i)) (hd)))))
  ** (intArray.full ev m edge_v)
  ** (intArray.seg ( &( "nxt_" ) ) (0 : Int) (((2 * i) + 1) + 1) ((nx ++ ((Znth ((Znth i edge_u (0 : Int)) - 1) hd (0 : Int)) :: (@List.nil Int))) ++ ((Znth ((Znth i edge_v (0 : Int)) - 1) ((@replace_Znth Int) (((Znth i edge_u (0 : Int)) - 1)) ((2 * i)) (hd)) (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "nxt_" ) ) (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.seg ( &( "to_" ) ) (0 : Int) (((2 * i) + 1) + 1) ((tlst ++ ((Znth i edge_v (0 : Int)) :: (@List.nil Int))) ++ ((Znth i edge_u (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "to_" ) ) (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.full eu m edge_u)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "cost" ) )) # Ptr |-> (cost))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (dist_before : (List (List Int))) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i >= m)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k)))) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u (0 : Int))) ∧ ((Znth i edge_u (0 : Int)) <= n)) ∧ (1 <= (Znth i edge_v (0 : Int)))) ∧ ((Znth i edge_v (0 : Int)) <= n)))) (PreH21 : (((@Zlength Int) (hd)) = n)) (PreH22 : (((@Zlength Int) (nx)) = (2 * i))) (PreH23 : (((@Zlength Int) (tlst)) = (2 * i))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst)) (PreH25 : (NxtRange i nx)) (PreH26 : (ArcToRange n i tlst)) (PreH27 : (((@Zlength (List Int)) (dist_before)) = 105)) (PreH28 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005))) ,
  ((( &( "c" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "cost" ) )) # Ptr |-> (cost))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.seg ( &( "nxt_" ) ) (0 : Int) (2 * i) nx)
  ** (intArray.undef_seg ( &( "nxt_" ) ) (2 * i) (2 * m))
  ** (intArray.seg ( &( "to_" ) ) (0 : Int) (2 * i) tlst)
  ** (intArray.undef_seg ( &( "to_" ) ) (2 * i) (2 * m))
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (c : Int) (dist_after : (List Int)) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (((@Zlength Int) (dist_after)) = 100005)) (PreH2 : (BfsRowResult n tree_edges goods c dist_after)) (PreH3 : (Pre k s tree_edges goods)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 100000)) (PreH8 : (1 <= s)) (PreH9 : (s <= k)) (PreH10 : (k <= 100)) (PreH11 : (k <= n)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k)))) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH14 : (n = ((@Zlength Int) (goods)))) (PreH15 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH16 : (((@Zlength Int) (edge_u)) = m)) (PreH17 : (((@Zlength Int) (edge_v)) = m)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH19 : (1 <= c)) (PreH20 : (c <= k)) (PreH21 : (((@Zlength Int) (hd)) = n)) (PreH22 : (((@Zlength Int) (nx)) = (2 * m))) (PreH23 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH24 : (AdjBuild n m tree_edges hd nx tlst)) (PreH25 : (NxtRange m nx)) (PreH26 : (ArcToRange n m tlst)) (PreH27 : (((@Zlength (List Int)) (rows)) = 105)) (PreH28 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH29 : (BfsRows n tree_edges goods rows c)) ,
  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.full ((( &( "dist_" ) ) + (c * (sizeof(INT) * 100005))) + ((0 : Int) * sizeof(INT))) 100005 dist_after)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "cost" ) )) # Ptr |-> (cost))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.missing_i ( &( "dist_" ) ) c (0 : Int) 105 100005 rows)
|--
  “ ((c + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (c + 1)) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (c : Int) (dist_after : (List Int)) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (((@Zlength Int) (dist_after)) = 100005)) (PreH2 : (BfsRowResult n tree_edges goods c dist_after)) (PreH3 : (Pre k s tree_edges goods)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 100000)) (PreH8 : (1 <= s)) (PreH9 : (s <= k)) (PreH10 : (k <= 100)) (PreH11 : (k <= n)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k)))) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH14 : (n = ((@Zlength Int) (goods)))) (PreH15 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH16 : (((@Zlength Int) (edge_u)) = m)) (PreH17 : (((@Zlength Int) (edge_v)) = m)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH19 : (1 <= c)) (PreH20 : (c <= k)) (PreH21 : (((@Zlength Int) (hd)) = n)) (PreH22 : (((@Zlength Int) (nx)) = (2 * m))) (PreH23 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH24 : (AdjBuild n m tree_edges hd nx tlst)) (PreH25 : (NxtRange m nx)) (PreH26 : (ArcToRange n m tlst)) (PreH27 : (((@Zlength (List Int)) (rows)) = 105)) (PreH28 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH29 : (BfsRows n tree_edges goods rows c)) ,
  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.full ((( &( "dist_" ) ) + (c * (sizeof(INT) * 100005))) + ((0 : Int) * sizeof(INT))) 100005 dist_after)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "cost" ) )) # Ptr |-> (cost))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.missing_i ( &( "dist_" ) ) c (0 : Int) 105 100005 rows)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (c : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (Pre k s tree_edges goods)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= s)) (PreH7 : (s <= k)) (PreH8 : (k <= 100)) (PreH9 : (k <= n)) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k)))) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH12 : (n = ((@Zlength Int) (goods)))) (PreH13 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH14 : (((@Zlength Int) (edge_u)) = m)) (PreH15 : (((@Zlength Int) (edge_v)) = m)) (PreH16 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH17 : (1 <= c)) (PreH18 : (c <= k)) (PreH19 : (((@Zlength Int) (hd)) = n)) (PreH20 : (((@Zlength Int) (nx)) = (2 * m))) (PreH21 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH22 : (AdjBuild n m tree_edges hd nx tlst)) (PreH23 : (NxtRange m nx)) (PreH24 : (ArcToRange n m tlst)) (PreH25 : (((@Zlength (List Int)) (rows)) = 105)) (PreH26 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH27 : (BfsRows n tree_edges goods rows c)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "cost" ) )) # Ptr |-> (cost))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.missing_i ( &( "dist_" ) ) c (0 : Int) 105 100005 rows)
  ** (intArray.full ((( &( "dist_" ) ) + (c * (sizeof(INT) * 100005))) + ((0 : Int) * sizeof(INT))) 100005 (Znth c rows __default_2))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (c : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (c > k)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k)))) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH18 : (1 <= c)) (PreH19 : (c <= (k + 1))) (PreH20 : (((@Zlength Int) (hd)) = n)) (PreH21 : (((@Zlength Int) (nx)) = (2 * m))) (PreH22 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH23 : (AdjBuild n m tree_edges hd nx tlst)) (PreH24 : (NxtRange m nx)) (PreH25 : (ArcToRange n m tlst)) (PreH26 : (((@Zlength (List Int)) (rows)) = 105)) (PreH27 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows c)) ,
  ((( &( "v" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "cost" ) )) # Ptr |-> (cost))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 rows)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (out : (List Int)) (v : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (v > n)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k)))) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH18 : (v = 1)) (PreH19 : (((@Zlength Int) (out)) = (0 : Int))) (PreH20 : (((@Zlength Int) (hd)) = n)) (PreH21 : (((@Zlength Int) (nx)) = (2 * m))) (PreH22 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH23 : (((@Zlength (List Int)) (rows)) = 105)) (PreH24 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH25 : (BfsRows n tree_edges goods rows (k + 1))) (PreH26 : (OutPrefix n s tree_edges goods out (v - 1))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "cost" ) )) # Ptr |-> (cost))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.seg cost 1 v out)
  ** (int64Array.undef_seg cost v (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 rows)
|--
  “ False ”

noncomputable def solver_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (out : (List Int)) (v : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (v <= n)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k)))) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH18 : (v = 1)) (PreH19 : (((@Zlength Int) (out)) = (0 : Int))) (PreH20 : (((@Zlength Int) (hd)) = n)) (PreH21 : (((@Zlength Int) (nx)) = (2 * m))) (PreH22 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH23 : (((@Zlength (List Int)) (rows)) = 105)) (PreH24 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH25 : (BfsRows n tree_edges goods rows (k + 1))) (PreH26 : (OutPrefix n s tree_edges goods out (v - 1))) ,
  ((( &( "c" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "cost" ) )) # Ptr |-> (cost))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.seg cost 1 v out)
  ** (int64Array.undef_seg cost v (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 rows)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (out : (List Int)) (tmpl : (List Int)) (v : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (v <= n)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k)))) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH18 : (2 <= v)) (PreH19 : (v <= (n + 1))) (PreH20 : (((@Zlength Int) (out)) = (v - 1))) (PreH21 : (((@Zlength Int) (hd)) = n)) (PreH22 : (((@Zlength Int) (nx)) = (2 * m))) (PreH23 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH24 : (((@Zlength (List Int)) (rows)) = 105)) (PreH25 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH26 : (BfsRows n tree_edges goods rows (k + 1))) (PreH27 : (OutPrefix n s tree_edges goods out (v - 1))) (PreH28 : (((@Zlength Int) (tmpl)) = k)) ,
  ((( &( "c" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "cost" ) )) # Ptr |-> (cost))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.seg cost 1 v out)
  ** (int64Array.undef_seg cost v (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.full ( &( "tmp_" ) ) k tmpl)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 rows)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (out : (List Int)) (tp : (List Int)) (v : Int) (c : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (c <= k)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k)))) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Int) (out)) = (v - 1))) (PreH21 : (1 <= c)) (PreH22 : (c <= (k + 1))) (PreH23 : (((@Zlength Int) (hd)) = n)) (PreH24 : (((@Zlength Int) (nx)) = (2 * m))) (PreH25 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH26 : (((@Zlength (List Int)) (rows)) = 105)) (PreH27 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1))) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1))) (PreH30 : (((@Zlength Int) (tp)) = (c - 1))) (PreH31 : (TmpPrefix n tree_edges goods v tp (c - 1))) ,
  (intArray.seg ( &( "tmp_" ) ) (0 : Int) ((c - 1) + 1) (tp ++ (((@Znth Int) (v) ((Znth c rows __default_2)) ((0 : Int))) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "tmp_" ) ) ((c - 1) + 1) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 rows)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "cost" ) )) # Ptr |-> (cost))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.seg cost 1 v out)
  ** (int64Array.undef_seg cost v (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
|--
  “ ((c + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (c + 1)) ”

noncomputable def solver_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (out : (List Int)) (tp : (List Int)) (v : Int) (c : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (c <= k)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k)))) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Int) (out)) = (v - 1))) (PreH21 : (1 <= c)) (PreH22 : (c <= (k + 1))) (PreH23 : (((@Zlength Int) (hd)) = n)) (PreH24 : (((@Zlength Int) (nx)) = (2 * m))) (PreH25 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH26 : (((@Zlength (List Int)) (rows)) = 105)) (PreH27 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1))) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1))) (PreH30 : (((@Zlength Int) (tp)) = (c - 1))) (PreH31 : (TmpPrefix n tree_edges goods v tp (c - 1))) ,
  (intArray.seg ( &( "tmp_" ) ) (0 : Int) ((c - 1) + 1) (tp ++ (((@Znth Int) (v) ((Znth c rows __default_2)) ((0 : Int))) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "tmp_" ) ) ((c - 1) + 1) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 rows)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "cost" ) )) # Ptr |-> (cost))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.seg cost 1 v out)
  ** (int64Array.undef_seg cost v (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (out : (List Int)) (tp : (List Int)) (v : Int) (c : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (c <= k)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k)))) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Int) (out)) = (v - 1))) (PreH21 : (1 <= c)) (PreH22 : (c <= (k + 1))) (PreH23 : (((@Zlength Int) (hd)) = n)) (PreH24 : (((@Zlength Int) (nx)) = (2 * m))) (PreH25 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH26 : (((@Zlength (List Int)) (rows)) = 105)) (PreH27 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1))) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1))) (PreH30 : (((@Zlength Int) (tp)) = (c - 1))) (PreH31 : (TmpPrefix n tree_edges goods v tp (c - 1))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "cost" ) )) # Ptr |-> (cost))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.seg cost 1 v out)
  ** (int64Array.undef_seg cost v (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.seg ( &( "tmp_" ) ) (0 : Int) (c - 1) tp)
  ** (intArray.undef_seg ( &( "tmp_" ) ) (c - 1) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 rows)
|--
  “ ((c - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (c - 1)) ”

noncomputable def solver_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (out : (List Int)) (tp : (List Int)) (v : Int) (c : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (c <= k)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k)))) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Int) (out)) = (v - 1))) (PreH21 : (1 <= c)) (PreH22 : (c <= (k + 1))) (PreH23 : (((@Zlength Int) (hd)) = n)) (PreH24 : (((@Zlength Int) (nx)) = (2 * m))) (PreH25 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH26 : (((@Zlength (List Int)) (rows)) = 105)) (PreH27 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1))) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1))) (PreH30 : (((@Zlength Int) (tp)) = (c - 1))) (PreH31 : (TmpPrefix n tree_edges goods v tp (c - 1))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "cost" ) )) # Ptr |-> (cost))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.seg cost 1 v out)
  ** (int64Array.undef_seg cost v (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.seg ( &( "tmp_" ) ) (0 : Int) (c - 1) tp)
  ** (intArray.undef_seg ( &( "tmp_" ) ) (c - 1) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 rows)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (out : (List Int)) (tp : (List Int)) (v : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (Pre k s tree_edges goods)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= s)) (PreH7 : (s <= k)) (PreH8 : (k <= 100)) (PreH9 : (k <= n)) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k)))) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH12 : (n = ((@Zlength Int) (goods)))) (PreH13 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH14 : (((@Zlength Int) (edge_u)) = m)) (PreH15 : (((@Zlength Int) (edge_v)) = m)) (PreH16 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH17 : (1 <= v)) (PreH18 : (v <= n)) (PreH19 : (((@Zlength Int) (out)) = (v - 1))) (PreH20 : (((@Zlength Int) (hd)) = n)) (PreH21 : (((@Zlength Int) (nx)) = (2 * m))) (PreH22 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH23 : (((@Zlength (List Int)) (rows)) = 105)) (PreH24 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH25 : (BfsRows n tree_edges goods rows (k + 1))) (PreH26 : (OutPrefix n s tree_edges goods out (v - 1))) (PreH27 : (TmpPrefix n tree_edges goods v tp k)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "cost" ) )) # Ptr |-> (cost))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.seg cost 1 v out)
  ** (int64Array.undef_seg cost v (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.full (( &( "tmp_" ) ) + ((0 : Int) * sizeof(INT))) k tp)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 rows)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (out : (List Int)) (tp : (List Int)) (v : Int) (l1 : (List Int)) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (Permutation tp l1)) (PreH2 : (mono_nondec l1)) (PreH3 : (Pre k s tree_edges goods)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 100000)) (PreH8 : (1 <= s)) (PreH9 : (s <= k)) (PreH10 : (k <= 100)) (PreH11 : (k <= n)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k)))) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH14 : (n = ((@Zlength Int) (goods)))) (PreH15 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH16 : (((@Zlength Int) (edge_u)) = m)) (PreH17 : (((@Zlength Int) (edge_v)) = m)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH19 : (1 <= v)) (PreH20 : (v <= n)) (PreH21 : (((@Zlength Int) (out)) = (v - 1))) (PreH22 : (((@Zlength Int) (hd)) = n)) (PreH23 : (((@Zlength Int) (nx)) = (2 * m))) (PreH24 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH25 : (((@Zlength (List Int)) (rows)) = 105)) (PreH26 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH27 : (BfsRows n tree_edges goods rows (k + 1))) (PreH28 : (OutPrefix n s tree_edges goods out (v - 1))) (PreH29 : (TmpPrefix n tree_edges goods v tp k)) ,
  ((( &( "sum" ) )) # Int64 |->_)
  ** (intArray.full (( &( "tmp_" ) ) + ((0 : Int) * sizeof(INT))) k l1)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "cost" ) )) # Ptr |-> (cost))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.seg cost 1 v out)
  ** (int64Array.undef_seg cost v (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 rows)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (out : (List Int)) (tp : (List Int)) (v : Int) (l1 : (List Int)) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (Permutation tp l1)) (PreH2 : (mono_nondec l1)) (PreH3 : (Pre k s tree_edges goods)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 100000)) (PreH8 : (1 <= s)) (PreH9 : (s <= k)) (PreH10 : (k <= 100)) (PreH11 : (k <= n)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k)))) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH14 : (n = ((@Zlength Int) (goods)))) (PreH15 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH16 : (((@Zlength Int) (edge_u)) = m)) (PreH17 : (((@Zlength Int) (edge_v)) = m)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH19 : (1 <= v)) (PreH20 : (v <= n)) (PreH21 : (((@Zlength Int) (out)) = (v - 1))) (PreH22 : (((@Zlength Int) (hd)) = n)) (PreH23 : (((@Zlength Int) (nx)) = (2 * m))) (PreH24 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH25 : (((@Zlength (List Int)) (rows)) = 105)) (PreH26 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH27 : (BfsRows n tree_edges goods rows (k + 1))) (PreH28 : (OutPrefix n s tree_edges goods out (v - 1))) (PreH29 : (TmpPrefix n tree_edges goods v tp k)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "sum" ) )) # Int64 |-> ((0 : Int)))
  ** (intArray.full (( &( "tmp_" ) ) + ((0 : Int) * sizeof(INT))) k l1)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "cost" ) )) # Ptr |-> (cost))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.seg cost 1 v out)
  ** (int64Array.undef_seg cost v (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 rows)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (out : (List Int)) (l1 : (List Int)) (v : Int) (i : Int) (tp0 : (List Int)) (sum : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < s)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k)))) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Int) (out)) = (v - 1))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= s)) (PreH23 : (((@Zlength Int) (hd)) = n)) (PreH24 : (((@Zlength Int) (nx)) = (2 * m))) (PreH25 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH26 : (((@Zlength (List Int)) (rows)) = 105)) (PreH27 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1))) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1))) (PreH30 : (((@Zlength Int) (l1)) = k)) (PreH31 : (mono_nondec l1)) (PreH32 : (((@Zlength Int) (tp0)) = k)) (PreH33 : (TmpPrefix n tree_edges goods v tp0 k)) (PreH34 : (Permutation tp0 l1)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < k)) -> (((0 : Int) <= (Znth j l1 (0 : Int))) ∧ ((Znth j l1 (0 : Int)) <= (n - 1))))) (PreH36 : (sum = (ZSum (((@sublist Int) ((0 : Int)) (i) (l1)))))) ,
  (intArray.full ( &( "tmp_" ) ) k l1)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "cost" ) )) # Ptr |-> (cost))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int64 |-> ((sum + (Znth i l1 (0 : Int)))))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.seg cost 1 v out)
  ** (int64Array.undef_seg cost v (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 rows)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (out : (List Int)) (l1 : (List Int)) (v : Int) (i : Int) (tp0 : (List Int)) (sum : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < s)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k)))) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Int) (out)) = (v - 1))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= s)) (PreH23 : (((@Zlength Int) (hd)) = n)) (PreH24 : (((@Zlength Int) (nx)) = (2 * m))) (PreH25 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH26 : (((@Zlength (List Int)) (rows)) = 105)) (PreH27 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1))) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1))) (PreH30 : (((@Zlength Int) (l1)) = k)) (PreH31 : (mono_nondec l1)) (PreH32 : (((@Zlength Int) (tp0)) = k)) (PreH33 : (TmpPrefix n tree_edges goods v tp0 k)) (PreH34 : (Permutation tp0 l1)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < k)) -> (((0 : Int) <= (Znth j l1 (0 : Int))) ∧ ((Znth j l1 (0 : Int)) <= (n - 1))))) (PreH36 : (sum = (ZSum (((@sublist Int) ((0 : Int)) (i) (l1)))))) ,
  (intArray.full ( &( "tmp_" ) ) k l1)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "cost" ) )) # Ptr |-> (cost))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int64 |-> ((sum + (Znth i l1 (0 : Int)))))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.seg cost 1 v out)
  ** (int64Array.undef_seg cost v (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 rows)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (out : (List Int)) (l1 : (List Int)) (v : Int) (i : Int) (tp0 : (List Int)) (sum : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < s)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k)))) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Int) (out)) = (v - 1))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= s)) (PreH23 : (((@Zlength Int) (hd)) = n)) (PreH24 : (((@Zlength Int) (nx)) = (2 * m))) (PreH25 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH26 : (((@Zlength (List Int)) (rows)) = 105)) (PreH27 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1))) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1))) (PreH30 : (((@Zlength Int) (l1)) = k)) (PreH31 : (mono_nondec l1)) (PreH32 : (((@Zlength Int) (tp0)) = k)) (PreH33 : (TmpPrefix n tree_edges goods v tp0 k)) (PreH34 : (Permutation tp0 l1)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < k)) -> (((0 : Int) <= (Znth j l1 (0 : Int))) ∧ ((Znth j l1 (0 : Int)) <= (n - 1))))) (PreH36 : (sum = (ZSum (((@sublist Int) ((0 : Int)) (i) (l1)))))) ,
  (intArray.full ( &( "tmp_" ) ) k l1)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "cost" ) )) # Ptr |-> (cost))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int64 |-> (sum))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.seg cost 1 v out)
  ** (int64Array.undef_seg cost v (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 rows)
|--
  “ ((sum + (Znth i l1 (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (sum + (Znth i l1 (0 : Int)))) ”
) ∨
(
forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (out : (List Int)) (l1 : (List Int)) (v : Int) (i : Int) (tp0 : (List Int)) (sum : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < s)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k)))) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Int) (out)) = (v - 1))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= s)) (PreH23 : (((@Zlength Int) (hd)) = n)) (PreH24 : (((@Zlength Int) (nx)) = (2 * m))) (PreH25 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH26 : (((@Zlength (List Int)) (rows)) = 105)) (PreH27 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1))) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1))) (PreH30 : (((@Zlength Int) (l1)) = k)) (PreH31 : (mono_nondec l1)) (PreH32 : (((@Zlength Int) (tp0)) = k)) (PreH33 : (TmpPrefix n tree_edges goods v tp0 k)) (PreH34 : (Permutation tp0 l1)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < k)) -> (((0 : Int) <= (Znth j l1 (0 : Int))) ∧ ((Znth j l1 (0 : Int)) <= (n - 1))))) (PreH36 : (sum = (ZSum (((@sublist Int) ((0 : Int)) (i) (l1)))))) ,
  (intArray.full ( &( "tmp_" ) ) k l1)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "cost" ) )) # Ptr |-> (cost))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int64 |-> (sum))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.seg cost 1 v out)
  ** (int64Array.undef_seg cost v (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 rows)
|--
  “ ((sum + (Znth i l1 (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (sum + (Znth i l1 (0 : Int)))) ”
)

noncomputable def solver_safety_wit_34_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (out : (List Int)) (l1 : (List Int)) (v : Int) (i : Int) (tp0 : (List Int)) (sum : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < s)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k)))) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Int) (out)) = (v - 1))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= s)) (PreH23 : (((@Zlength Int) (hd)) = n)) (PreH24 : (((@Zlength Int) (nx)) = (2 * m))) (PreH25 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH26 : (((@Zlength (List Int)) (rows)) = 105)) (PreH27 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1))) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1))) (PreH30 : (((@Zlength Int) (l1)) = k)) (PreH31 : (mono_nondec l1)) (PreH32 : (((@Zlength Int) (tp0)) = k)) (PreH33 : (TmpPrefix n tree_edges goods v tp0 k)) (PreH34 : (Permutation tp0 l1)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < k)) -> (((0 : Int) <= (Znth j l1 (0 : Int))) ∧ ((Znth j l1 (0 : Int)) <= (n - 1))))) (PreH36 : (sum = (ZSum (((@sublist Int) ((0 : Int)) (i) (l1)))))) ,
  (intArray.full ( &( "tmp_" ) ) k l1)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "cost" ) )) # Ptr |-> (cost))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int64 |-> (sum))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.seg cost 1 v out)
  ** (int64Array.undef_seg cost v (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 rows)
|--
  “ ((sum + (Znth i l1 (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_34_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (out : (List Int)) (l1 : (List Int)) (v : Int) (i : Int) (tp0 : (List Int)) (sum : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < s)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k)))) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Int) (out)) = (v - 1))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= s)) (PreH23 : (((@Zlength Int) (hd)) = n)) (PreH24 : (((@Zlength Int) (nx)) = (2 * m))) (PreH25 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH26 : (((@Zlength (List Int)) (rows)) = 105)) (PreH27 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1))) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1))) (PreH30 : (((@Zlength Int) (l1)) = k)) (PreH31 : (mono_nondec l1)) (PreH32 : (((@Zlength Int) (tp0)) = k)) (PreH33 : (TmpPrefix n tree_edges goods v tp0 k)) (PreH34 : (Permutation tp0 l1)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < k)) -> (((0 : Int) <= (Znth j l1 (0 : Int))) ∧ ((Znth j l1 (0 : Int)) <= (n - 1))))) (PreH36 : (sum = (ZSum (((@sublist Int) ((0 : Int)) (i) (l1)))))) ,
  (intArray.full ( &( "tmp_" ) ) k l1)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "cost" ) )) # Ptr |-> (cost))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int64 |-> (sum))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.seg cost 1 v out)
  ** (int64Array.undef_seg cost v (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 rows)
|--
  “ ((-9223372036854775808) <= (sum + (Znth i l1 (0 : Int)))) ”

noncomputable def solver_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (out : (List Int)) (l1 : (List Int)) (v : Int) (i : Int) (tp0 : (List Int)) (sum : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i >= s)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k)))) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Int) (out)) = (v - 1))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= s)) (PreH23 : (((@Zlength Int) (hd)) = n)) (PreH24 : (((@Zlength Int) (nx)) = (2 * m))) (PreH25 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH26 : (((@Zlength (List Int)) (rows)) = 105)) (PreH27 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1))) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1))) (PreH30 : (((@Zlength Int) (l1)) = k)) (PreH31 : (mono_nondec l1)) (PreH32 : (((@Zlength Int) (tp0)) = k)) (PreH33 : (TmpPrefix n tree_edges goods v tp0 k)) (PreH34 : (Permutation tp0 l1)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < k)) -> (((0 : Int) <= (Znth j l1 (0 : Int))) ∧ ((Znth j l1 (0 : Int)) <= (n - 1))))) (PreH36 : (sum = (ZSum (((@sublist Int) ((0 : Int)) (i) (l1)))))) ,
  (int64Array.seg cost 1 (v + 1) (out ++ (sum :: (@List.nil Int))))
  ** (int64Array.undef_seg cost (v + 1) (n + 1))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "cost" ) )) # Ptr |-> (cost))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.full ( &( "tmp_" ) ) k l1)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 rows)
|--
  “ ((v + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (v + 1)) ”

noncomputable def solver_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (out : (List Int)) (l1 : (List Int)) (v : Int) (i : Int) (tp0 : (List Int)) (sum : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i >= s)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k)))) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Int) (out)) = (v - 1))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= s)) (PreH23 : (((@Zlength Int) (hd)) = n)) (PreH24 : (((@Zlength Int) (nx)) = (2 * m))) (PreH25 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH26 : (((@Zlength (List Int)) (rows)) = 105)) (PreH27 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1))) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1))) (PreH30 : (((@Zlength Int) (l1)) = k)) (PreH31 : (mono_nondec l1)) (PreH32 : (((@Zlength Int) (tp0)) = k)) (PreH33 : (TmpPrefix n tree_edges goods v tp0 k)) (PreH34 : (Permutation tp0 l1)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < k)) -> (((0 : Int) <= (Znth j l1 (0 : Int))) ∧ ((Znth j l1 (0 : Int)) <= (n - 1))))) (PreH36 : (sum = (ZSum (((@sublist Int) ((0 : Int)) (i) (l1)))))) ,
  (int64Array.seg cost 1 (v + 1) (out ++ (sum :: (@List.nil Int))))
  ** (int64Array.undef_seg cost (v + 1) (n + 1))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "cost" ) )) # Ptr |-> (cost))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.full ( &( "tmp_" ) ) k l1)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 rows)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (dist_before : (List (List Int))) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (Pre k s tree_edges goods)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= s)) (PreH7 : (s <= k)) (PreH8 : (k <= 100)) (PreH9 : (k <= n)) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k)))) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (tree_edges)))) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH12 : (n = ((@Zlength Int) (goods)))) (PreH13 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH14 : (((@Zlength Int) (edge_u)) = m)) (PreH15 : (((@Zlength Int) (edge_v)) = m)) (PreH16 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH17 : (((@Zlength (List Int)) (dist_before)) = 105)) (PreH18 : forall (c : Int), ((((0 : Int) <= c) ∧ (c < 105)) -> (((@Zlength Int) ((Znth c dist_before __default_2))) = 100005))) ,
  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.undef_seg ( &( "head_" ) ) 1 (n + 1))
  ** (intArray.undef_full ( &( "nxt_" ) ) (2 * m))
  ** (intArray.undef_full ( &( "to_" ) ) (2 * m))
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)
|--
  EX hd0 : (List Int),
  “ (Pre k s tree_edges goods) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= s) ” &&
  “ (s <= k) ” &&
  “ (k <= 100) ” &&
  “ (k <= n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (tree_edges))) ” &&
  “ (((@Zlength Int) (edge_u)) = m) ” &&
  “ (((@Zlength Int) (edge_v)) = m) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (n + 1)) ” &&
  “ (((@Zlength Int) (hd0)) = (1 - 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (1 - 1))) -> ((Znth j hd0 (0 : Int)) = (-1))) ” &&
  “ (((@Zlength (List Int)) (dist_before)) = 105) ” &&
  “ forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005)) ”
  &&  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 1 hd0)
  ** (intArray.undef_seg ( &( "head_" ) ) 1 (n + 1))
  ** (intArray.undef_full ( &( "nxt_" ) ) (2 * m))
  ** (intArray.undef_full ( &( "to_" ) ) (2 * m))
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)
) ∨
(
forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (dist_before : (List (List Int))) (n : Int) (m : Int) (k : Int) (s : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (Pre k s tree_edges goods)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= s)) (PreH7 : (s <= k)) (PreH8 : (k <= 100)) (PreH9 : (k <= n)) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k)))) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (tree_edges)))) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH12 : (n = ((@Zlength Int) (goods)))) (PreH13 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH14 : (((@Zlength Int) (edge_u)) = m)) (PreH15 : (((@Zlength Int) (edge_v)) = m)) (PreH16 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH17 : (((@Zlength (List Int)) (dist_before)) = 105)) (PreH18 : forall (c : Int), ((((0 : Int) <= c) ∧ (c < 105)) -> (((@Zlength Int) ((Znth c dist_before __default_2))) = 100005))) ,
  TT && emp 
|--
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (1 - 1))) -> ((Znth j (@List.nil Int) (0 : Int)) = (-1))) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (1 - 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (dist_before : (List (List Int))) (n : Int) (m : Int) (k : Int) (s : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (Pre k s tree_edges goods)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= s)) (PreH7 : (s <= k)) (PreH8 : (k <= 100)) (PreH9 : (k <= n)) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k)))) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (tree_edges)))) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH12 : (n = ((@Zlength Int) (goods)))) (PreH13 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH14 : (((@Zlength Int) (edge_u)) = m)) (PreH15 : (((@Zlength Int) (edge_v)) = m)) (PreH16 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH17 : (((@Zlength (List Int)) (dist_before)) = 105)) (PreH18 : forall (c : Int), ((((0 : Int) <= c) ∧ (c < 105)) -> (((@Zlength Int) ((Znth c dist_before __default_2))) = 100005))) ,
  forall (j : Int), ((((0 : Int) <= j) ∧ (j < (1 - 1))) -> ((Znth j (@List.nil Int) (0 : Int)) = (-1)))

noncomputable def solver_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (dist_before : (List (List Int))) (n : Int) (m : Int) (k : Int) (s : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (Pre k s tree_edges goods)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= s)) (PreH7 : (s <= k)) (PreH8 : (k <= 100)) (PreH9 : (k <= n)) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k)))) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (tree_edges)))) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH12 : (n = ((@Zlength Int) (goods)))) (PreH13 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH14 : (((@Zlength Int) (edge_u)) = m)) (PreH15 : (((@Zlength Int) (edge_v)) = m)) (PreH16 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH17 : (((@Zlength (List Int)) (dist_before)) = 105)) (PreH18 : forall (c : Int), ((((0 : Int) <= c) ∧ (c < 105)) -> (((@Zlength Int) ((Znth c dist_before __default_2))) = 100005))) ,
  (((@Zlength Int) ((@List.nil Int))) = (1 - 1))

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (dist_before : (List (List Int))) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd0 : (List Int)) (v : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (v <= n)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k)))) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= (n + 1))) (PreH20 : (((@Zlength Int) (hd0)) = (v - 1))) (PreH21 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (v - 1))) -> ((Znth j hd0 (0 : Int)) = (-1)))) (PreH22 : (((@Zlength (List Int)) (dist_before)) = 105)) (PreH23 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005))) ,
  (intArray.seg ( &( "head_" ) ) 1 (v + 1) (hd0 ++ ((-1) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "head_" ) ) (v + 1) (n + 1))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.undef_full ( &( "nxt_" ) ) (2 * m))
  ** (intArray.undef_full ( &( "to_" ) ) (2 * m))
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)
|--
  EX hd0_2 : (List Int),
  “ (Pre k s tree_edges goods) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= s) ” &&
  “ (s <= k) ” &&
  “ (k <= 100) ” &&
  “ (k <= n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (tree_edges))) ” &&
  “ (((@Zlength Int) (edge_u)) = m) ” &&
  “ (((@Zlength Int) (edge_v)) = m) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) ” &&
  “ (1 <= (v + 1)) ” &&
  “ ((v + 1) <= (n + 1)) ” &&
  “ (((@Zlength Int) (hd0_2)) = ((v + 1) - 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((v + 1) - 1))) -> ((Znth j hd0_2 (0 : Int)) = (-1))) ” &&
  “ (((@Zlength (List Int)) (dist_before)) = 105) ” &&
  “ forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005)) ”
  &&  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (v + 1) hd0_2)
  ** (intArray.undef_seg ( &( "head_" ) ) (v + 1) (n + 1))
  ** (intArray.undef_full ( &( "nxt_" ) ) (2 * m))
  ** (intArray.undef_full ( &( "to_" ) ) (2 * m))
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)
) ∨
(
forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (dist_before : (List (List Int))) (n : Int) (m : Int) (k : Int) (s : Int) (hd0 : (List Int)) (v : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (v <= n)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k)))) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= (n + 1))) (PreH20 : (((@Zlength Int) (hd0)) = (v - 1))) (PreH21 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (v - 1))) -> ((Znth j hd0 (0 : Int)) = (-1)))) (PreH22 : (((@Zlength (List Int)) (dist_before)) = 105)) (PreH23 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005))) ,
  TT && emp 
|--
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((v + 1) - 1))) -> ((Znth j (hd0 ++ ((-1) :: (@List.nil Int))) (0 : Int)) = (-1))) ” &&
  “ (((@Zlength Int) ((hd0 ++ ((-1) :: (@List.nil Int))))) = ((v + 1) - 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (dist_before : (List (List Int))) (n : Int) (m : Int) (k : Int) (s : Int) (hd0 : (List Int)) (v : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (v <= n)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k)))) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= (n + 1))) (PreH20 : (((@Zlength Int) (hd0)) = (v - 1))) (PreH21 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (v - 1))) -> ((Znth j hd0 (0 : Int)) = (-1)))) (PreH22 : (((@Zlength (List Int)) (dist_before)) = 105)) (PreH23 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005))) ,
  forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((v + 1) - 1))) -> ((Znth j (hd0 ++ ((-1) :: (@List.nil Int))) (0 : Int)) = (-1)))

noncomputable def solver_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (dist_before : (List (List Int))) (n : Int) (m : Int) (k : Int) (s : Int) (hd0 : (List Int)) (v : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (v <= n)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k)))) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= (n + 1))) (PreH20 : (((@Zlength Int) (hd0)) = (v - 1))) (PreH21 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (v - 1))) -> ((Znth j hd0 (0 : Int)) = (-1)))) (PreH22 : (((@Zlength (List Int)) (dist_before)) = 105)) (PreH23 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005))) ,
  (((@Zlength Int) ((hd0 ++ ((-1) :: (@List.nil Int))))) = ((v + 1) - 1))

noncomputable def solver_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (dist_before : (List (List Int))) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd0 : (List Int)) (v : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (v > n)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k)))) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= (n + 1))) (PreH20 : (((@Zlength Int) (hd0)) = (v - 1))) (PreH21 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (v - 1))) -> ((Znth j hd0 (0 : Int)) = (-1)))) (PreH22 : (((@Zlength (List Int)) (dist_before)) = 105)) (PreH23 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005))) ,
  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 v hd0)
  ** (intArray.undef_seg ( &( "head_" ) ) v (n + 1))
  ** (intArray.undef_full ( &( "nxt_" ) ) (2 * m))
  ** (intArray.undef_full ( &( "to_" ) ) (2 * m))
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)
|--
  EX hd : (List Int), EX nx : (List Int), EX tlst : (List Int),
  “ (Pre k s tree_edges goods) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= s) ” &&
  “ (s <= k) ” &&
  “ (k <= 100) ” &&
  “ (k <= n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (tree_edges))) ” &&
  “ (((@Zlength Int) (edge_u)) = m) ” &&
  “ (((@Zlength Int) (edge_v)) = m) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (((0 : Int) < m) -> ((((1 <= (Znth (0 : Int) edge_u (0 : Int))) ∧ ((Znth (0 : Int) edge_u (0 : Int)) <= n)) ∧ (1 <= (Znth (0 : Int) edge_v (0 : Int)))) ∧ ((Znth (0 : Int) edge_v (0 : Int)) <= n))) ” &&
  “ (((@Zlength Int) (hd)) = n) ” &&
  “ (((@Zlength Int) (nx)) = (2 * (0 : Int))) ” &&
  “ (((@Zlength Int) (tlst)) = (2 * (0 : Int))) ” &&
  “ (AdjBuild n (0 : Int) tree_edges hd nx tlst) ” &&
  “ (NxtRange (0 : Int) nx) ” &&
  “ (ArcToRange n (0 : Int) tlst) ” &&
  “ (((@Zlength (List Int)) (dist_before)) = 105) ” &&
  “ forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005)) ”
  &&  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.seg ( &( "nxt_" ) ) (0 : Int) (2 * (0 : Int)) nx)
  ** (intArray.undef_seg ( &( "nxt_" ) ) (2 * (0 : Int)) (2 * m))
  ** (intArray.seg ( &( "to_" ) ) (0 : Int) (2 * (0 : Int)) tlst)
  ** (intArray.undef_seg ( &( "to_" ) ) (2 * (0 : Int)) (2 * m))
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)
) ∨
(
forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (dist_before : (List (List Int))) (n : Int) (m : Int) (k : Int) (s : Int) (hd0 : (List Int)) (v : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (v > n)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k)))) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= (n + 1))) (PreH20 : (((@Zlength Int) (hd0)) = (v - 1))) (PreH21 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (v - 1))) -> ((Znth j hd0 (0 : Int)) = (-1)))) (PreH22 : (((@Zlength (List Int)) (dist_before)) = 105)) (PreH23 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005))) ,
  (intArray.seg ( &( "head_" ) ) 1 v hd0)
  ** (intArray.undef_full ( &( "nxt_" ) ) (2 * m))
  ** (intArray.undef_full ( &( "to_" ) ) (2 * m))
|--
  EX hd : (List Int), EX nx : (List Int), EX tlst : (List Int),
  “ (Pre k s tree_edges goods) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= s) ” &&
  “ (s <= k) ” &&
  “ (k <= 100) ” &&
  “ (k <= n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (tree_edges))) ” &&
  “ (((@Zlength Int) (edge_u)) = m) ” &&
  “ (((@Zlength Int) (edge_v)) = m) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (((0 : Int) < m) -> ((((1 <= (Znth (0 : Int) edge_u (0 : Int))) ∧ ((Znth (0 : Int) edge_u (0 : Int)) <= n)) ∧ (1 <= (Znth (0 : Int) edge_v (0 : Int)))) ∧ ((Znth (0 : Int) edge_v (0 : Int)) <= n))) ” &&
  “ (((@Zlength Int) (hd)) = n) ” &&
  “ (((@Zlength Int) (nx)) = (2 * (0 : Int))) ” &&
  “ (((@Zlength Int) (tlst)) = (2 * (0 : Int))) ” &&
  “ (AdjBuild n (0 : Int) tree_edges hd nx tlst) ” &&
  “ (NxtRange (0 : Int) nx) ” &&
  “ (ArcToRange n (0 : Int) tlst) ” &&
  “ (((@Zlength (List Int)) (dist_before)) = 105) ” &&
  “ forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005)) ”
  &&  (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.seg ( &( "nxt_" ) ) (0 : Int) (2 * (0 : Int)) nx)
  ** (intArray.undef_seg ( &( "nxt_" ) ) (2 * (0 : Int)) (2 * m))
  ** (intArray.seg ( &( "to_" ) ) (0 : Int) (2 * (0 : Int)) tlst)
  ** (intArray.undef_seg ( &( "to_" ) ) (2 * (0 : Int)) (2 * m))
)

noncomputable def solver_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (dist_before : (List (List Int))) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < m)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k)))) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u (0 : Int))) ∧ ((Znth i edge_u (0 : Int)) <= n)) ∧ (1 <= (Znth i edge_v (0 : Int)))) ∧ ((Znth i edge_v (0 : Int)) <= n)))) (PreH21 : (((@Zlength Int) (hd)) = n)) (PreH22 : (((@Zlength Int) (nx)) = (2 * i))) (PreH23 : (((@Zlength Int) (tlst)) = (2 * i))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst)) (PreH25 : (NxtRange i nx)) (PreH26 : (ArcToRange n i tlst)) (PreH27 : (((@Zlength (List Int)) (dist_before)) = 105)) (PreH28 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005))) ,
  (intArray.seg ( &( "head_" ) ) 1 (n + 1) ((@replace_Znth Int) (((Znth i edge_v (0 : Int)) - 1)) (((2 * i) + 1)) (((@replace_Znth Int) (((Znth i edge_u (0 : Int)) - 1)) ((2 * i)) (hd)))))
  ** (intArray.full ev m edge_v)
  ** (intArray.seg ( &( "nxt_" ) ) (0 : Int) (((2 * i) + 1) + 1) ((nx ++ ((Znth ((Znth i edge_u (0 : Int)) - 1) hd (0 : Int)) :: (@List.nil Int))) ++ ((Znth ((Znth i edge_v (0 : Int)) - 1) ((@replace_Znth Int) (((Znth i edge_u (0 : Int)) - 1)) ((2 * i)) (hd)) (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "nxt_" ) ) (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.seg ( &( "to_" ) ) (0 : Int) (((2 * i) + 1) + 1) ((tlst ++ ((Znth i edge_v (0 : Int)) :: (@List.nil Int))) ++ ((Znth i edge_u (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "to_" ) ) (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.full eu m edge_u)
  ** (intArray.seg a 1 (n + 1) goods)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)
|--
  EX hd_2 : (List Int), EX nx_2 : (List Int), EX tlst_2 : (List Int),
  “ (Pre k s tree_edges goods) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= s) ” &&
  “ (s <= k) ” &&
  “ (k <= 100) ” &&
  “ (k <= n) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k))) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default)))))) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (tree_edges))) ” &&
  “ (((@Zlength Int) (edge_u)) = m) ” &&
  “ (((@Zlength Int) (edge_v)) = m) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default)))))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ (((i + 1) < m) -> ((((1 <= (Znth (i + 1) edge_u (0 : Int))) ∧ ((Znth (i + 1) edge_u (0 : Int)) <= n)) ∧ (1 <= (Znth (i + 1) edge_v (0 : Int)))) ∧ ((Znth (i + 1) edge_v (0 : Int)) <= n))) ” &&
  “ (((@Zlength Int) (hd_2)) = n) ” &&
  “ (((@Zlength Int) (nx_2)) = (2 * (i + 1))) ” &&
  “ (((@Zlength Int) (tlst_2)) = (2 * (i + 1))) ” &&
  “ (AdjBuild n (i + 1) tree_edges hd_2 nx_2 tlst_2) ” &&
  “ (NxtRange (i + 1) nx_2) ” &&
  “ (ArcToRange n (i + 1) tlst_2) ” &&
  “ (((@Zlength (List Int)) (dist_before)) = 105) ” &&
  “ forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005)) ”
  &&  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd_2)
  ** (intArray.seg ( &( "nxt_" ) ) (0 : Int) (2 * (i + 1)) nx_2)
  ** (intArray.undef_seg ( &( "nxt_" ) ) (2 * (i + 1)) (2 * m))
  ** (intArray.seg ( &( "to_" ) ) (0 : Int) (2 * (i + 1)) tlst_2)
  ** (intArray.undef_seg ( &( "to_" ) ) (2 * (i + 1)) (2 * m))
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)
) ∨
(
forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (dist_before : (List (List Int))) (n : Int) (m : Int) (k : Int) (s : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < m)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k)))) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u (0 : Int))) ∧ ((Znth i edge_u (0 : Int)) <= n)) ∧ (1 <= (Znth i edge_v (0 : Int)))) ∧ ((Znth i edge_v (0 : Int)) <= n)))) (PreH21 : (((@Zlength Int) (hd)) = n)) (PreH22 : (((@Zlength Int) (nx)) = (2 * i))) (PreH23 : (((@Zlength Int) (tlst)) = (2 * i))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst)) (PreH25 : (NxtRange i nx)) (PreH26 : (ArcToRange n i tlst)) (PreH27 : (((@Zlength (List Int)) (dist_before)) = 105)) (PreH28 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005))) ,
  (intArray.seg ( &( "nxt_" ) ) (0 : Int) (((2 * i) + 1) + 1) ((nx ++ ((Znth ((Znth i edge_u (0 : Int)) - 1) hd (0 : Int)) :: (@List.nil Int))) ++ ((Znth ((Znth i edge_v (0 : Int)) - 1) ((@replace_Znth Int) (((Znth i edge_u (0 : Int)) - 1)) ((2 * i)) (hd)) (0 : Int)) :: (@List.nil Int))))
  ** (intArray.seg ( &( "to_" ) ) (0 : Int) (((2 * i) + 1) + 1) ((tlst ++ ((Znth i edge_v (0 : Int)) :: (@List.nil Int))) ++ ((Znth i edge_u (0 : Int)) :: (@List.nil Int))))
|--
  EX nx_2 : (List Int), EX tlst_2 : (List Int),
  “ (Pre k s tree_edges goods) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= s) ” &&
  “ (s <= k) ” &&
  “ (k <= 100) ” &&
  “ (k <= n) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k))) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default)))))) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (tree_edges))) ” &&
  “ (((@Zlength Int) (edge_u)) = m) ” &&
  “ (((@Zlength Int) (edge_v)) = m) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default)))))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ (((i + 1) < m) -> ((((1 <= (Znth (i + 1) edge_u (0 : Int))) ∧ ((Znth (i + 1) edge_u (0 : Int)) <= n)) ∧ (1 <= (Znth (i + 1) edge_v (0 : Int)))) ∧ ((Znth (i + 1) edge_v (0 : Int)) <= n))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((Znth i edge_v (0 : Int)) - 1)) (((2 * i) + 1)) (((@replace_Znth Int) (((Znth i edge_u (0 : Int)) - 1)) ((2 * i)) (hd)))))) = n) ” &&
  “ (((@Zlength Int) (nx_2)) = (2 * (i + 1))) ” &&
  “ (((@Zlength Int) (tlst_2)) = (2 * (i + 1))) ” &&
  “ (AdjBuild n (i + 1) tree_edges ((@replace_Znth Int) (((Znth i edge_v (0 : Int)) - 1)) (((2 * i) + 1)) (((@replace_Znth Int) (((Znth i edge_u (0 : Int)) - 1)) ((2 * i)) (hd)))) nx_2 tlst_2) ” &&
  “ (NxtRange (i + 1) nx_2) ” &&
  “ (ArcToRange n (i + 1) tlst_2) ” &&
  “ (((@Zlength (List Int)) (dist_before)) = 105) ” &&
  “ forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005)) ”
  &&  (intArray.seg ( &( "nxt_" ) ) (0 : Int) (2 * (i + 1)) nx_2)
  ** (intArray.seg ( &( "to_" ) ) (0 : Int) (2 * (i + 1)) tlst_2)
)

noncomputable def solver_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (dist_before : (List (List Int))) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i >= m)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k)))) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u (0 : Int))) ∧ ((Znth i edge_u (0 : Int)) <= n)) ∧ (1 <= (Znth i edge_v (0 : Int)))) ∧ ((Znth i edge_v (0 : Int)) <= n)))) (PreH21 : (((@Zlength Int) (hd)) = n)) (PreH22 : (((@Zlength Int) (nx)) = (2 * i))) (PreH23 : (((@Zlength Int) (tlst)) = (2 * i))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst)) (PreH25 : (NxtRange i nx)) (PreH26 : (ArcToRange n i tlst)) (PreH27 : (((@Zlength (List Int)) (dist_before)) = 105)) (PreH28 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005))) ,
  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.seg ( &( "nxt_" ) ) (0 : Int) (2 * i) nx)
  ** (intArray.undef_seg ( &( "nxt_" ) ) (2 * i) (2 * m))
  ** (intArray.seg ( &( "to_" ) ) (0 : Int) (2 * i) tlst)
  ** (intArray.undef_seg ( &( "to_" ) ) (2 * i) (2 * m))
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)
|--
  EX hd_2 : (List Int), EX nx_2 : (List Int), EX tlst_2 : (List Int), EX rows : (List (List Int)),
  “ (Pre k s tree_edges goods) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= s) ” &&
  “ (s <= k) ” &&
  “ (k <= 100) ” &&
  “ (k <= n) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k))) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default)))))) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (tree_edges))) ” &&
  “ (((@Zlength Int) (edge_u)) = m) ” &&
  “ (((@Zlength Int) (edge_v)) = m) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default)))))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (k + 1)) ” &&
  “ (((@Zlength Int) (hd_2)) = n) ” &&
  “ (((@Zlength Int) (nx_2)) = (2 * m)) ” &&
  “ (((@Zlength Int) (tlst_2)) = (2 * m)) ” &&
  “ (AdjBuild n m tree_edges hd_2 nx_2 tlst_2) ” &&
  “ (NxtRange m nx_2) ” &&
  “ (ArcToRange n m tlst_2) ” &&
  “ (((@Zlength (List Int)) (rows)) = 105) ” &&
  “ forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005)) ” &&
  “ (BfsRows n tree_edges goods rows 1) ”
  &&  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd_2)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx_2)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst_2)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 rows)
) ∨
(
forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (dist_before : (List (List Int))) (n : Int) (m : Int) (k : Int) (s : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i >= m)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k)))) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u (0 : Int))) ∧ ((Znth i edge_u (0 : Int)) <= n)) ∧ (1 <= (Znth i edge_v (0 : Int)))) ∧ ((Znth i edge_v (0 : Int)) <= n)))) (PreH21 : (((@Zlength Int) (hd)) = n)) (PreH22 : (((@Zlength Int) (nx)) = (2 * i))) (PreH23 : (((@Zlength Int) (tlst)) = (2 * i))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst)) (PreH25 : (NxtRange i nx)) (PreH26 : (ArcToRange n i tlst)) (PreH27 : (((@Zlength (List Int)) (dist_before)) = 105)) (PreH28 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005))) ,
  TT && emp 
|--
  “ (BfsRows n tree_edges goods dist_before 1) ” &&
  “ (ArcToRange n m tlst) ” &&
  “ (NxtRange m nx) ” &&
  “ (AdjBuild n m tree_edges hd nx tlst) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (dist_before : (List (List Int))) (n : Int) (m : Int) (k : Int) (s : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i >= m)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k)))) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u (0 : Int))) ∧ ((Znth i edge_u (0 : Int)) <= n)) ∧ (1 <= (Znth i edge_v (0 : Int)))) ∧ ((Znth i edge_v (0 : Int)) <= n)))) (PreH21 : (((@Zlength Int) (hd)) = n)) (PreH22 : (((@Zlength Int) (nx)) = (2 * i))) (PreH23 : (((@Zlength Int) (tlst)) = (2 * i))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst)) (PreH25 : (NxtRange i nx)) (PreH26 : (ArcToRange n i tlst)) (PreH27 : (((@Zlength (List Int)) (dist_before)) = 105)) (PreH28 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005))) ,
  (BfsRows n tree_edges goods dist_before 1)

noncomputable def solver_entail_wit_5_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (dist_before : (List (List Int))) (n : Int) (m : Int) (k : Int) (s : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i >= m)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k)))) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u (0 : Int))) ∧ ((Znth i edge_u (0 : Int)) <= n)) ∧ (1 <= (Znth i edge_v (0 : Int)))) ∧ ((Znth i edge_v (0 : Int)) <= n)))) (PreH21 : (((@Zlength Int) (hd)) = n)) (PreH22 : (((@Zlength Int) (nx)) = (2 * i))) (PreH23 : (((@Zlength Int) (tlst)) = (2 * i))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst)) (PreH25 : (NxtRange i nx)) (PreH26 : (ArcToRange n i tlst)) (PreH27 : (((@Zlength (List Int)) (dist_before)) = 105)) (PreH28 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005))) ,
  (ArcToRange n m tlst)

noncomputable def solver_entail_wit_5_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (dist_before : (List (List Int))) (n : Int) (m : Int) (k : Int) (s : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i >= m)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k)))) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u (0 : Int))) ∧ ((Znth i edge_u (0 : Int)) <= n)) ∧ (1 <= (Znth i edge_v (0 : Int)))) ∧ ((Znth i edge_v (0 : Int)) <= n)))) (PreH21 : (((@Zlength Int) (hd)) = n)) (PreH22 : (((@Zlength Int) (nx)) = (2 * i))) (PreH23 : (((@Zlength Int) (tlst)) = (2 * i))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst)) (PreH25 : (NxtRange i nx)) (PreH26 : (ArcToRange n i tlst)) (PreH27 : (((@Zlength (List Int)) (dist_before)) = 105)) (PreH28 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005))) ,
  (NxtRange m nx)

noncomputable def solver_entail_wit_5_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (dist_before : (List (List Int))) (n : Int) (m : Int) (k : Int) (s : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i >= m)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k)))) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u (0 : Int))) ∧ ((Znth i edge_u (0 : Int)) <= n)) ∧ (1 <= (Znth i edge_v (0 : Int)))) ∧ ((Znth i edge_v (0 : Int)) <= n)))) (PreH21 : (((@Zlength Int) (hd)) = n)) (PreH22 : (((@Zlength Int) (nx)) = (2 * i))) (PreH23 : (((@Zlength Int) (tlst)) = (2 * i))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst)) (PreH25 : (NxtRange i nx)) (PreH26 : (ArcToRange n i tlst)) (PreH27 : (((@Zlength (List Int)) (dist_before)) = 105)) (PreH28 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005))) ,
  (AdjBuild n m tree_edges hd nx tlst)

noncomputable def solver_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (c : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (c <= k)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k)))) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH18 : (1 <= c)) (PreH19 : (c <= (k + 1))) (PreH20 : (((@Zlength Int) (hd)) = n)) (PreH21 : (((@Zlength Int) (nx)) = (2 * m))) (PreH22 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH23 : (AdjBuild n m tree_edges hd nx tlst)) (PreH24 : (NxtRange m nx)) (PreH25 : (ArcToRange n m tlst)) (PreH26 : (((@Zlength (List Int)) (rows)) = 105)) (PreH27 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows c)) ,
  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 rows)
|--
  EX hd_2 : (List Int), EX nx_2 : (List Int), EX tlst_2 : (List Int), EX rows_2 : (List (List Int)),
  “ (Pre k s tree_edges goods) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= s) ” &&
  “ (s <= k) ” &&
  “ (k <= 100) ” &&
  “ (k <= n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (tree_edges))) ” &&
  “ (((@Zlength Int) (edge_u)) = m) ” &&
  “ (((@Zlength Int) (edge_v)) = m) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) ” &&
  “ (1 <= c) ” &&
  “ (c <= k) ” &&
  “ (((@Zlength Int) (hd_2)) = n) ” &&
  “ (((@Zlength Int) (nx_2)) = (2 * m)) ” &&
  “ (((@Zlength Int) (tlst_2)) = (2 * m)) ” &&
  “ (AdjBuild n m tree_edges hd_2 nx_2 tlst_2) ” &&
  “ (NxtRange m nx_2) ” &&
  “ (ArcToRange n m tlst_2) ” &&
  “ (((@Zlength (List Int)) (rows_2)) = 105) ” &&
  “ forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows_2 __default_2))) = 100005)) ” &&
  “ (BfsRows n tree_edges goods rows_2 c) ”
  &&  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd_2)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx_2)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst_2)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.missing_i ( &( "dist_" ) ) c (0 : Int) 105 100005 rows_2)
  ** (intArray.full ((( &( "dist_" ) ) + (c * (sizeof(INT) * 100005))) + ((0 : Int) * sizeof(INT))) 100005 (Znth c rows_2 __default_2))
) ∨
(
forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (c : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (c <= k)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k)))) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH18 : (1 <= c)) (PreH19 : (c <= (k + 1))) (PreH20 : (((@Zlength Int) (hd)) = n)) (PreH21 : (((@Zlength Int) (nx)) = (2 * m))) (PreH22 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH23 : (AdjBuild n m tree_edges hd nx tlst)) (PreH24 : (NxtRange m nx)) (PreH25 : (ArcToRange n m tlst)) (PreH26 : (((@Zlength (List Int)) (rows)) = 105)) (PreH27 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows c)) ,
  (intArray2.full ( &( "dist_" ) ) 105 100005 rows)
|--
  EX rows_2 : (List (List Int)),
  “ (Pre k s tree_edges goods) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= s) ” &&
  “ (s <= k) ” &&
  “ (k <= 100) ” &&
  “ (k <= n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (tree_edges))) ” &&
  “ (((@Zlength Int) (edge_u)) = m) ” &&
  “ (((@Zlength Int) (edge_v)) = m) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) ” &&
  “ (1 <= c) ” &&
  “ (c <= k) ” &&
  “ (((@Zlength Int) (hd)) = n) ” &&
  “ (((@Zlength Int) (nx)) = (2 * m)) ” &&
  “ (((@Zlength Int) (tlst)) = (2 * m)) ” &&
  “ (AdjBuild n m tree_edges hd nx tlst) ” &&
  “ (NxtRange m nx) ” &&
  “ (ArcToRange n m tlst) ” &&
  “ (((@Zlength (List Int)) (rows_2)) = 105) ” &&
  “ forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows_2 __default_2))) = 100005)) ” &&
  “ (BfsRows n tree_edges goods rows_2 c) ”
  &&  (intArray2.missing_i ( &( "dist_" ) ) c (0 : Int) 105 100005 rows_2)
  ** (intArray.full ((( &( "dist_" ) ) + (c * (sizeof(INT) * 100005))) + ((0 : Int) * sizeof(INT))) 100005 (Znth c rows_2 __default_2))
)

noncomputable def solver_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (c : Int) (dist_after : (List Int)) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (((@Zlength Int) (dist_after)) = 100005)) (PreH2 : (BfsRowResult n tree_edges goods c dist_after)) (PreH3 : (Pre k s tree_edges goods)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 100000)) (PreH8 : (1 <= s)) (PreH9 : (s <= k)) (PreH10 : (k <= 100)) (PreH11 : (k <= n)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k)))) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH14 : (n = ((@Zlength Int) (goods)))) (PreH15 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH16 : (((@Zlength Int) (edge_u)) = m)) (PreH17 : (((@Zlength Int) (edge_v)) = m)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH19 : (1 <= c)) (PreH20 : (c <= k)) (PreH21 : (((@Zlength Int) (hd)) = n)) (PreH22 : (((@Zlength Int) (nx)) = (2 * m))) (PreH23 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH24 : (AdjBuild n m tree_edges hd nx tlst)) (PreH25 : (NxtRange m nx)) (PreH26 : (ArcToRange n m tlst)) (PreH27 : (((@Zlength (List Int)) (rows)) = 105)) (PreH28 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH29 : (BfsRows n tree_edges goods rows c)) ,
  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.full ((( &( "dist_" ) ) + (c * (sizeof(INT) * 100005))) + ((0 : Int) * sizeof(INT))) 100005 dist_after)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.missing_i ( &( "dist_" ) ) c (0 : Int) 105 100005 rows)
|--
  EX hd_2 : (List Int), EX nx_2 : (List Int), EX tlst_2 : (List Int), EX rows_2 : (List (List Int)),
  “ (Pre k s tree_edges goods) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= s) ” &&
  “ (s <= k) ” &&
  “ (k <= 100) ” &&
  “ (k <= n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (tree_edges))) ” &&
  “ (((@Zlength Int) (edge_u)) = m) ” &&
  “ (((@Zlength Int) (edge_v)) = m) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) ” &&
  “ (1 <= (c + 1)) ” &&
  “ ((c + 1) <= (k + 1)) ” &&
  “ (((@Zlength Int) (hd_2)) = n) ” &&
  “ (((@Zlength Int) (nx_2)) = (2 * m)) ” &&
  “ (((@Zlength Int) (tlst_2)) = (2 * m)) ” &&
  “ (AdjBuild n m tree_edges hd_2 nx_2 tlst_2) ” &&
  “ (NxtRange m nx_2) ” &&
  “ (ArcToRange n m tlst_2) ” &&
  “ (((@Zlength (List Int)) (rows_2)) = 105) ” &&
  “ forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows_2 __default_2))) = 100005)) ” &&
  “ (BfsRows n tree_edges goods rows_2 (c + 1)) ”
  &&  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd_2)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx_2)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst_2)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 rows_2)
) ∨
(
forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (c : Int) (dist_after : (List Int)) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (((@Zlength Int) (dist_after)) = 100005)) (PreH2 : (BfsRowResult n tree_edges goods c dist_after)) (PreH3 : (Pre k s tree_edges goods)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 100000)) (PreH8 : (1 <= s)) (PreH9 : (s <= k)) (PreH10 : (k <= 100)) (PreH11 : (k <= n)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k)))) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH14 : (n = ((@Zlength Int) (goods)))) (PreH15 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH16 : (((@Zlength Int) (edge_u)) = m)) (PreH17 : (((@Zlength Int) (edge_v)) = m)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH19 : (1 <= c)) (PreH20 : (c <= k)) (PreH21 : (((@Zlength Int) (hd)) = n)) (PreH22 : (((@Zlength Int) (nx)) = (2 * m))) (PreH23 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH24 : (AdjBuild n m tree_edges hd nx tlst)) (PreH25 : (NxtRange m nx)) (PreH26 : (ArcToRange n m tlst)) (PreH27 : (((@Zlength (List Int)) (rows)) = 105)) (PreH28 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH29 : (BfsRows n tree_edges goods rows c)) ,
  (intArray.full ((( &( "dist_" ) ) + (c * (sizeof(INT) * 100005))) + ((0 : Int) * sizeof(INT))) 100005 dist_after)
  ** (intArray2.missing_i ( &( "dist_" ) ) c (0 : Int) 105 100005 rows)
|--
  EX rows_2 : (List (List Int)),
  “ (Pre k s tree_edges goods) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= s) ” &&
  “ (s <= k) ” &&
  “ (k <= 100) ” &&
  “ (k <= n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (tree_edges))) ” &&
  “ (((@Zlength Int) (edge_u)) = m) ” &&
  “ (((@Zlength Int) (edge_v)) = m) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) ” &&
  “ (1 <= (c + 1)) ” &&
  “ ((c + 1) <= (k + 1)) ” &&
  “ (((@Zlength Int) (hd)) = n) ” &&
  “ (((@Zlength Int) (nx)) = (2 * m)) ” &&
  “ (((@Zlength Int) (tlst)) = (2 * m)) ” &&
  “ (AdjBuild n m tree_edges hd nx tlst) ” &&
  “ (NxtRange m nx) ” &&
  “ (ArcToRange n m tlst) ” &&
  “ (((@Zlength (List Int)) (rows_2)) = 105) ” &&
  “ forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows_2 __default_2))) = 100005)) ” &&
  “ (BfsRows n tree_edges goods rows_2 (c + 1)) ”
  &&  (intArray2.full ( &( "dist_" ) ) 105 100005 rows_2)
)

noncomputable def solver_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (c : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (c > k)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k)))) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH18 : (1 <= c)) (PreH19 : (c <= (k + 1))) (PreH20 : (((@Zlength Int) (hd)) = n)) (PreH21 : (((@Zlength Int) (nx)) = (2 * m))) (PreH22 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH23 : (AdjBuild n m tree_edges hd nx tlst)) (PreH24 : (NxtRange m nx)) (PreH25 : (ArcToRange n m tlst)) (PreH26 : (((@Zlength (List Int)) (rows)) = 105)) (PreH27 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows c)) ,
  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 rows)
|--
  EX hd_2 : (List Int), EX nx_2 : (List Int), EX tlst_2 : (List Int), EX rows_2 : (List (List Int)), EX out : (List Int),
  “ (Pre k s tree_edges goods) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= s) ” &&
  “ (s <= k) ” &&
  “ (k <= 100) ” &&
  “ (k <= n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (tree_edges))) ” &&
  “ (((@Zlength Int) (edge_u)) = m) ” &&
  “ (((@Zlength Int) (edge_v)) = m) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) ” &&
  “ (1 = 1) ” &&
  “ (((@Zlength Int) (out)) = (0 : Int)) ” &&
  “ (((@Zlength Int) (hd_2)) = n) ” &&
  “ (((@Zlength Int) (nx_2)) = (2 * m)) ” &&
  “ (((@Zlength Int) (tlst_2)) = (2 * m)) ” &&
  “ (((@Zlength (List Int)) (rows_2)) = 105) ” &&
  “ forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows_2 __default_2))) = 100005)) ” &&
  “ (BfsRows n tree_edges goods rows_2 (k + 1)) ” &&
  “ (OutPrefix n s tree_edges goods out (1 - 1)) ”
  &&  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.seg cost 1 1 out)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd_2)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx_2)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst_2)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 rows_2)
) ∨
(
forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (c : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (c > k)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k)))) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH18 : (1 <= c)) (PreH19 : (c <= (k + 1))) (PreH20 : (((@Zlength Int) (hd)) = n)) (PreH21 : (((@Zlength Int) (nx)) = (2 * m))) (PreH22 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH23 : (AdjBuild n m tree_edges hd nx tlst)) (PreH24 : (NxtRange m nx)) (PreH25 : (ArcToRange n m tlst)) (PreH26 : (((@Zlength (List Int)) (rows)) = 105)) (PreH27 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows c)) ,
  TT && emp 
|--
  “ (OutPrefix n s tree_edges goods (@List.nil Int) (1 - 1)) ” &&
  “ (BfsRows n tree_edges goods rows (k + 1)) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_8_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (c : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (c > k)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k)))) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH18 : (1 <= c)) (PreH19 : (c <= (k + 1))) (PreH20 : (((@Zlength Int) (hd)) = n)) (PreH21 : (((@Zlength Int) (nx)) = (2 * m))) (PreH22 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH23 : (AdjBuild n m tree_edges hd nx tlst)) (PreH24 : (NxtRange m nx)) (PreH25 : (ArcToRange n m tlst)) (PreH26 : (((@Zlength (List Int)) (rows)) = 105)) (PreH27 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows c)) ,
  (OutPrefix n s tree_edges goods (@List.nil Int) (1 - 1))

noncomputable def solver_entail_wit_8_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (c : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (c > k)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k)))) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH18 : (1 <= c)) (PreH19 : (c <= (k + 1))) (PreH20 : (((@Zlength Int) (hd)) = n)) (PreH21 : (((@Zlength Int) (nx)) = (2 * m))) (PreH22 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH23 : (AdjBuild n m tree_edges hd nx tlst)) (PreH24 : (NxtRange m nx)) (PreH25 : (ArcToRange n m tlst)) (PreH26 : (((@Zlength (List Int)) (rows)) = 105)) (PreH27 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows c)) ,
  (BfsRows n tree_edges goods rows (k + 1))

noncomputable def solver_entail_wit_8_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (c : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (c > k)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k)))) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH18 : (1 <= c)) (PreH19 : (c <= (k + 1))) (PreH20 : (((@Zlength Int) (hd)) = n)) (PreH21 : (((@Zlength Int) (nx)) = (2 * m))) (PreH22 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH23 : (AdjBuild n m tree_edges hd nx tlst)) (PreH24 : (NxtRange m nx)) (PreH25 : (ArcToRange n m tlst)) (PreH26 : (((@Zlength (List Int)) (rows)) = 105)) (PreH27 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows c)) ,
  (((@Zlength Int) ((@List.nil Int))) = (0 : Int))

noncomputable def solver_entail_wit_9_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (out : (List Int)) (v : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (v <= n)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k)))) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH18 : (v = 1)) (PreH19 : (((@Zlength Int) (out)) = (0 : Int))) (PreH20 : (((@Zlength Int) (hd)) = n)) (PreH21 : (((@Zlength Int) (nx)) = (2 * m))) (PreH22 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH23 : (((@Zlength (List Int)) (rows)) = 105)) (PreH24 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH25 : (BfsRows n tree_edges goods rows (k + 1))) (PreH26 : (OutPrefix n s tree_edges goods out (v - 1))) ,
  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.seg cost 1 v out)
  ** (int64Array.undef_seg cost v (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 rows)
|--
  EX hd_2 : (List Int), EX nx_2 : (List Int), EX tlst_2 : (List Int), EX rows_2 : (List (List Int)), EX out_2 : (List Int), EX tp : (List Int),
  “ (Pre k s tree_edges goods) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= s) ” &&
  “ (s <= k) ” &&
  “ (k <= 100) ” &&
  “ (k <= n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (tree_edges))) ” &&
  “ (((@Zlength Int) (edge_u)) = m) ” &&
  “ (((@Zlength Int) (edge_v)) = m) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) ” &&
  “ (1 <= v) ” &&
  “ (v <= n) ” &&
  “ (((@Zlength Int) (out_2)) = (v - 1)) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (k + 1)) ” &&
  “ (((@Zlength Int) (hd_2)) = n) ” &&
  “ (((@Zlength Int) (nx_2)) = (2 * m)) ” &&
  “ (((@Zlength Int) (tlst_2)) = (2 * m)) ” &&
  “ (((@Zlength (List Int)) (rows_2)) = 105) ” &&
  “ forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows_2 __default_2))) = 100005)) ” &&
  “ (BfsRows n tree_edges goods rows_2 (k + 1)) ” &&
  “ (OutPrefix n s tree_edges goods out_2 (v - 1)) ” &&
  “ (((@Zlength Int) (tp)) = (1 - 1)) ” &&
  “ (TmpPrefix n tree_edges goods v tp (1 - 1)) ”
  &&  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.seg cost 1 v out_2)
  ** (int64Array.undef_seg cost v (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd_2)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx_2)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst_2)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.seg ( &( "tmp_" ) ) (0 : Int) (1 - 1) tp)
  ** (intArray.undef_seg ( &( "tmp_" ) ) (1 - 1) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 rows_2)
) ∨
(
forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (out : (List Int)) (v : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (v <= n)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k)))) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH18 : (v = 1)) (PreH19 : (((@Zlength Int) (out)) = (0 : Int))) (PreH20 : (((@Zlength Int) (hd)) = n)) (PreH21 : (((@Zlength Int) (nx)) = (2 * m))) (PreH22 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH23 : (((@Zlength (List Int)) (rows)) = 105)) (PreH24 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH25 : (BfsRows n tree_edges goods rows (k + 1))) (PreH26 : (OutPrefix n s tree_edges goods out (v - 1))) ,
  (intArray.undef_full ( &( "tmp_" ) ) k)
|--
  EX tp : (List Int),
  “ (Pre k s tree_edges goods) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= s) ” &&
  “ (s <= k) ” &&
  “ (k <= 100) ” &&
  “ (k <= n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (tree_edges))) ” &&
  “ (((@Zlength Int) (edge_u)) = m) ” &&
  “ (((@Zlength Int) (edge_v)) = m) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) ” &&
  “ (1 <= v) ” &&
  “ (v <= n) ” &&
  “ (((@Zlength Int) (out)) = (v - 1)) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (k + 1)) ” &&
  “ (((@Zlength Int) (hd)) = n) ” &&
  “ (((@Zlength Int) (nx)) = (2 * m)) ” &&
  “ (((@Zlength Int) (tlst)) = (2 * m)) ” &&
  “ (((@Zlength (List Int)) (rows)) = 105) ” &&
  “ forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005)) ” &&
  “ (BfsRows n tree_edges goods rows (k + 1)) ” &&
  “ (OutPrefix n s tree_edges goods out (v - 1)) ” &&
  “ (((@Zlength Int) (tp)) = (1 - 1)) ” &&
  “ (TmpPrefix n tree_edges goods v tp (1 - 1)) ”
  &&  (intArray.seg ( &( "tmp_" ) ) (0 : Int) (1 - 1) tp)
  ** (intArray.undef_seg ( &( "tmp_" ) ) (1 - 1) k)
)

noncomputable def solver_entail_wit_9_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (out : (List Int)) (tmpl : (List Int)) (v : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (v <= n)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k)))) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH18 : (2 <= v)) (PreH19 : (v <= (n + 1))) (PreH20 : (((@Zlength Int) (out)) = (v - 1))) (PreH21 : (((@Zlength Int) (hd)) = n)) (PreH22 : (((@Zlength Int) (nx)) = (2 * m))) (PreH23 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH24 : (((@Zlength (List Int)) (rows)) = 105)) (PreH25 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH26 : (BfsRows n tree_edges goods rows (k + 1))) (PreH27 : (OutPrefix n s tree_edges goods out (v - 1))) (PreH28 : (((@Zlength Int) (tmpl)) = k)) ,
  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.seg cost 1 v out)
  ** (int64Array.undef_seg cost v (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.full ( &( "tmp_" ) ) k tmpl)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 rows)
|--
  EX hd_2 : (List Int), EX nx_2 : (List Int), EX tlst_2 : (List Int), EX rows_2 : (List (List Int)), EX out_2 : (List Int), EX tp : (List Int),
  “ (Pre k s tree_edges goods) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= s) ” &&
  “ (s <= k) ” &&
  “ (k <= 100) ” &&
  “ (k <= n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (tree_edges))) ” &&
  “ (((@Zlength Int) (edge_u)) = m) ” &&
  “ (((@Zlength Int) (edge_v)) = m) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) ” &&
  “ (1 <= v) ” &&
  “ (v <= n) ” &&
  “ (((@Zlength Int) (out_2)) = (v - 1)) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (k + 1)) ” &&
  “ (((@Zlength Int) (hd_2)) = n) ” &&
  “ (((@Zlength Int) (nx_2)) = (2 * m)) ” &&
  “ (((@Zlength Int) (tlst_2)) = (2 * m)) ” &&
  “ (((@Zlength (List Int)) (rows_2)) = 105) ” &&
  “ forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows_2 __default_2))) = 100005)) ” &&
  “ (BfsRows n tree_edges goods rows_2 (k + 1)) ” &&
  “ (OutPrefix n s tree_edges goods out_2 (v - 1)) ” &&
  “ (((@Zlength Int) (tp)) = (1 - 1)) ” &&
  “ (TmpPrefix n tree_edges goods v tp (1 - 1)) ”
  &&  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.seg cost 1 v out_2)
  ** (int64Array.undef_seg cost v (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd_2)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx_2)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst_2)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.seg ( &( "tmp_" ) ) (0 : Int) (1 - 1) tp)
  ** (intArray.undef_seg ( &( "tmp_" ) ) (1 - 1) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 rows_2)
) ∨
(
forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (out : (List Int)) (tmpl : (List Int)) (v : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (v <= n)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k)))) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH18 : (2 <= v)) (PreH19 : (v <= (n + 1))) (PreH20 : (((@Zlength Int) (out)) = (v - 1))) (PreH21 : (((@Zlength Int) (hd)) = n)) (PreH22 : (((@Zlength Int) (nx)) = (2 * m))) (PreH23 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH24 : (((@Zlength (List Int)) (rows)) = 105)) (PreH25 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH26 : (BfsRows n tree_edges goods rows (k + 1))) (PreH27 : (OutPrefix n s tree_edges goods out (v - 1))) (PreH28 : (((@Zlength Int) (tmpl)) = k)) ,
  (intArray.full ( &( "tmp_" ) ) k tmpl)
|--
  EX tp : (List Int),
  “ (Pre k s tree_edges goods) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= s) ” &&
  “ (s <= k) ” &&
  “ (k <= 100) ” &&
  “ (k <= n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (tree_edges))) ” &&
  “ (((@Zlength Int) (edge_u)) = m) ” &&
  “ (((@Zlength Int) (edge_v)) = m) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) ” &&
  “ (1 <= v) ” &&
  “ (v <= n) ” &&
  “ (((@Zlength Int) (out)) = (v - 1)) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (k + 1)) ” &&
  “ (((@Zlength Int) (hd)) = n) ” &&
  “ (((@Zlength Int) (nx)) = (2 * m)) ” &&
  “ (((@Zlength Int) (tlst)) = (2 * m)) ” &&
  “ (((@Zlength (List Int)) (rows)) = 105) ” &&
  “ forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005)) ” &&
  “ (BfsRows n tree_edges goods rows (k + 1)) ” &&
  “ (OutPrefix n s tree_edges goods out (v - 1)) ” &&
  “ (((@Zlength Int) (tp)) = (1 - 1)) ” &&
  “ (TmpPrefix n tree_edges goods v tp (1 - 1)) ”
  &&  (intArray.seg ( &( "tmp_" ) ) (0 : Int) (1 - 1) tp)
  ** (intArray.undef_seg ( &( "tmp_" ) ) (1 - 1) k)
)

noncomputable def solver_entail_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (out : (List Int)) (tp : (List Int)) (v : Int) (c : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (c <= k)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k)))) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Int) (out)) = (v - 1))) (PreH21 : (1 <= c)) (PreH22 : (c <= (k + 1))) (PreH23 : (((@Zlength Int) (hd)) = n)) (PreH24 : (((@Zlength Int) (nx)) = (2 * m))) (PreH25 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH26 : (((@Zlength (List Int)) (rows)) = 105)) (PreH27 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1))) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1))) (PreH30 : (((@Zlength Int) (tp)) = (c - 1))) (PreH31 : (TmpPrefix n tree_edges goods v tp (c - 1))) ,
  (intArray.seg ( &( "tmp_" ) ) (0 : Int) ((c - 1) + 1) (tp ++ (((@Znth Int) (v) ((Znth c rows __default_2)) ((0 : Int))) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "tmp_" ) ) ((c - 1) + 1) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 rows)
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.seg cost 1 v out)
  ** (int64Array.undef_seg cost v (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
|--
  EX hd_2 : (List Int), EX nx_2 : (List Int), EX tlst_2 : (List Int), EX rows_2 : (List (List Int)), EX out_2 : (List Int), EX tp_2 : (List Int),
  “ (Pre k s tree_edges goods) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= s) ” &&
  “ (s <= k) ” &&
  “ (k <= 100) ” &&
  “ (k <= n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (tree_edges))) ” &&
  “ (((@Zlength Int) (edge_u)) = m) ” &&
  “ (((@Zlength Int) (edge_v)) = m) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) ” &&
  “ (1 <= v) ” &&
  “ (v <= n) ” &&
  “ (((@Zlength Int) (out_2)) = (v - 1)) ” &&
  “ (1 <= (c + 1)) ” &&
  “ ((c + 1) <= (k + 1)) ” &&
  “ (((@Zlength Int) (hd_2)) = n) ” &&
  “ (((@Zlength Int) (nx_2)) = (2 * m)) ” &&
  “ (((@Zlength Int) (tlst_2)) = (2 * m)) ” &&
  “ (((@Zlength (List Int)) (rows_2)) = 105) ” &&
  “ forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows_2 __default_2))) = 100005)) ” &&
  “ (BfsRows n tree_edges goods rows_2 (k + 1)) ” &&
  “ (OutPrefix n s tree_edges goods out_2 (v - 1)) ” &&
  “ (((@Zlength Int) (tp_2)) = ((c + 1) - 1)) ” &&
  “ (TmpPrefix n tree_edges goods v tp_2 ((c + 1) - 1)) ”
  &&  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.seg cost 1 v out_2)
  ** (int64Array.undef_seg cost v (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd_2)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx_2)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst_2)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.seg ( &( "tmp_" ) ) (0 : Int) ((c + 1) - 1) tp_2)
  ** (intArray.undef_seg ( &( "tmp_" ) ) ((c + 1) - 1) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 rows_2)
) ∨
(
forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (out : (List Int)) (tp : (List Int)) (v : Int) (c : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (c <= k)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k)))) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Int) (out)) = (v - 1))) (PreH21 : (1 <= c)) (PreH22 : (c <= (k + 1))) (PreH23 : (((@Zlength Int) (hd)) = n)) (PreH24 : (((@Zlength Int) (nx)) = (2 * m))) (PreH25 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH26 : (((@Zlength (List Int)) (rows)) = 105)) (PreH27 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1))) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1))) (PreH30 : (((@Zlength Int) (tp)) = (c - 1))) (PreH31 : (TmpPrefix n tree_edges goods v tp (c - 1))) ,
  (intArray.seg ( &( "tmp_" ) ) (0 : Int) ((c - 1) + 1) (tp ++ (((@Znth Int) (v) ((Znth c rows __default_2)) ((0 : Int))) :: (@List.nil Int))))
|--
  EX tp_2 : (List Int),
  “ (Pre k s tree_edges goods) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= s) ” &&
  “ (s <= k) ” &&
  “ (k <= 100) ” &&
  “ (k <= n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (tree_edges))) ” &&
  “ (((@Zlength Int) (edge_u)) = m) ” &&
  “ (((@Zlength Int) (edge_v)) = m) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) ” &&
  “ (1 <= v) ” &&
  “ (v <= n) ” &&
  “ (((@Zlength Int) (out)) = (v - 1)) ” &&
  “ (1 <= (c + 1)) ” &&
  “ ((c + 1) <= (k + 1)) ” &&
  “ (((@Zlength Int) (hd)) = n) ” &&
  “ (((@Zlength Int) (nx)) = (2 * m)) ” &&
  “ (((@Zlength Int) (tlst)) = (2 * m)) ” &&
  “ (((@Zlength (List Int)) (rows)) = 105) ” &&
  “ forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005)) ” &&
  “ (BfsRows n tree_edges goods rows (k + 1)) ” &&
  “ (OutPrefix n s tree_edges goods out (v - 1)) ” &&
  “ (((@Zlength Int) (tp_2)) = ((c + 1) - 1)) ” &&
  “ (TmpPrefix n tree_edges goods v tp_2 ((c + 1) - 1)) ”
  &&  (intArray.seg ( &( "tmp_" ) ) (0 : Int) ((c + 1) - 1) tp_2)
)

noncomputable def solver_entail_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (out : (List Int)) (tp : (List Int)) (v : Int) (c : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (c > k)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k)))) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Int) (out)) = (v - 1))) (PreH21 : (1 <= c)) (PreH22 : (c <= (k + 1))) (PreH23 : (((@Zlength Int) (hd)) = n)) (PreH24 : (((@Zlength Int) (nx)) = (2 * m))) (PreH25 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH26 : (((@Zlength (List Int)) (rows)) = 105)) (PreH27 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1))) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1))) (PreH30 : (((@Zlength Int) (tp)) = (c - 1))) (PreH31 : (TmpPrefix n tree_edges goods v tp (c - 1))) ,
  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.seg cost 1 v out)
  ** (int64Array.undef_seg cost v (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.seg ( &( "tmp_" ) ) (0 : Int) (c - 1) tp)
  ** (intArray.undef_seg ( &( "tmp_" ) ) (c - 1) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 rows)
|--
  EX hd_2 : (List Int), EX nx_2 : (List Int), EX tlst_2 : (List Int), EX rows_2 : (List (List Int)), EX out_2 : (List Int), EX tp_2 : (List Int),
  “ (Pre k s tree_edges goods) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= s) ” &&
  “ (s <= k) ” &&
  “ (k <= 100) ” &&
  “ (k <= n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (tree_edges))) ” &&
  “ (((@Zlength Int) (edge_u)) = m) ” &&
  “ (((@Zlength Int) (edge_v)) = m) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) ” &&
  “ (1 <= v) ” &&
  “ (v <= n) ” &&
  “ (((@Zlength Int) (out_2)) = (v - 1)) ” &&
  “ (((@Zlength Int) (hd_2)) = n) ” &&
  “ (((@Zlength Int) (nx_2)) = (2 * m)) ” &&
  “ (((@Zlength Int) (tlst_2)) = (2 * m)) ” &&
  “ (((@Zlength (List Int)) (rows_2)) = 105) ” &&
  “ forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows_2 __default_2))) = 100005)) ” &&
  “ (BfsRows n tree_edges goods rows_2 (k + 1)) ” &&
  “ (OutPrefix n s tree_edges goods out_2 (v - 1)) ” &&
  “ (TmpPrefix n tree_edges goods v tp_2 k) ”
  &&  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.seg cost 1 v out_2)
  ** (int64Array.undef_seg cost v (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd_2)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx_2)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst_2)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.full (( &( "tmp_" ) ) + ((0 : Int) * sizeof(INT))) k tp_2)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 rows_2)
) ∨
(
forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (out : (List Int)) (tp : (List Int)) (v : Int) (c : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (c > k)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k)))) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Int) (out)) = (v - 1))) (PreH21 : (1 <= c)) (PreH22 : (c <= (k + 1))) (PreH23 : (((@Zlength Int) (hd)) = n)) (PreH24 : (((@Zlength Int) (nx)) = (2 * m))) (PreH25 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH26 : (((@Zlength (List Int)) (rows)) = 105)) (PreH27 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1))) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1))) (PreH30 : (((@Zlength Int) (tp)) = (c - 1))) (PreH31 : (TmpPrefix n tree_edges goods v tp (c - 1))) ,
  (intArray.seg ( &( "tmp_" ) ) (0 : Int) (c - 1) tp)
|--
  EX tp_2 : (List Int),
  “ (Pre k s tree_edges goods) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= s) ” &&
  “ (s <= k) ” &&
  “ (k <= 100) ” &&
  “ (k <= n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (tree_edges))) ” &&
  “ (((@Zlength Int) (edge_u)) = m) ” &&
  “ (((@Zlength Int) (edge_v)) = m) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) ” &&
  “ (1 <= v) ” &&
  “ (v <= n) ” &&
  “ (((@Zlength Int) (out)) = (v - 1)) ” &&
  “ (((@Zlength Int) (hd)) = n) ” &&
  “ (((@Zlength Int) (nx)) = (2 * m)) ” &&
  “ (((@Zlength Int) (tlst)) = (2 * m)) ” &&
  “ (((@Zlength (List Int)) (rows)) = 105) ” &&
  “ forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005)) ” &&
  “ (BfsRows n tree_edges goods rows (k + 1)) ” &&
  “ (OutPrefix n s tree_edges goods out (v - 1)) ” &&
  “ (TmpPrefix n tree_edges goods v tp_2 k) ”
  &&  (intArray.full (( &( "tmp_" ) ) + ((0 : Int) * sizeof(INT))) k tp_2)
)

noncomputable def solver_entail_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (out : (List Int)) (tp : (List Int)) (v : Int) (l1 : (List Int)) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (Permutation tp l1)) (PreH2 : (mono_nondec l1)) (PreH3 : (Pre k s tree_edges goods)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 100000)) (PreH8 : (1 <= s)) (PreH9 : (s <= k)) (PreH10 : (k <= 100)) (PreH11 : (k <= n)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k)))) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH14 : (n = ((@Zlength Int) (goods)))) (PreH15 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH16 : (((@Zlength Int) (edge_u)) = m)) (PreH17 : (((@Zlength Int) (edge_v)) = m)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH19 : (1 <= v)) (PreH20 : (v <= n)) (PreH21 : (((@Zlength Int) (out)) = (v - 1))) (PreH22 : (((@Zlength Int) (hd)) = n)) (PreH23 : (((@Zlength Int) (nx)) = (2 * m))) (PreH24 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH25 : (((@Zlength (List Int)) (rows)) = 105)) (PreH26 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH27 : (BfsRows n tree_edges goods rows (k + 1))) (PreH28 : (OutPrefix n s tree_edges goods out (v - 1))) (PreH29 : (TmpPrefix n tree_edges goods v tp k)) ,
  (intArray.full (( &( "tmp_" ) ) + ((0 : Int) * sizeof(INT))) k l1)
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.seg cost 1 v out)
  ** (int64Array.undef_seg cost v (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 rows)
|--
  EX hd_2 : (List Int), EX nx_2 : (List Int), EX tlst_2 : (List Int), EX rows_2 : (List (List Int)), EX out_2 : (List Int), EX l1_2 : (List Int), EX tp0 : (List Int),
  “ (Pre k s tree_edges goods) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= s) ” &&
  “ (s <= k) ” &&
  “ (k <= 100) ” &&
  “ (k <= n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (tree_edges))) ” &&
  “ (((@Zlength Int) (edge_u)) = m) ” &&
  “ (((@Zlength Int) (edge_v)) = m) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) ” &&
  “ (1 <= v) ” &&
  “ (v <= n) ” &&
  “ (((@Zlength Int) (out_2)) = (v - 1)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= s) ” &&
  “ (((@Zlength Int) (hd_2)) = n) ” &&
  “ (((@Zlength Int) (nx_2)) = (2 * m)) ” &&
  “ (((@Zlength Int) (tlst_2)) = (2 * m)) ” &&
  “ (((@Zlength (List Int)) (rows_2)) = 105) ” &&
  “ forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows_2 __default_2))) = 100005)) ” &&
  “ (BfsRows n tree_edges goods rows_2 (k + 1)) ” &&
  “ (OutPrefix n s tree_edges goods out_2 (v - 1)) ” &&
  “ (((@Zlength Int) (l1_2)) = k) ” &&
  “ (mono_nondec l1_2) ” &&
  “ (((@Zlength Int) (tp0)) = k) ” &&
  “ (TmpPrefix n tree_edges goods v tp0 k) ” &&
  “ (Permutation tp0 l1_2) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < k)) -> (((0 : Int) <= (Znth j l1_2 (0 : Int))) ∧ ((Znth j l1_2 (0 : Int)) <= (n - 1)))) ” &&
  “ ((0 : Int) = (ZSum (((@sublist Int) ((0 : Int)) ((0 : Int)) (l1_2))))) ”
  &&  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.seg cost 1 v out_2)
  ** (int64Array.undef_seg cost v (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd_2)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx_2)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst_2)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.full ( &( "tmp_" ) ) k l1_2)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 rows_2)
) ∨
(
forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (out : (List Int)) (tp : (List Int)) (v : Int) (l1 : (List Int)) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (Permutation tp l1)) (PreH2 : (mono_nondec l1)) (PreH3 : (Pre k s tree_edges goods)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 100000)) (PreH8 : (1 <= s)) (PreH9 : (s <= k)) (PreH10 : (k <= 100)) (PreH11 : (k <= n)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k)))) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH14 : (n = ((@Zlength Int) (goods)))) (PreH15 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH16 : (((@Zlength Int) (edge_u)) = m)) (PreH17 : (((@Zlength Int) (edge_v)) = m)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH19 : (1 <= v)) (PreH20 : (v <= n)) (PreH21 : (((@Zlength Int) (out)) = (v - 1))) (PreH22 : (((@Zlength Int) (hd)) = n)) (PreH23 : (((@Zlength Int) (nx)) = (2 * m))) (PreH24 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH25 : (((@Zlength (List Int)) (rows)) = 105)) (PreH26 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH27 : (BfsRows n tree_edges goods rows (k + 1))) (PreH28 : (OutPrefix n s tree_edges goods out (v - 1))) (PreH29 : (TmpPrefix n tree_edges goods v tp k)) ,
  (intArray.full (( &( "tmp_" ) ) + ((0 : Int) * sizeof(INT))) k l1)
|--
  EX l1_2 : (List Int), EX tp0 : (List Int),
  “ (Pre k s tree_edges goods) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= s) ” &&
  “ (s <= k) ” &&
  “ (k <= 100) ” &&
  “ (k <= n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (tree_edges))) ” &&
  “ (((@Zlength Int) (edge_u)) = m) ” &&
  “ (((@Zlength Int) (edge_v)) = m) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) ” &&
  “ (1 <= v) ” &&
  “ (v <= n) ” &&
  “ (((@Zlength Int) (out)) = (v - 1)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= s) ” &&
  “ (((@Zlength Int) (hd)) = n) ” &&
  “ (((@Zlength Int) (nx)) = (2 * m)) ” &&
  “ (((@Zlength Int) (tlst)) = (2 * m)) ” &&
  “ (((@Zlength (List Int)) (rows)) = 105) ” &&
  “ forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005)) ” &&
  “ (BfsRows n tree_edges goods rows (k + 1)) ” &&
  “ (OutPrefix n s tree_edges goods out (v - 1)) ” &&
  “ (((@Zlength Int) (l1_2)) = k) ” &&
  “ (mono_nondec l1_2) ” &&
  “ (((@Zlength Int) (tp0)) = k) ” &&
  “ (TmpPrefix n tree_edges goods v tp0 k) ” &&
  “ (Permutation tp0 l1_2) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < k)) -> (((0 : Int) <= (Znth j l1_2 (0 : Int))) ∧ ((Znth j l1_2 (0 : Int)) <= (n - 1)))) ” &&
  “ ((0 : Int) = (ZSum (((@sublist Int) ((0 : Int)) ((0 : Int)) (l1_2))))) ”
  &&  (intArray.full ( &( "tmp_" ) ) k l1_2)
)

noncomputable def solver_entail_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (out : (List Int)) (l1 : (List Int)) (v : Int) (i : Int) (tp0 : (List Int)) (sum : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < s)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k)))) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Int) (out)) = (v - 1))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= s)) (PreH23 : (((@Zlength Int) (hd)) = n)) (PreH24 : (((@Zlength Int) (nx)) = (2 * m))) (PreH25 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH26 : (((@Zlength (List Int)) (rows)) = 105)) (PreH27 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1))) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1))) (PreH30 : (((@Zlength Int) (l1)) = k)) (PreH31 : (mono_nondec l1)) (PreH32 : (((@Zlength Int) (tp0)) = k)) (PreH33 : (TmpPrefix n tree_edges goods v tp0 k)) (PreH34 : (Permutation tp0 l1)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < k)) -> (((0 : Int) <= (Znth j l1 (0 : Int))) ∧ ((Znth j l1 (0 : Int)) <= (n - 1))))) (PreH36 : (sum = (ZSum (((@sublist Int) ((0 : Int)) (i) (l1)))))) ,
  (intArray.full ( &( "tmp_" ) ) k l1)
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.seg cost 1 v out)
  ** (int64Array.undef_seg cost v (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 rows)
|--
  EX hd_2 : (List Int), EX nx_2 : (List Int), EX tlst_2 : (List Int), EX rows_2 : (List (List Int)), EX out_2 : (List Int), EX l1_2 : (List Int), EX tp0_2 : (List Int),
  “ (Pre k s tree_edges goods) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= s) ” &&
  “ (s <= k) ” &&
  “ (k <= 100) ” &&
  “ (k <= n) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k))) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default)))))) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (tree_edges))) ” &&
  “ (((@Zlength Int) (edge_u)) = m) ” &&
  “ (((@Zlength Int) (edge_v)) = m) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default)))))) ” &&
  “ (1 <= v) ” &&
  “ (v <= n) ” &&
  “ (((@Zlength Int) (out_2)) = (v - 1)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= s) ” &&
  “ (((@Zlength Int) (hd_2)) = n) ” &&
  “ (((@Zlength Int) (nx_2)) = (2 * m)) ” &&
  “ (((@Zlength Int) (tlst_2)) = (2 * m)) ” &&
  “ (((@Zlength (List Int)) (rows_2)) = 105) ” &&
  “ forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows_2 __default_2))) = 100005)) ” &&
  “ (BfsRows n tree_edges goods rows_2 (k + 1)) ” &&
  “ (OutPrefix n s tree_edges goods out_2 (v - 1)) ” &&
  “ (((@Zlength Int) (l1_2)) = k) ” &&
  “ (mono_nondec l1_2) ” &&
  “ (((@Zlength Int) (tp0_2)) = k) ” &&
  “ (TmpPrefix n tree_edges goods v tp0_2 k) ” &&
  “ (Permutation tp0_2 l1_2) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < k)) -> (((0 : Int) <= (Znth j l1_2 (0 : Int))) ∧ ((Znth j l1_2 (0 : Int)) <= (n - 1)))) ” &&
  “ ((sum + (Znth i l1 (0 : Int))) = (ZSum (((@sublist Int) ((0 : Int)) ((i + 1)) (l1_2))))) ”
  &&  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.seg cost 1 v out_2)
  ** (int64Array.undef_seg cost v (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd_2)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx_2)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst_2)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.full ( &( "tmp_" ) ) k l1_2)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 rows_2)
) ∨
(
forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (out : (List Int)) (l1 : (List Int)) (v : Int) (i : Int) (tp0 : (List Int)) (sum : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < s)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k)))) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Int) (out)) = (v - 1))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= s)) (PreH23 : (((@Zlength Int) (hd)) = n)) (PreH24 : (((@Zlength Int) (nx)) = (2 * m))) (PreH25 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH26 : (((@Zlength (List Int)) (rows)) = 105)) (PreH27 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1))) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1))) (PreH30 : (((@Zlength Int) (l1)) = k)) (PreH31 : (mono_nondec l1)) (PreH32 : (((@Zlength Int) (tp0)) = k)) (PreH33 : (TmpPrefix n tree_edges goods v tp0 k)) (PreH34 : (Permutation tp0 l1)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < k)) -> (((0 : Int) <= (Znth j l1 (0 : Int))) ∧ ((Znth j l1 (0 : Int)) <= (n - 1))))) (PreH36 : (sum = (ZSum (((@sublist Int) ((0 : Int)) (i) (l1)))))) ,
  TT && emp 
|--
  “ ((sum + (Znth i l1 (0 : Int))) = (ZSum (((@sublist Int) ((0 : Int)) ((i + 1)) (l1))))) ” &&
  “ (Permutation l1 l1) ” &&
  “ (TmpPrefix n tree_edges goods v l1 k) ”
  &&  emp
)

noncomputable def solver_entail_wit_13_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (out : (List Int)) (l1 : (List Int)) (v : Int) (i : Int) (tp0 : (List Int)) (sum : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < s)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k)))) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Int) (out)) = (v - 1))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= s)) (PreH23 : (((@Zlength Int) (hd)) = n)) (PreH24 : (((@Zlength Int) (nx)) = (2 * m))) (PreH25 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH26 : (((@Zlength (List Int)) (rows)) = 105)) (PreH27 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1))) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1))) (PreH30 : (((@Zlength Int) (l1)) = k)) (PreH31 : (mono_nondec l1)) (PreH32 : (((@Zlength Int) (tp0)) = k)) (PreH33 : (TmpPrefix n tree_edges goods v tp0 k)) (PreH34 : (Permutation tp0 l1)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < k)) -> (((0 : Int) <= (Znth j l1 (0 : Int))) ∧ ((Znth j l1 (0 : Int)) <= (n - 1))))) (PreH36 : (sum = (ZSum (((@sublist Int) ((0 : Int)) (i) (l1)))))) ,
  ((sum + (Znth i l1 (0 : Int))) = (ZSum (((@sublist Int) ((0 : Int)) ((i + 1)) (l1)))))

noncomputable def solver_entail_wit_13_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (out : (List Int)) (l1 : (List Int)) (v : Int) (i : Int) (tp0 : (List Int)) (sum : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < s)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k)))) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Int) (out)) = (v - 1))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= s)) (PreH23 : (((@Zlength Int) (hd)) = n)) (PreH24 : (((@Zlength Int) (nx)) = (2 * m))) (PreH25 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH26 : (((@Zlength (List Int)) (rows)) = 105)) (PreH27 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1))) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1))) (PreH30 : (((@Zlength Int) (l1)) = k)) (PreH31 : (mono_nondec l1)) (PreH32 : (((@Zlength Int) (tp0)) = k)) (PreH33 : (TmpPrefix n tree_edges goods v tp0 k)) (PreH34 : (Permutation tp0 l1)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < k)) -> (((0 : Int) <= (Znth j l1 (0 : Int))) ∧ ((Znth j l1 (0 : Int)) <= (n - 1))))) (PreH36 : (sum = (ZSum (((@sublist Int) ((0 : Int)) (i) (l1)))))) ,
  (Permutation l1 l1)

noncomputable def solver_entail_wit_13_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (out : (List Int)) (l1 : (List Int)) (v : Int) (i : Int) (tp0 : (List Int)) (sum : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < s)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k)))) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Int) (out)) = (v - 1))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= s)) (PreH23 : (((@Zlength Int) (hd)) = n)) (PreH24 : (((@Zlength Int) (nx)) = (2 * m))) (PreH25 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH26 : (((@Zlength (List Int)) (rows)) = 105)) (PreH27 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1))) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1))) (PreH30 : (((@Zlength Int) (l1)) = k)) (PreH31 : (mono_nondec l1)) (PreH32 : (((@Zlength Int) (tp0)) = k)) (PreH33 : (TmpPrefix n tree_edges goods v tp0 k)) (PreH34 : (Permutation tp0 l1)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < k)) -> (((0 : Int) <= (Znth j l1 (0 : Int))) ∧ ((Znth j l1 (0 : Int)) <= (n - 1))))) (PreH36 : (sum = (ZSum (((@sublist Int) ((0 : Int)) (i) (l1)))))) ,
  (TmpPrefix n tree_edges goods v l1 k)

noncomputable def solver_entail_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (out : (List Int)) (l1 : (List Int)) (v : Int) (i : Int) (tp0 : (List Int)) (sum : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i >= s)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k)))) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Int) (out)) = (v - 1))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= s)) (PreH23 : (((@Zlength Int) (hd)) = n)) (PreH24 : (((@Zlength Int) (nx)) = (2 * m))) (PreH25 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH26 : (((@Zlength (List Int)) (rows)) = 105)) (PreH27 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1))) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1))) (PreH30 : (((@Zlength Int) (l1)) = k)) (PreH31 : (mono_nondec l1)) (PreH32 : (((@Zlength Int) (tp0)) = k)) (PreH33 : (TmpPrefix n tree_edges goods v tp0 k)) (PreH34 : (Permutation tp0 l1)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < k)) -> (((0 : Int) <= (Znth j l1 (0 : Int))) ∧ ((Znth j l1 (0 : Int)) <= (n - 1))))) (PreH36 : (sum = (ZSum (((@sublist Int) ((0 : Int)) (i) (l1)))))) ,
  (int64Array.seg cost 1 (v + 1) (out ++ (sum :: (@List.nil Int))))
  ** (int64Array.undef_seg cost (v + 1) (n + 1))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.full ( &( "tmp_" ) ) k l1)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 rows)
|--
  EX hd_2 : (List Int), EX nx_2 : (List Int), EX tlst_2 : (List Int), EX rows_2 : (List (List Int)), EX out_2 : (List Int), EX tmpl : (List Int),
  “ (Pre k s tree_edges goods) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= s) ” &&
  “ (s <= k) ” &&
  “ (k <= 100) ” &&
  “ (k <= n) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k))) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default)))))) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (tree_edges))) ” &&
  “ (((@Zlength Int) (edge_u)) = m) ” &&
  “ (((@Zlength Int) (edge_v)) = m) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default)))))) ” &&
  “ (2 <= (v + 1)) ” &&
  “ ((v + 1) <= (n + 1)) ” &&
  “ (((@Zlength Int) (out_2)) = ((v + 1) - 1)) ” &&
  “ (((@Zlength Int) (hd_2)) = n) ” &&
  “ (((@Zlength Int) (nx_2)) = (2 * m)) ” &&
  “ (((@Zlength Int) (tlst_2)) = (2 * m)) ” &&
  “ (((@Zlength (List Int)) (rows_2)) = 105) ” &&
  “ forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows_2 __default_2))) = 100005)) ” &&
  “ (BfsRows n tree_edges goods rows_2 (k + 1)) ” &&
  “ (OutPrefix n s tree_edges goods out_2 ((v + 1) - 1)) ” &&
  “ (((@Zlength Int) (tmpl)) = k) ”
  &&  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.seg cost 1 (v + 1) out_2)
  ** (int64Array.undef_seg cost (v + 1) (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd_2)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx_2)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst_2)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.full ( &( "tmp_" ) ) k tmpl)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 rows_2)
) ∨
(
forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (out : (List Int)) (l1 : (List Int)) (v : Int) (i : Int) (tp0 : (List Int)) (sum : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i >= s)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k)))) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Int) (out)) = (v - 1))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= s)) (PreH23 : (((@Zlength Int) (hd)) = n)) (PreH24 : (((@Zlength Int) (nx)) = (2 * m))) (PreH25 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH26 : (((@Zlength (List Int)) (rows)) = 105)) (PreH27 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1))) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1))) (PreH30 : (((@Zlength Int) (l1)) = k)) (PreH31 : (mono_nondec l1)) (PreH32 : (((@Zlength Int) (tp0)) = k)) (PreH33 : (TmpPrefix n tree_edges goods v tp0 k)) (PreH34 : (Permutation tp0 l1)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < k)) -> (((0 : Int) <= (Znth j l1 (0 : Int))) ∧ ((Znth j l1 (0 : Int)) <= (n - 1))))) (PreH36 : (sum = (ZSum (((@sublist Int) ((0 : Int)) (i) (l1)))))) ,
  TT && emp 
|--
  “ (OutPrefix n s tree_edges goods (out ++ (sum :: (@List.nil Int))) ((v + 1) - 1)) ” &&
  “ (((@Zlength Int) ((out ++ (sum :: (@List.nil Int))))) = ((v + 1) - 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_14_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (out : (List Int)) (l1 : (List Int)) (v : Int) (i : Int) (tp0 : (List Int)) (sum : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i >= s)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k)))) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Int) (out)) = (v - 1))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= s)) (PreH23 : (((@Zlength Int) (hd)) = n)) (PreH24 : (((@Zlength Int) (nx)) = (2 * m))) (PreH25 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH26 : (((@Zlength (List Int)) (rows)) = 105)) (PreH27 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1))) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1))) (PreH30 : (((@Zlength Int) (l1)) = k)) (PreH31 : (mono_nondec l1)) (PreH32 : (((@Zlength Int) (tp0)) = k)) (PreH33 : (TmpPrefix n tree_edges goods v tp0 k)) (PreH34 : (Permutation tp0 l1)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < k)) -> (((0 : Int) <= (Znth j l1 (0 : Int))) ∧ ((Znth j l1 (0 : Int)) <= (n - 1))))) (PreH36 : (sum = (ZSum (((@sublist Int) ((0 : Int)) (i) (l1)))))) ,
  (OutPrefix n s tree_edges goods (out ++ (sum :: (@List.nil Int))) ((v + 1) - 1))

noncomputable def solver_entail_wit_14_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (out : (List Int)) (l1 : (List Int)) (v : Int) (i : Int) (tp0 : (List Int)) (sum : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i >= s)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k)))) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Int) (out)) = (v - 1))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= s)) (PreH23 : (((@Zlength Int) (hd)) = n)) (PreH24 : (((@Zlength Int) (nx)) = (2 * m))) (PreH25 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH26 : (((@Zlength (List Int)) (rows)) = 105)) (PreH27 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1))) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1))) (PreH30 : (((@Zlength Int) (l1)) = k)) (PreH31 : (mono_nondec l1)) (PreH32 : (((@Zlength Int) (tp0)) = k)) (PreH33 : (TmpPrefix n tree_edges goods v tp0 k)) (PreH34 : (Permutation tp0 l1)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < k)) -> (((0 : Int) <= (Znth j l1 (0 : Int))) ∧ ((Znth j l1 (0 : Int)) <= (n - 1))))) (PreH36 : (sum = (ZSum (((@sublist Int) ((0 : Int)) (i) (l1)))))) ,
  (((@Zlength Int) ((out ++ (sum :: (@List.nil Int))))) = ((v + 1) - 1))

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (out : (List Int)) (tmpl : (List Int)) (v : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (v > n)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k)))) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH18 : (2 <= v)) (PreH19 : (v <= (n + 1))) (PreH20 : (((@Zlength Int) (out)) = (v - 1))) (PreH21 : (((@Zlength Int) (hd)) = n)) (PreH22 : (((@Zlength Int) (nx)) = (2 * m))) (PreH23 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH24 : (((@Zlength (List Int)) (rows)) = 105)) (PreH25 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH26 : (BfsRows n tree_edges goods rows (k + 1))) (PreH27 : (OutPrefix n s tree_edges goods out (v - 1))) (PreH28 : (((@Zlength Int) (tmpl)) = k)) ,
  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.seg cost 1 v out)
  ** (int64Array.undef_seg cost v (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.full ( &( "tmp_" ) ) k tmpl)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 rows)
|--
  EX out_2 : (List Int), EX head_after : (List Int), EX nxt_after : (List Int), EX to_after : (List Int), EX tmp_after : (List Int), EX dist_after : (List (List Int)),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_lib.Spec  k s tree_edges goods out_2) ” &&
  “ (((@Zlength Int) (out_2)) = n) ” &&
  “ (((@Zlength (List Int)) (dist_after)) = 105) ” &&
  “ forall (c : Int), ((((0 : Int) <= c) ∧ (c < 105)) -> (((@Zlength Int) ((Znth c dist_after __default_2))) = 100005)) ”
  &&  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.seg cost 1 (n + 1) out_2)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) head_after)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nxt_after)
  ** (intArray.full ( &( "to_" ) ) (2 * m) to_after)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.full ( &( "tmp_" ) ) k tmp_after)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_after)
) ∨
(
forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (out : (List Int)) (tmpl : (List Int)) (v : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (v > n)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k)))) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH18 : (2 <= v)) (PreH19 : (v <= (n + 1))) (PreH20 : (((@Zlength Int) (out)) = (v - 1))) (PreH21 : (((@Zlength Int) (hd)) = n)) (PreH22 : (((@Zlength Int) (nx)) = (2 * m))) (PreH23 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH24 : (((@Zlength (List Int)) (rows)) = 105)) (PreH25 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH26 : (BfsRows n tree_edges goods rows (k + 1))) (PreH27 : (OutPrefix n s tree_edges goods out (v - 1))) (PreH28 : (((@Zlength Int) (tmpl)) = k)) ,
  (int64Array.seg cost 1 v out)
|--
  EX out_2 : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_lib.Spec  k s tree_edges goods out_2) ” &&
  “ (((@Zlength Int) (out_2)) = n) ” &&
  “ (((@Zlength (List Int)) (rows)) = 105) ” &&
  “ forall (c : Int), ((((0 : Int) <= c) ∧ (c < 105)) -> (((@Zlength Int) ((Znth c rows __default_2))) = 100005)) ”
  &&  (int64Array.seg cost 1 (n + 1) out_2)
)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (dist_before : (List (List Int))) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd0 : (List Int)) (v : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (v <= n)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k)))) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= (n + 1))) (PreH20 : (((@Zlength Int) (hd0)) = (v - 1))) (PreH21 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (v - 1))) -> ((Znth j hd0 (0 : Int)) = (-1)))) (PreH22 : (((@Zlength (List Int)) (dist_before)) = 105)) (PreH23 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005))) ,
  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 v hd0)
  ** (intArray.undef_seg ( &( "head_" ) ) v (n + 1))
  ** (intArray.undef_full ( &( "nxt_" ) ) (2 * m))
  ** (intArray.undef_full ( &( "to_" ) ) (2 * m))
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)
|--
  “ (v <= n) ” &&
  “ (Pre k s tree_edges goods) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= s) ” &&
  “ (s <= k) ” &&
  “ (k <= 100) ” &&
  “ (k <= n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (tree_edges))) ” &&
  “ (((@Zlength Int) (edge_u)) = m) ” &&
  “ (((@Zlength Int) (edge_v)) = m) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) ” &&
  “ (1 <= v) ” &&
  “ (v <= (n + 1)) ” &&
  “ (((@Zlength Int) (hd0)) = (v - 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (v - 1))) -> ((Znth j hd0 (0 : Int)) = (-1))) ” &&
  “ (((@Zlength (List Int)) (dist_before)) = 105) ” &&
  “ forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005)) ”
  &&  (((( &( "head_" ) ) + (v * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "head_" ) ) (v + 1) (n + 1))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 v hd0)
  ** (intArray.undef_full ( &( "nxt_" ) ) (2 * m))
  ** (intArray.undef_full ( &( "to_" ) ) (2 * m))
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (dist_before : (List (List Int))) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < m)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k)))) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u (0 : Int))) ∧ ((Znth i edge_u (0 : Int)) <= n)) ∧ (1 <= (Znth i edge_v (0 : Int)))) ∧ ((Znth i edge_v (0 : Int)) <= n)))) (PreH21 : (((@Zlength Int) (hd)) = n)) (PreH22 : (((@Zlength Int) (nx)) = (2 * i))) (PreH23 : (((@Zlength Int) (tlst)) = (2 * i))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst)) (PreH25 : (NxtRange i nx)) (PreH26 : (ArcToRange n i tlst)) (PreH27 : (((@Zlength (List Int)) (dist_before)) = 105)) (PreH28 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005))) ,
  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.seg ( &( "nxt_" ) ) (0 : Int) (2 * i) nx)
  ** (intArray.undef_seg ( &( "nxt_" ) ) (2 * i) (2 * m))
  ** (intArray.seg ( &( "to_" ) ) (0 : Int) (2 * i) tlst)
  ** (intArray.undef_seg ( &( "to_" ) ) (2 * i) (2 * m))
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)
|--
  “ (i < m) ” &&
  “ (Pre k s tree_edges goods) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= s) ” &&
  “ (s <= k) ” &&
  “ (k <= 100) ” &&
  “ (k <= n) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k))) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default)))))) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (tree_edges))) ” &&
  “ (((@Zlength Int) (edge_u)) = m) ” &&
  “ (((@Zlength Int) (edge_v)) = m) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((i < m) -> ((((1 <= (Znth i edge_u (0 : Int))) ∧ ((Znth i edge_u (0 : Int)) <= n)) ∧ (1 <= (Znth i edge_v (0 : Int)))) ∧ ((Znth i edge_v (0 : Int)) <= n))) ” &&
  “ (((@Zlength Int) (hd)) = n) ” &&
  “ (((@Zlength Int) (nx)) = (2 * i)) ” &&
  “ (((@Zlength Int) (tlst)) = (2 * i)) ” &&
  “ (AdjBuild n i tree_edges hd nx tlst) ” &&
  “ (NxtRange i nx) ” &&
  “ (ArcToRange n i tlst) ” &&
  “ (((@Zlength (List Int)) (dist_before)) = 105) ” &&
  “ forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005)) ”
  &&  (((ev + (i * sizeof(INT)))) # Int |-> ((Znth i edge_v (0 : Int))))
  ** (intArray.missing_i ev i (0 : Int) m edge_v)
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.seg ( &( "nxt_" ) ) (0 : Int) (2 * i) nx)
  ** (intArray.undef_seg ( &( "nxt_" ) ) (2 * i) (2 * m))
  ** (intArray.seg ( &( "to_" ) ) (0 : Int) (2 * i) tlst)
  ** (intArray.undef_seg ( &( "to_" ) ) (2 * i) (2 * m))
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (dist_before : (List (List Int))) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < m)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k)))) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u (0 : Int))) ∧ ((Znth i edge_u (0 : Int)) <= n)) ∧ (1 <= (Znth i edge_v (0 : Int)))) ∧ ((Znth i edge_v (0 : Int)) <= n)))) (PreH21 : (((@Zlength Int) (hd)) = n)) (PreH22 : (((@Zlength Int) (nx)) = (2 * i))) (PreH23 : (((@Zlength Int) (tlst)) = (2 * i))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst)) (PreH25 : (NxtRange i nx)) (PreH26 : (ArcToRange n i tlst)) (PreH27 : (((@Zlength (List Int)) (dist_before)) = 105)) (PreH28 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005))) ,
  (intArray.full ev m edge_v)
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.seg ( &( "nxt_" ) ) (0 : Int) (2 * i) nx)
  ** (intArray.undef_seg ( &( "nxt_" ) ) (2 * i) (2 * m))
  ** (intArray.seg ( &( "to_" ) ) (0 : Int) (2 * i) tlst)
  ** (intArray.undef_seg ( &( "to_" ) ) (2 * i) (2 * m))
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)
|--
  “ (i < m) ” &&
  “ (Pre k s tree_edges goods) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= s) ” &&
  “ (s <= k) ” &&
  “ (k <= 100) ” &&
  “ (k <= n) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k))) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default)))))) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (tree_edges))) ” &&
  “ (((@Zlength Int) (edge_u)) = m) ” &&
  “ (((@Zlength Int) (edge_v)) = m) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((i < m) -> ((((1 <= (Znth i edge_u (0 : Int))) ∧ ((Znth i edge_u (0 : Int)) <= n)) ∧ (1 <= (Znth i edge_v (0 : Int)))) ∧ ((Znth i edge_v (0 : Int)) <= n))) ” &&
  “ (((@Zlength Int) (hd)) = n) ” &&
  “ (((@Zlength Int) (nx)) = (2 * i)) ” &&
  “ (((@Zlength Int) (tlst)) = (2 * i)) ” &&
  “ (AdjBuild n i tree_edges hd nx tlst) ” &&
  “ (NxtRange i nx) ” &&
  “ (ArcToRange n i tlst) ” &&
  “ (((@Zlength (List Int)) (dist_before)) = 105) ” &&
  “ forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005)) ”
  &&  (((( &( "to_" ) ) + ((2 * i) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "to_" ) ) ((2 * i) + 1) (2 * m))
  ** (intArray.full ev m edge_v)
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.seg ( &( "nxt_" ) ) (0 : Int) (2 * i) nx)
  ** (intArray.undef_seg ( &( "nxt_" ) ) (2 * i) (2 * m))
  ** (intArray.seg ( &( "to_" ) ) (0 : Int) (2 * i) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (dist_before : (List (List Int))) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < m)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k)))) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u (0 : Int))) ∧ ((Znth i edge_u (0 : Int)) <= n)) ∧ (1 <= (Znth i edge_v (0 : Int)))) ∧ ((Znth i edge_v (0 : Int)) <= n)))) (PreH21 : (((@Zlength Int) (hd)) = n)) (PreH22 : (((@Zlength Int) (nx)) = (2 * i))) (PreH23 : (((@Zlength Int) (tlst)) = (2 * i))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst)) (PreH25 : (NxtRange i nx)) (PreH26 : (ArcToRange n i tlst)) (PreH27 : (((@Zlength (List Int)) (dist_before)) = 105)) (PreH28 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005))) ,
  (intArray.seg ( &( "to_" ) ) (0 : Int) ((2 * i) + 1) (tlst ++ ((Znth i edge_v (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "to_" ) ) ((2 * i) + 1) (2 * m))
  ** (intArray.full ev m edge_v)
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.seg ( &( "nxt_" ) ) (0 : Int) (2 * i) nx)
  ** (intArray.undef_seg ( &( "nxt_" ) ) (2 * i) (2 * m))
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)
|--
  “ (i < m) ” &&
  “ (Pre k s tree_edges goods) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= s) ” &&
  “ (s <= k) ” &&
  “ (k <= 100) ” &&
  “ (k <= n) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k))) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default)))))) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (tree_edges))) ” &&
  “ (((@Zlength Int) (edge_u)) = m) ” &&
  “ (((@Zlength Int) (edge_v)) = m) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((i < m) -> ((((1 <= (Znth i edge_u (0 : Int))) ∧ ((Znth i edge_u (0 : Int)) <= n)) ∧ (1 <= (Znth i edge_v (0 : Int)))) ∧ ((Znth i edge_v (0 : Int)) <= n))) ” &&
  “ (((@Zlength Int) (hd)) = n) ” &&
  “ (((@Zlength Int) (nx)) = (2 * i)) ” &&
  “ (((@Zlength Int) (tlst)) = (2 * i)) ” &&
  “ (AdjBuild n i tree_edges hd nx tlst) ” &&
  “ (NxtRange i nx) ” &&
  “ (ArcToRange n i tlst) ” &&
  “ (((@Zlength (List Int)) (dist_before)) = 105) ” &&
  “ forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005)) ”
  &&  (((eu + (i * sizeof(INT)))) # Int |-> ((Znth i edge_u (0 : Int))))
  ** (intArray.missing_i eu i (0 : Int) m edge_u)
  ** (intArray.seg ( &( "to_" ) ) (0 : Int) ((2 * i) + 1) (tlst ++ ((Znth i edge_v (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "to_" ) ) ((2 * i) + 1) (2 * m))
  ** (intArray.full ev m edge_v)
  ** (intArray.seg a 1 (n + 1) goods)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.seg ( &( "nxt_" ) ) (0 : Int) (2 * i) nx)
  ** (intArray.undef_seg ( &( "nxt_" ) ) (2 * i) (2 * m))
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (dist_before : (List (List Int))) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < m)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k)))) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u (0 : Int))) ∧ ((Znth i edge_u (0 : Int)) <= n)) ∧ (1 <= (Znth i edge_v (0 : Int)))) ∧ ((Znth i edge_v (0 : Int)) <= n)))) (PreH21 : (((@Zlength Int) (hd)) = n)) (PreH22 : (((@Zlength Int) (nx)) = (2 * i))) (PreH23 : (((@Zlength Int) (tlst)) = (2 * i))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst)) (PreH25 : (NxtRange i nx)) (PreH26 : (ArcToRange n i tlst)) (PreH27 : (((@Zlength (List Int)) (dist_before)) = 105)) (PreH28 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005))) ,
  (intArray.full eu m edge_u)
  ** (intArray.seg ( &( "to_" ) ) (0 : Int) ((2 * i) + 1) (tlst ++ ((Znth i edge_v (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "to_" ) ) ((2 * i) + 1) (2 * m))
  ** (intArray.full ev m edge_v)
  ** (intArray.seg a 1 (n + 1) goods)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.seg ( &( "nxt_" ) ) (0 : Int) (2 * i) nx)
  ** (intArray.undef_seg ( &( "nxt_" ) ) (2 * i) (2 * m))
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)
|--
  “ (i < m) ” &&
  “ (Pre k s tree_edges goods) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= s) ” &&
  “ (s <= k) ” &&
  “ (k <= 100) ” &&
  “ (k <= n) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k))) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default)))))) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (tree_edges))) ” &&
  “ (((@Zlength Int) (edge_u)) = m) ” &&
  “ (((@Zlength Int) (edge_v)) = m) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((i < m) -> ((((1 <= (Znth i edge_u (0 : Int))) ∧ ((Znth i edge_u (0 : Int)) <= n)) ∧ (1 <= (Znth i edge_v (0 : Int)))) ∧ ((Znth i edge_v (0 : Int)) <= n))) ” &&
  “ (((@Zlength Int) (hd)) = n) ” &&
  “ (((@Zlength Int) (nx)) = (2 * i)) ” &&
  “ (((@Zlength Int) (tlst)) = (2 * i)) ” &&
  “ (AdjBuild n i tree_edges hd nx tlst) ” &&
  “ (NxtRange i nx) ” &&
  “ (ArcToRange n i tlst) ” &&
  “ (((@Zlength (List Int)) (dist_before)) = 105) ” &&
  “ forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005)) ”
  &&  (((( &( "head_" ) ) + ((Znth i edge_u (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth ((Znth i edge_u (0 : Int)) - 1) hd (0 : Int))))
  ** (intArray.missing_i ( &( "head_" ) ) (Znth i edge_u (0 : Int)) 1 (n + 1) hd)
  ** (intArray.full eu m edge_u)
  ** (intArray.seg ( &( "to_" ) ) (0 : Int) ((2 * i) + 1) (tlst ++ ((Znth i edge_v (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "to_" ) ) ((2 * i) + 1) (2 * m))
  ** (intArray.full ev m edge_v)
  ** (intArray.seg a 1 (n + 1) goods)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.seg ( &( "nxt_" ) ) (0 : Int) (2 * i) nx)
  ** (intArray.undef_seg ( &( "nxt_" ) ) (2 * i) (2 * m))
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)

noncomputable def solver_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (dist_before : (List (List Int))) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < m)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k)))) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u (0 : Int))) ∧ ((Znth i edge_u (0 : Int)) <= n)) ∧ (1 <= (Znth i edge_v (0 : Int)))) ∧ ((Znth i edge_v (0 : Int)) <= n)))) (PreH21 : (((@Zlength Int) (hd)) = n)) (PreH22 : (((@Zlength Int) (nx)) = (2 * i))) (PreH23 : (((@Zlength Int) (tlst)) = (2 * i))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst)) (PreH25 : (NxtRange i nx)) (PreH26 : (ArcToRange n i tlst)) (PreH27 : (((@Zlength (List Int)) (dist_before)) = 105)) (PreH28 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005))) ,
  (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full eu m edge_u)
  ** (intArray.seg ( &( "to_" ) ) (0 : Int) ((2 * i) + 1) (tlst ++ ((Znth i edge_v (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "to_" ) ) ((2 * i) + 1) (2 * m))
  ** (intArray.full ev m edge_v)
  ** (intArray.seg a 1 (n + 1) goods)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.seg ( &( "nxt_" ) ) (0 : Int) (2 * i) nx)
  ** (intArray.undef_seg ( &( "nxt_" ) ) (2 * i) (2 * m))
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)
|--
  “ (i < m) ” &&
  “ (Pre k s tree_edges goods) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= s) ” &&
  “ (s <= k) ” &&
  “ (k <= 100) ” &&
  “ (k <= n) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k))) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default)))))) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (tree_edges))) ” &&
  “ (((@Zlength Int) (edge_u)) = m) ” &&
  “ (((@Zlength Int) (edge_v)) = m) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((i < m) -> ((((1 <= (Znth i edge_u (0 : Int))) ∧ ((Znth i edge_u (0 : Int)) <= n)) ∧ (1 <= (Znth i edge_v (0 : Int)))) ∧ ((Znth i edge_v (0 : Int)) <= n))) ” &&
  “ (((@Zlength Int) (hd)) = n) ” &&
  “ (((@Zlength Int) (nx)) = (2 * i)) ” &&
  “ (((@Zlength Int) (tlst)) = (2 * i)) ” &&
  “ (AdjBuild n i tree_edges hd nx tlst) ” &&
  “ (NxtRange i nx) ” &&
  “ (ArcToRange n i tlst) ” &&
  “ (((@Zlength (List Int)) (dist_before)) = 105) ” &&
  “ forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005)) ”
  &&  (((( &( "nxt_" ) ) + ((2 * i) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "nxt_" ) ) ((2 * i) + 1) (2 * m))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full eu m edge_u)
  ** (intArray.seg ( &( "to_" ) ) (0 : Int) ((2 * i) + 1) (tlst ++ ((Znth i edge_v (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "to_" ) ) ((2 * i) + 1) (2 * m))
  ** (intArray.full ev m edge_v)
  ** (intArray.seg a 1 (n + 1) goods)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.seg ( &( "nxt_" ) ) (0 : Int) (2 * i) nx)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)

noncomputable def solver_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (dist_before : (List (List Int))) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < m)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k)))) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u (0 : Int))) ∧ ((Znth i edge_u (0 : Int)) <= n)) ∧ (1 <= (Znth i edge_v (0 : Int)))) ∧ ((Znth i edge_v (0 : Int)) <= n)))) (PreH21 : (((@Zlength Int) (hd)) = n)) (PreH22 : (((@Zlength Int) (nx)) = (2 * i))) (PreH23 : (((@Zlength Int) (tlst)) = (2 * i))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst)) (PreH25 : (NxtRange i nx)) (PreH26 : (ArcToRange n i tlst)) (PreH27 : (((@Zlength (List Int)) (dist_before)) = 105)) (PreH28 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005))) ,
  (intArray.seg ( &( "nxt_" ) ) (0 : Int) ((2 * i) + 1) (nx ++ ((Znth ((Znth i edge_u (0 : Int)) - 1) hd (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "nxt_" ) ) ((2 * i) + 1) (2 * m))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full eu m edge_u)
  ** (intArray.seg ( &( "to_" ) ) (0 : Int) ((2 * i) + 1) (tlst ++ ((Znth i edge_v (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "to_" ) ) ((2 * i) + 1) (2 * m))
  ** (intArray.full ev m edge_v)
  ** (intArray.seg a 1 (n + 1) goods)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)
|--
  “ (i < m) ” &&
  “ (Pre k s tree_edges goods) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= s) ” &&
  “ (s <= k) ” &&
  “ (k <= 100) ” &&
  “ (k <= n) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k))) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default)))))) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (tree_edges))) ” &&
  “ (((@Zlength Int) (edge_u)) = m) ” &&
  “ (((@Zlength Int) (edge_v)) = m) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((i < m) -> ((((1 <= (Znth i edge_u (0 : Int))) ∧ ((Znth i edge_u (0 : Int)) <= n)) ∧ (1 <= (Znth i edge_v (0 : Int)))) ∧ ((Znth i edge_v (0 : Int)) <= n))) ” &&
  “ (((@Zlength Int) (hd)) = n) ” &&
  “ (((@Zlength Int) (nx)) = (2 * i)) ” &&
  “ (((@Zlength Int) (tlst)) = (2 * i)) ” &&
  “ (AdjBuild n i tree_edges hd nx tlst) ” &&
  “ (NxtRange i nx) ” &&
  “ (ArcToRange n i tlst) ” &&
  “ (((@Zlength (List Int)) (dist_before)) = 105) ” &&
  “ forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005)) ”
  &&  (((eu + (i * sizeof(INT)))) # Int |-> ((Znth i edge_u (0 : Int))))
  ** (intArray.missing_i eu i (0 : Int) m edge_u)
  ** (intArray.seg ( &( "nxt_" ) ) (0 : Int) ((2 * i) + 1) (nx ++ ((Znth ((Znth i edge_u (0 : Int)) - 1) hd (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "nxt_" ) ) ((2 * i) + 1) (2 * m))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.seg ( &( "to_" ) ) (0 : Int) ((2 * i) + 1) (tlst ++ ((Znth i edge_v (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "to_" ) ) ((2 * i) + 1) (2 * m))
  ** (intArray.full ev m edge_v)
  ** (intArray.seg a 1 (n + 1) goods)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)

noncomputable def solver_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (dist_before : (List (List Int))) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < m)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k)))) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u (0 : Int))) ∧ ((Znth i edge_u (0 : Int)) <= n)) ∧ (1 <= (Znth i edge_v (0 : Int)))) ∧ ((Znth i edge_v (0 : Int)) <= n)))) (PreH21 : (((@Zlength Int) (hd)) = n)) (PreH22 : (((@Zlength Int) (nx)) = (2 * i))) (PreH23 : (((@Zlength Int) (tlst)) = (2 * i))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst)) (PreH25 : (NxtRange i nx)) (PreH26 : (ArcToRange n i tlst)) (PreH27 : (((@Zlength (List Int)) (dist_before)) = 105)) (PreH28 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005))) ,
  (intArray.full eu m edge_u)
  ** (intArray.seg ( &( "nxt_" ) ) (0 : Int) ((2 * i) + 1) (nx ++ ((Znth ((Znth i edge_u (0 : Int)) - 1) hd (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "nxt_" ) ) ((2 * i) + 1) (2 * m))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.seg ( &( "to_" ) ) (0 : Int) ((2 * i) + 1) (tlst ++ ((Znth i edge_v (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "to_" ) ) ((2 * i) + 1) (2 * m))
  ** (intArray.full ev m edge_v)
  ** (intArray.seg a 1 (n + 1) goods)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)
|--
  “ (i < m) ” &&
  “ (Pre k s tree_edges goods) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= s) ” &&
  “ (s <= k) ” &&
  “ (k <= 100) ” &&
  “ (k <= n) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k))) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default)))))) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (tree_edges))) ” &&
  “ (((@Zlength Int) (edge_u)) = m) ” &&
  “ (((@Zlength Int) (edge_v)) = m) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((i < m) -> ((((1 <= (Znth i edge_u (0 : Int))) ∧ ((Znth i edge_u (0 : Int)) <= n)) ∧ (1 <= (Znth i edge_v (0 : Int)))) ∧ ((Znth i edge_v (0 : Int)) <= n))) ” &&
  “ (((@Zlength Int) (hd)) = n) ” &&
  “ (((@Zlength Int) (nx)) = (2 * i)) ” &&
  “ (((@Zlength Int) (tlst)) = (2 * i)) ” &&
  “ (AdjBuild n i tree_edges hd nx tlst) ” &&
  “ (NxtRange i nx) ” &&
  “ (ArcToRange n i tlst) ” &&
  “ (((@Zlength (List Int)) (dist_before)) = 105) ” &&
  “ forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005)) ”
  &&  (((( &( "head_" ) ) + ((Znth i edge_u (0 : Int)) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "head_" ) ) (Znth i edge_u (0 : Int)) 1 (n + 1) hd)
  ** (intArray.full eu m edge_u)
  ** (intArray.seg ( &( "nxt_" ) ) (0 : Int) ((2 * i) + 1) (nx ++ ((Znth ((Znth i edge_u (0 : Int)) - 1) hd (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "nxt_" ) ) ((2 * i) + 1) (2 * m))
  ** (intArray.seg ( &( "to_" ) ) (0 : Int) ((2 * i) + 1) (tlst ++ ((Znth i edge_v (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "to_" ) ) ((2 * i) + 1) (2 * m))
  ** (intArray.full ev m edge_v)
  ** (intArray.seg a 1 (n + 1) goods)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)

noncomputable def solver_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (dist_before : (List (List Int))) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < m)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k)))) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u (0 : Int))) ∧ ((Znth i edge_u (0 : Int)) <= n)) ∧ (1 <= (Znth i edge_v (0 : Int)))) ∧ ((Znth i edge_v (0 : Int)) <= n)))) (PreH21 : (((@Zlength Int) (hd)) = n)) (PreH22 : (((@Zlength Int) (nx)) = (2 * i))) (PreH23 : (((@Zlength Int) (tlst)) = (2 * i))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst)) (PreH25 : (NxtRange i nx)) (PreH26 : (ArcToRange n i tlst)) (PreH27 : (((@Zlength (List Int)) (dist_before)) = 105)) (PreH28 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005))) ,
  (intArray.seg ( &( "head_" ) ) 1 (n + 1) ((@replace_Znth Int) (((Znth i edge_u (0 : Int)) - 1)) ((2 * i)) (hd)))
  ** (intArray.full eu m edge_u)
  ** (intArray.seg ( &( "nxt_" ) ) (0 : Int) ((2 * i) + 1) (nx ++ ((Znth ((Znth i edge_u (0 : Int)) - 1) hd (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "nxt_" ) ) ((2 * i) + 1) (2 * m))
  ** (intArray.seg ( &( "to_" ) ) (0 : Int) ((2 * i) + 1) (tlst ++ ((Znth i edge_v (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "to_" ) ) ((2 * i) + 1) (2 * m))
  ** (intArray.full ev m edge_v)
  ** (intArray.seg a 1 (n + 1) goods)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)
|--
  “ (i < m) ” &&
  “ (Pre k s tree_edges goods) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= s) ” &&
  “ (s <= k) ” &&
  “ (k <= 100) ” &&
  “ (k <= n) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k))) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default)))))) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (tree_edges))) ” &&
  “ (((@Zlength Int) (edge_u)) = m) ” &&
  “ (((@Zlength Int) (edge_v)) = m) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((i < m) -> ((((1 <= (Znth i edge_u (0 : Int))) ∧ ((Znth i edge_u (0 : Int)) <= n)) ∧ (1 <= (Znth i edge_v (0 : Int)))) ∧ ((Znth i edge_v (0 : Int)) <= n))) ” &&
  “ (((@Zlength Int) (hd)) = n) ” &&
  “ (((@Zlength Int) (nx)) = (2 * i)) ” &&
  “ (((@Zlength Int) (tlst)) = (2 * i)) ” &&
  “ (AdjBuild n i tree_edges hd nx tlst) ” &&
  “ (NxtRange i nx) ” &&
  “ (ArcToRange n i tlst) ” &&
  “ (((@Zlength (List Int)) (dist_before)) = 105) ” &&
  “ forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005)) ”
  &&  (((eu + (i * sizeof(INT)))) # Int |-> ((Znth i edge_u (0 : Int))))
  ** (intArray.missing_i eu i (0 : Int) m edge_u)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) ((@replace_Znth Int) (((Znth i edge_u (0 : Int)) - 1)) ((2 * i)) (hd)))
  ** (intArray.seg ( &( "nxt_" ) ) (0 : Int) ((2 * i) + 1) (nx ++ ((Znth ((Znth i edge_u (0 : Int)) - 1) hd (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "nxt_" ) ) ((2 * i) + 1) (2 * m))
  ** (intArray.seg ( &( "to_" ) ) (0 : Int) ((2 * i) + 1) (tlst ++ ((Znth i edge_v (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "to_" ) ) ((2 * i) + 1) (2 * m))
  ** (intArray.full ev m edge_v)
  ** (intArray.seg a 1 (n + 1) goods)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)

noncomputable def solver_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (dist_before : (List (List Int))) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < m)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k)))) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u (0 : Int))) ∧ ((Znth i edge_u (0 : Int)) <= n)) ∧ (1 <= (Znth i edge_v (0 : Int)))) ∧ ((Znth i edge_v (0 : Int)) <= n)))) (PreH21 : (((@Zlength Int) (hd)) = n)) (PreH22 : (((@Zlength Int) (nx)) = (2 * i))) (PreH23 : (((@Zlength Int) (tlst)) = (2 * i))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst)) (PreH25 : (NxtRange i nx)) (PreH26 : (ArcToRange n i tlst)) (PreH27 : (((@Zlength (List Int)) (dist_before)) = 105)) (PreH28 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005))) ,
  (intArray.full eu m edge_u)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) ((@replace_Znth Int) (((Znth i edge_u (0 : Int)) - 1)) ((2 * i)) (hd)))
  ** (intArray.seg ( &( "nxt_" ) ) (0 : Int) ((2 * i) + 1) (nx ++ ((Znth ((Znth i edge_u (0 : Int)) - 1) hd (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "nxt_" ) ) ((2 * i) + 1) (2 * m))
  ** (intArray.seg ( &( "to_" ) ) (0 : Int) ((2 * i) + 1) (tlst ++ ((Znth i edge_v (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "to_" ) ) ((2 * i) + 1) (2 * m))
  ** (intArray.full ev m edge_v)
  ** (intArray.seg a 1 (n + 1) goods)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)
|--
  “ (i < m) ” &&
  “ (Pre k s tree_edges goods) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= s) ” &&
  “ (s <= k) ” &&
  “ (k <= 100) ” &&
  “ (k <= n) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k))) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default)))))) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (tree_edges))) ” &&
  “ (((@Zlength Int) (edge_u)) = m) ” &&
  “ (((@Zlength Int) (edge_v)) = m) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((i < m) -> ((((1 <= (Znth i edge_u (0 : Int))) ∧ ((Znth i edge_u (0 : Int)) <= n)) ∧ (1 <= (Znth i edge_v (0 : Int)))) ∧ ((Znth i edge_v (0 : Int)) <= n))) ” &&
  “ (((@Zlength Int) (hd)) = n) ” &&
  “ (((@Zlength Int) (nx)) = (2 * i)) ” &&
  “ (((@Zlength Int) (tlst)) = (2 * i)) ” &&
  “ (AdjBuild n i tree_edges hd nx tlst) ” &&
  “ (NxtRange i nx) ” &&
  “ (ArcToRange n i tlst) ” &&
  “ (((@Zlength (List Int)) (dist_before)) = 105) ” &&
  “ forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005)) ”
  &&  (((( &( "to_" ) ) + (((2 * i) + 1) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "to_" ) ) (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.full eu m edge_u)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) ((@replace_Znth Int) (((Znth i edge_u (0 : Int)) - 1)) ((2 * i)) (hd)))
  ** (intArray.seg ( &( "nxt_" ) ) (0 : Int) ((2 * i) + 1) (nx ++ ((Znth ((Znth i edge_u (0 : Int)) - 1) hd (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "nxt_" ) ) ((2 * i) + 1) (2 * m))
  ** (intArray.seg ( &( "to_" ) ) (0 : Int) ((2 * i) + 1) (tlst ++ ((Znth i edge_v (0 : Int)) :: (@List.nil Int))))
  ** (intArray.full ev m edge_v)
  ** (intArray.seg a 1 (n + 1) goods)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)

noncomputable def solver_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (dist_before : (List (List Int))) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < m)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k)))) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u (0 : Int))) ∧ ((Znth i edge_u (0 : Int)) <= n)) ∧ (1 <= (Znth i edge_v (0 : Int)))) ∧ ((Znth i edge_v (0 : Int)) <= n)))) (PreH21 : (((@Zlength Int) (hd)) = n)) (PreH22 : (((@Zlength Int) (nx)) = (2 * i))) (PreH23 : (((@Zlength Int) (tlst)) = (2 * i))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst)) (PreH25 : (NxtRange i nx)) (PreH26 : (ArcToRange n i tlst)) (PreH27 : (((@Zlength (List Int)) (dist_before)) = 105)) (PreH28 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005))) ,
  (intArray.seg ( &( "to_" ) ) (0 : Int) (((2 * i) + 1) + 1) ((tlst ++ ((Znth i edge_v (0 : Int)) :: (@List.nil Int))) ++ ((Znth i edge_u (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "to_" ) ) (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.full eu m edge_u)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) ((@replace_Znth Int) (((Znth i edge_u (0 : Int)) - 1)) ((2 * i)) (hd)))
  ** (intArray.seg ( &( "nxt_" ) ) (0 : Int) ((2 * i) + 1) (nx ++ ((Znth ((Znth i edge_u (0 : Int)) - 1) hd (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "nxt_" ) ) ((2 * i) + 1) (2 * m))
  ** (intArray.full ev m edge_v)
  ** (intArray.seg a 1 (n + 1) goods)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)
|--
  “ (i < m) ” &&
  “ (Pre k s tree_edges goods) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= s) ” &&
  “ (s <= k) ” &&
  “ (k <= 100) ” &&
  “ (k <= n) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k))) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default)))))) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (tree_edges))) ” &&
  “ (((@Zlength Int) (edge_u)) = m) ” &&
  “ (((@Zlength Int) (edge_v)) = m) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((i < m) -> ((((1 <= (Znth i edge_u (0 : Int))) ∧ ((Znth i edge_u (0 : Int)) <= n)) ∧ (1 <= (Znth i edge_v (0 : Int)))) ∧ ((Znth i edge_v (0 : Int)) <= n))) ” &&
  “ (((@Zlength Int) (hd)) = n) ” &&
  “ (((@Zlength Int) (nx)) = (2 * i)) ” &&
  “ (((@Zlength Int) (tlst)) = (2 * i)) ” &&
  “ (AdjBuild n i tree_edges hd nx tlst) ” &&
  “ (NxtRange i nx) ” &&
  “ (ArcToRange n i tlst) ” &&
  “ (((@Zlength (List Int)) (dist_before)) = 105) ” &&
  “ forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005)) ”
  &&  (((ev + (i * sizeof(INT)))) # Int |-> ((Znth i edge_v (0 : Int))))
  ** (intArray.missing_i ev i (0 : Int) m edge_v)
  ** (intArray.seg ( &( "to_" ) ) (0 : Int) (((2 * i) + 1) + 1) ((tlst ++ ((Znth i edge_v (0 : Int)) :: (@List.nil Int))) ++ ((Znth i edge_u (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "to_" ) ) (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.full eu m edge_u)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) ((@replace_Znth Int) (((Znth i edge_u (0 : Int)) - 1)) ((2 * i)) (hd)))
  ** (intArray.seg ( &( "nxt_" ) ) (0 : Int) ((2 * i) + 1) (nx ++ ((Znth ((Znth i edge_u (0 : Int)) - 1) hd (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "nxt_" ) ) ((2 * i) + 1) (2 * m))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)

noncomputable def solver_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (dist_before : (List (List Int))) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < m)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k)))) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u (0 : Int))) ∧ ((Znth i edge_u (0 : Int)) <= n)) ∧ (1 <= (Znth i edge_v (0 : Int)))) ∧ ((Znth i edge_v (0 : Int)) <= n)))) (PreH21 : (((@Zlength Int) (hd)) = n)) (PreH22 : (((@Zlength Int) (nx)) = (2 * i))) (PreH23 : (((@Zlength Int) (tlst)) = (2 * i))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst)) (PreH25 : (NxtRange i nx)) (PreH26 : (ArcToRange n i tlst)) (PreH27 : (((@Zlength (List Int)) (dist_before)) = 105)) (PreH28 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005))) ,
  (intArray.full ev m edge_v)
  ** (intArray.seg ( &( "to_" ) ) (0 : Int) (((2 * i) + 1) + 1) ((tlst ++ ((Znth i edge_v (0 : Int)) :: (@List.nil Int))) ++ ((Znth i edge_u (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "to_" ) ) (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.full eu m edge_u)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) ((@replace_Znth Int) (((Znth i edge_u (0 : Int)) - 1)) ((2 * i)) (hd)))
  ** (intArray.seg ( &( "nxt_" ) ) (0 : Int) ((2 * i) + 1) (nx ++ ((Znth ((Znth i edge_u (0 : Int)) - 1) hd (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "nxt_" ) ) ((2 * i) + 1) (2 * m))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)
|--
  “ (i < m) ” &&
  “ (Pre k s tree_edges goods) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= s) ” &&
  “ (s <= k) ” &&
  “ (k <= 100) ” &&
  “ (k <= n) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k))) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default)))))) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (tree_edges))) ” &&
  “ (((@Zlength Int) (edge_u)) = m) ” &&
  “ (((@Zlength Int) (edge_v)) = m) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((i < m) -> ((((1 <= (Znth i edge_u (0 : Int))) ∧ ((Znth i edge_u (0 : Int)) <= n)) ∧ (1 <= (Znth i edge_v (0 : Int)))) ∧ ((Znth i edge_v (0 : Int)) <= n))) ” &&
  “ (((@Zlength Int) (hd)) = n) ” &&
  “ (((@Zlength Int) (nx)) = (2 * i)) ” &&
  “ (((@Zlength Int) (tlst)) = (2 * i)) ” &&
  “ (AdjBuild n i tree_edges hd nx tlst) ” &&
  “ (NxtRange i nx) ” &&
  “ (ArcToRange n i tlst) ” &&
  “ (((@Zlength (List Int)) (dist_before)) = 105) ” &&
  “ forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005)) ”
  &&  (((( &( "head_" ) ) + ((Znth i edge_v (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth ((Znth i edge_v (0 : Int)) - 1) ((@replace_Znth Int) (((Znth i edge_u (0 : Int)) - 1)) ((2 * i)) (hd)) (0 : Int))))
  ** (intArray.missing_i ( &( "head_" ) ) (Znth i edge_v (0 : Int)) 1 (n + 1) ((@replace_Znth Int) (((Znth i edge_u (0 : Int)) - 1)) ((2 * i)) (hd)))
  ** (intArray.full ev m edge_v)
  ** (intArray.seg ( &( "to_" ) ) (0 : Int) (((2 * i) + 1) + 1) ((tlst ++ ((Znth i edge_v (0 : Int)) :: (@List.nil Int))) ++ ((Znth i edge_u (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "to_" ) ) (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.full eu m edge_u)
  ** (intArray.seg ( &( "nxt_" ) ) (0 : Int) ((2 * i) + 1) (nx ++ ((Znth ((Znth i edge_u (0 : Int)) - 1) hd (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "nxt_" ) ) ((2 * i) + 1) (2 * m))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)

noncomputable def solver_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (dist_before : (List (List Int))) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < m)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k)))) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u (0 : Int))) ∧ ((Znth i edge_u (0 : Int)) <= n)) ∧ (1 <= (Znth i edge_v (0 : Int)))) ∧ ((Znth i edge_v (0 : Int)) <= n)))) (PreH21 : (((@Zlength Int) (hd)) = n)) (PreH22 : (((@Zlength Int) (nx)) = (2 * i))) (PreH23 : (((@Zlength Int) (tlst)) = (2 * i))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst)) (PreH25 : (NxtRange i nx)) (PreH26 : (ArcToRange n i tlst)) (PreH27 : (((@Zlength (List Int)) (dist_before)) = 105)) (PreH28 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005))) ,
  (intArray.seg ( &( "head_" ) ) 1 (n + 1) ((@replace_Znth Int) (((Znth i edge_u (0 : Int)) - 1)) ((2 * i)) (hd)))
  ** (intArray.full ev m edge_v)
  ** (intArray.seg ( &( "to_" ) ) (0 : Int) (((2 * i) + 1) + 1) ((tlst ++ ((Znth i edge_v (0 : Int)) :: (@List.nil Int))) ++ ((Znth i edge_u (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "to_" ) ) (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.full eu m edge_u)
  ** (intArray.seg ( &( "nxt_" ) ) (0 : Int) ((2 * i) + 1) (nx ++ ((Znth ((Znth i edge_u (0 : Int)) - 1) hd (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "nxt_" ) ) ((2 * i) + 1) (2 * m))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)
|--
  “ (i < m) ” &&
  “ (Pre k s tree_edges goods) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= s) ” &&
  “ (s <= k) ” &&
  “ (k <= 100) ” &&
  “ (k <= n) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k))) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default)))))) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (tree_edges))) ” &&
  “ (((@Zlength Int) (edge_u)) = m) ” &&
  “ (((@Zlength Int) (edge_v)) = m) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((i < m) -> ((((1 <= (Znth i edge_u (0 : Int))) ∧ ((Znth i edge_u (0 : Int)) <= n)) ∧ (1 <= (Znth i edge_v (0 : Int)))) ∧ ((Znth i edge_v (0 : Int)) <= n))) ” &&
  “ (((@Zlength Int) (hd)) = n) ” &&
  “ (((@Zlength Int) (nx)) = (2 * i)) ” &&
  “ (((@Zlength Int) (tlst)) = (2 * i)) ” &&
  “ (AdjBuild n i tree_edges hd nx tlst) ” &&
  “ (NxtRange i nx) ” &&
  “ (ArcToRange n i tlst) ” &&
  “ (((@Zlength (List Int)) (dist_before)) = 105) ” &&
  “ forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005)) ”
  &&  (((( &( "nxt_" ) ) + (((2 * i) + 1) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "nxt_" ) ) (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) ((@replace_Znth Int) (((Znth i edge_u (0 : Int)) - 1)) ((2 * i)) (hd)))
  ** (intArray.full ev m edge_v)
  ** (intArray.seg ( &( "to_" ) ) (0 : Int) (((2 * i) + 1) + 1) ((tlst ++ ((Znth i edge_v (0 : Int)) :: (@List.nil Int))) ++ ((Znth i edge_u (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "to_" ) ) (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.full eu m edge_u)
  ** (intArray.seg ( &( "nxt_" ) ) (0 : Int) ((2 * i) + 1) (nx ++ ((Znth ((Znth i edge_u (0 : Int)) - 1) hd (0 : Int)) :: (@List.nil Int))))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)

noncomputable def solver_partial_solve_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (dist_before : (List (List Int))) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < m)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k)))) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u (0 : Int))) ∧ ((Znth i edge_u (0 : Int)) <= n)) ∧ (1 <= (Znth i edge_v (0 : Int)))) ∧ ((Znth i edge_v (0 : Int)) <= n)))) (PreH21 : (((@Zlength Int) (hd)) = n)) (PreH22 : (((@Zlength Int) (nx)) = (2 * i))) (PreH23 : (((@Zlength Int) (tlst)) = (2 * i))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst)) (PreH25 : (NxtRange i nx)) (PreH26 : (ArcToRange n i tlst)) (PreH27 : (((@Zlength (List Int)) (dist_before)) = 105)) (PreH28 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005))) ,
  (intArray.seg ( &( "nxt_" ) ) (0 : Int) (((2 * i) + 1) + 1) ((nx ++ ((Znth ((Znth i edge_u (0 : Int)) - 1) hd (0 : Int)) :: (@List.nil Int))) ++ ((Znth ((Znth i edge_v (0 : Int)) - 1) ((@replace_Znth Int) (((Znth i edge_u (0 : Int)) - 1)) ((2 * i)) (hd)) (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "nxt_" ) ) (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) ((@replace_Znth Int) (((Znth i edge_u (0 : Int)) - 1)) ((2 * i)) (hd)))
  ** (intArray.full ev m edge_v)
  ** (intArray.seg ( &( "to_" ) ) (0 : Int) (((2 * i) + 1) + 1) ((tlst ++ ((Znth i edge_v (0 : Int)) :: (@List.nil Int))) ++ ((Znth i edge_u (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "to_" ) ) (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.full eu m edge_u)
  ** (intArray.seg a 1 (n + 1) goods)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)
|--
  “ (i < m) ” &&
  “ (Pre k s tree_edges goods) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= s) ” &&
  “ (s <= k) ” &&
  “ (k <= 100) ” &&
  “ (k <= n) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k))) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default)))))) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (tree_edges))) ” &&
  “ (((@Zlength Int) (edge_u)) = m) ” &&
  “ (((@Zlength Int) (edge_v)) = m) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((i < m) -> ((((1 <= (Znth i edge_u (0 : Int))) ∧ ((Znth i edge_u (0 : Int)) <= n)) ∧ (1 <= (Znth i edge_v (0 : Int)))) ∧ ((Znth i edge_v (0 : Int)) <= n))) ” &&
  “ (((@Zlength Int) (hd)) = n) ” &&
  “ (((@Zlength Int) (nx)) = (2 * i)) ” &&
  “ (((@Zlength Int) (tlst)) = (2 * i)) ” &&
  “ (AdjBuild n i tree_edges hd nx tlst) ” &&
  “ (NxtRange i nx) ” &&
  “ (ArcToRange n i tlst) ” &&
  “ (((@Zlength (List Int)) (dist_before)) = 105) ” &&
  “ forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005)) ”
  &&  (((ev + (i * sizeof(INT)))) # Int |-> ((Znth i edge_v (0 : Int))))
  ** (intArray.missing_i ev i (0 : Int) m edge_v)
  ** (intArray.seg ( &( "nxt_" ) ) (0 : Int) (((2 * i) + 1) + 1) ((nx ++ ((Znth ((Znth i edge_u (0 : Int)) - 1) hd (0 : Int)) :: (@List.nil Int))) ++ ((Znth ((Znth i edge_v (0 : Int)) - 1) ((@replace_Znth Int) (((Znth i edge_u (0 : Int)) - 1)) ((2 * i)) (hd)) (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "nxt_" ) ) (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) ((@replace_Znth Int) (((Znth i edge_u (0 : Int)) - 1)) ((2 * i)) (hd)))
  ** (intArray.seg ( &( "to_" ) ) (0 : Int) (((2 * i) + 1) + 1) ((tlst ++ ((Znth i edge_v (0 : Int)) :: (@List.nil Int))) ++ ((Znth i edge_u (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "to_" ) ) (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.full eu m edge_u)
  ** (intArray.seg a 1 (n + 1) goods)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)

noncomputable def solver_partial_solve_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (dist_before : (List (List Int))) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < m)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k)))) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u (0 : Int))) ∧ ((Znth i edge_u (0 : Int)) <= n)) ∧ (1 <= (Znth i edge_v (0 : Int)))) ∧ ((Znth i edge_v (0 : Int)) <= n)))) (PreH21 : (((@Zlength Int) (hd)) = n)) (PreH22 : (((@Zlength Int) (nx)) = (2 * i))) (PreH23 : (((@Zlength Int) (tlst)) = (2 * i))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst)) (PreH25 : (NxtRange i nx)) (PreH26 : (ArcToRange n i tlst)) (PreH27 : (((@Zlength (List Int)) (dist_before)) = 105)) (PreH28 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005))) ,
  (intArray.full ev m edge_v)
  ** (intArray.seg ( &( "nxt_" ) ) (0 : Int) (((2 * i) + 1) + 1) ((nx ++ ((Znth ((Znth i edge_u (0 : Int)) - 1) hd (0 : Int)) :: (@List.nil Int))) ++ ((Znth ((Znth i edge_v (0 : Int)) - 1) ((@replace_Znth Int) (((Znth i edge_u (0 : Int)) - 1)) ((2 * i)) (hd)) (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "nxt_" ) ) (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) ((@replace_Znth Int) (((Znth i edge_u (0 : Int)) - 1)) ((2 * i)) (hd)))
  ** (intArray.seg ( &( "to_" ) ) (0 : Int) (((2 * i) + 1) + 1) ((tlst ++ ((Znth i edge_v (0 : Int)) :: (@List.nil Int))) ++ ((Znth i edge_u (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "to_" ) ) (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.full eu m edge_u)
  ** (intArray.seg a 1 (n + 1) goods)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)
|--
  “ (i < m) ” &&
  “ (Pre k s tree_edges goods) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= s) ” &&
  “ (s <= k) ” &&
  “ (k <= 100) ” &&
  “ (k <= n) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k))) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default)))))) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (tree_edges))) ” &&
  “ (((@Zlength Int) (edge_u)) = m) ” &&
  “ (((@Zlength Int) (edge_v)) = m) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((i < m) -> ((((1 <= (Znth i edge_u (0 : Int))) ∧ ((Znth i edge_u (0 : Int)) <= n)) ∧ (1 <= (Znth i edge_v (0 : Int)))) ∧ ((Znth i edge_v (0 : Int)) <= n))) ” &&
  “ (((@Zlength Int) (hd)) = n) ” &&
  “ (((@Zlength Int) (nx)) = (2 * i)) ” &&
  “ (((@Zlength Int) (tlst)) = (2 * i)) ” &&
  “ (AdjBuild n i tree_edges hd nx tlst) ” &&
  “ (NxtRange i nx) ” &&
  “ (ArcToRange n i tlst) ” &&
  “ (((@Zlength (List Int)) (dist_before)) = 105) ” &&
  “ forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005)) ”
  &&  (((( &( "head_" ) ) + ((Znth i edge_v (0 : Int)) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "head_" ) ) (Znth i edge_v (0 : Int)) 1 (n + 1) ((@replace_Znth Int) (((Znth i edge_u (0 : Int)) - 1)) ((2 * i)) (hd)))
  ** (intArray.full ev m edge_v)
  ** (intArray.seg ( &( "nxt_" ) ) (0 : Int) (((2 * i) + 1) + 1) ((nx ++ ((Znth ((Znth i edge_u (0 : Int)) - 1) hd (0 : Int)) :: (@List.nil Int))) ++ ((Znth ((Znth i edge_v (0 : Int)) - 1) ((@replace_Znth Int) (((Znth i edge_u (0 : Int)) - 1)) ((2 * i)) (hd)) (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "nxt_" ) ) (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.seg ( &( "to_" ) ) (0 : Int) (((2 * i) + 1) + 1) ((tlst ++ ((Znth i edge_v (0 : Int)) :: (@List.nil Int))) ++ ((Znth i edge_u (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "to_" ) ) (((2 * i) + 1) + 1) (2 * m))
  ** (intArray.full eu m edge_u)
  ** (intArray.seg a 1 (n + 1) goods)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)

noncomputable def solver_partial_solve_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (c : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (Pre k s tree_edges goods)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= s)) (PreH7 : (s <= k)) (PreH8 : (k <= 100)) (PreH9 : (k <= n)) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k)))) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH12 : (n = ((@Zlength Int) (goods)))) (PreH13 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH14 : (((@Zlength Int) (edge_u)) = m)) (PreH15 : (((@Zlength Int) (edge_v)) = m)) (PreH16 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH17 : (1 <= c)) (PreH18 : (c <= k)) (PreH19 : (((@Zlength Int) (hd)) = n)) (PreH20 : (((@Zlength Int) (nx)) = (2 * m))) (PreH21 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH22 : (AdjBuild n m tree_edges hd nx tlst)) (PreH23 : (NxtRange m nx)) (PreH24 : (ArcToRange n m tlst)) (PreH25 : (((@Zlength (List Int)) (rows)) = 105)) (PreH26 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH27 : (BfsRows n tree_edges goods rows c)) ,
  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.missing_i ( &( "dist_" ) ) c (0 : Int) 105 100005 rows)
  ** (intArray.full ((( &( "dist_" ) ) + (c * (sizeof(INT) * 100005))) + ((0 : Int) * sizeof(INT))) 100005 (Znth c rows __default_2))
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= c) ” &&
  “ (c <= 100) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (tree_edges))) ” &&
  “ (AdjBuild n m tree_edges hd nx tlst) ” &&
  “ (NxtRange m nx) ” &&
  “ (ArcToRange n m tlst) ” &&
  “ (((@Zlength Int) ((Znth c rows __default_2))) = 100005) ” &&
  “ (Pre k s tree_edges goods) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= s) ” &&
  “ (s <= k) ” &&
  “ (k <= 100) ” &&
  “ (k <= n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (tree_edges))) ” &&
  “ (((@Zlength Int) (edge_u)) = m) ” &&
  “ (((@Zlength Int) (edge_v)) = m) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) ” &&
  “ (1 <= c) ” &&
  “ (c <= k) ” &&
  “ (((@Zlength Int) (hd)) = n) ” &&
  “ (((@Zlength Int) (nx)) = (2 * m)) ” &&
  “ (((@Zlength Int) (tlst)) = (2 * m)) ” &&
  “ (AdjBuild n m tree_edges hd nx tlst) ” &&
  “ (NxtRange m nx) ” &&
  “ (ArcToRange n m tlst) ” &&
  “ (((@Zlength (List Int)) (rows)) = 105) ” &&
  “ forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005)) ” &&
  “ (BfsRows n tree_edges goods rows c) ”
  &&  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.full ((( &( "dist_" ) ) + (c * (sizeof(INT) * 100005))) + ((0 : Int) * sizeof(INT))) 100005 (Znth c rows __default_2))
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.missing_i ( &( "dist_" ) ) c (0 : Int) 105 100005 rows)

noncomputable def solver_partial_solve_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (out : (List Int)) (tp : (List Int)) (v : Int) (c : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (c <= k)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k)))) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Int) (out)) = (v - 1))) (PreH21 : (1 <= c)) (PreH22 : (c <= (k + 1))) (PreH23 : (((@Zlength Int) (hd)) = n)) (PreH24 : (((@Zlength Int) (nx)) = (2 * m))) (PreH25 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH26 : (((@Zlength (List Int)) (rows)) = 105)) (PreH27 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1))) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1))) (PreH30 : (((@Zlength Int) (tp)) = (c - 1))) (PreH31 : (TmpPrefix n tree_edges goods v tp (c - 1))) ,
  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.seg cost 1 v out)
  ** (int64Array.undef_seg cost v (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.seg ( &( "tmp_" ) ) (0 : Int) (c - 1) tp)
  ** (intArray.undef_seg ( &( "tmp_" ) ) (c - 1) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 rows)
|--
  “ (c <= k) ” &&
  “ (Pre k s tree_edges goods) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= s) ” &&
  “ (s <= k) ” &&
  “ (k <= 100) ” &&
  “ (k <= n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (tree_edges))) ” &&
  “ (((@Zlength Int) (edge_u)) = m) ” &&
  “ (((@Zlength Int) (edge_v)) = m) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) ” &&
  “ (1 <= v) ” &&
  “ (v <= n) ” &&
  “ (((@Zlength Int) (out)) = (v - 1)) ” &&
  “ (1 <= c) ” &&
  “ (c <= (k + 1)) ” &&
  “ (((@Zlength Int) (hd)) = n) ” &&
  “ (((@Zlength Int) (nx)) = (2 * m)) ” &&
  “ (((@Zlength Int) (tlst)) = (2 * m)) ” &&
  “ (((@Zlength (List Int)) (rows)) = 105) ” &&
  “ forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005)) ” &&
  “ (BfsRows n tree_edges goods rows (k + 1)) ” &&
  “ (OutPrefix n s tree_edges goods out (v - 1)) ” &&
  “ (((@Zlength Int) (tp)) = (c - 1)) ” &&
  “ (TmpPrefix n tree_edges goods v tp (c - 1)) ”
  &&  ((((( &( "dist_" ) ) + (c * (sizeof(INT) * 100005))) + (v * sizeof(INT)))) # Int |-> (((@Znth Int) (v) ((Znth c rows __default_2)) ((0 : Int)))))
  ** (intArray.missing_i (( &( "dist_" ) ) + (c * (sizeof(INT) * 100005))) v (0 : Int) 100005 (Znth c rows __default_2))
  ** (intArray2.missing_i ( &( "dist_" ) ) c (0 : Int) 105 100005 rows)
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.seg cost 1 v out)
  ** (int64Array.undef_seg cost v (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.seg ( &( "tmp_" ) ) (0 : Int) (c - 1) tp)
  ** (intArray.undef_seg ( &( "tmp_" ) ) (c - 1) k)

noncomputable def solver_partial_solve_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (out : (List Int)) (tp : (List Int)) (v : Int) (c : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (c <= k)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k)))) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Int) (out)) = (v - 1))) (PreH21 : (1 <= c)) (PreH22 : (c <= (k + 1))) (PreH23 : (((@Zlength Int) (hd)) = n)) (PreH24 : (((@Zlength Int) (nx)) = (2 * m))) (PreH25 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH26 : (((@Zlength (List Int)) (rows)) = 105)) (PreH27 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1))) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1))) (PreH30 : (((@Zlength Int) (tp)) = (c - 1))) (PreH31 : (TmpPrefix n tree_edges goods v tp (c - 1))) ,
  (intArray2.full ( &( "dist_" ) ) 105 100005 rows)
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.seg cost 1 v out)
  ** (int64Array.undef_seg cost v (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.seg ( &( "tmp_" ) ) (0 : Int) (c - 1) tp)
  ** (intArray.undef_seg ( &( "tmp_" ) ) (c - 1) k)
|--
  “ (c <= k) ” &&
  “ (Pre k s tree_edges goods) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= s) ” &&
  “ (s <= k) ” &&
  “ (k <= 100) ” &&
  “ (k <= n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (tree_edges))) ” &&
  “ (((@Zlength Int) (edge_u)) = m) ” &&
  “ (((@Zlength Int) (edge_v)) = m) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) ” &&
  “ (1 <= v) ” &&
  “ (v <= n) ” &&
  “ (((@Zlength Int) (out)) = (v - 1)) ” &&
  “ (1 <= c) ” &&
  “ (c <= (k + 1)) ” &&
  “ (((@Zlength Int) (hd)) = n) ” &&
  “ (((@Zlength Int) (nx)) = (2 * m)) ” &&
  “ (((@Zlength Int) (tlst)) = (2 * m)) ” &&
  “ (((@Zlength (List Int)) (rows)) = 105) ” &&
  “ forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005)) ” &&
  “ (BfsRows n tree_edges goods rows (k + 1)) ” &&
  “ (OutPrefix n s tree_edges goods out (v - 1)) ” &&
  “ (((@Zlength Int) (tp)) = (c - 1)) ” &&
  “ (TmpPrefix n tree_edges goods v tp (c - 1)) ”
  &&  (((( &( "tmp_" ) ) + ((c - 1) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "tmp_" ) ) ((c - 1) + 1) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 rows)
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.seg cost 1 v out)
  ** (int64Array.undef_seg cost v (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.seg ( &( "tmp_" ) ) (0 : Int) (c - 1) tp)

noncomputable def solver_partial_solve_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (out : (List Int)) (tp : (List Int)) (v : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (Pre k s tree_edges goods)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= s)) (PreH7 : (s <= k)) (PreH8 : (k <= 100)) (PreH9 : (k <= n)) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k)))) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH12 : (n = ((@Zlength Int) (goods)))) (PreH13 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH14 : (((@Zlength Int) (edge_u)) = m)) (PreH15 : (((@Zlength Int) (edge_v)) = m)) (PreH16 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default))))))) (PreH17 : (1 <= v)) (PreH18 : (v <= n)) (PreH19 : (((@Zlength Int) (out)) = (v - 1))) (PreH20 : (((@Zlength Int) (hd)) = n)) (PreH21 : (((@Zlength Int) (nx)) = (2 * m))) (PreH22 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH23 : (((@Zlength (List Int)) (rows)) = 105)) (PreH24 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH25 : (BfsRows n tree_edges goods rows (k + 1))) (PreH26 : (OutPrefix n s tree_edges goods out (v - 1))) (PreH27 : (TmpPrefix n tree_edges goods v tp k)) ,
  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.seg cost 1 v out)
  ** (int64Array.undef_seg cost v (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.full (( &( "tmp_" ) ) + ((0 : Int) * sizeof(INT))) k tp)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 rows)
|--
  “ ((0 : Int) <= k) ” &&
  “ (k <= INT_MAX) ” &&
  “ (Pre k s tree_edges goods) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= s) ” &&
  “ (s <= k) ” &&
  “ (k <= 100) ” &&
  “ (k <= n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (tree_edges))) ” &&
  “ (((@Zlength Int) (edge_u)) = m) ” &&
  “ (((@Zlength Int) (edge_v)) = m) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) ” &&
  “ (1 <= v) ” &&
  “ (v <= n) ” &&
  “ (((@Zlength Int) (out)) = (v - 1)) ” &&
  “ (((@Zlength Int) (hd)) = n) ” &&
  “ (((@Zlength Int) (nx)) = (2 * m)) ” &&
  “ (((@Zlength Int) (tlst)) = (2 * m)) ” &&
  “ (((@Zlength (List Int)) (rows)) = 105) ” &&
  “ forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005)) ” &&
  “ (BfsRows n tree_edges goods rows (k + 1)) ” &&
  “ (OutPrefix n s tree_edges goods out (v - 1)) ” &&
  “ (TmpPrefix n tree_edges goods v tp k) ”
  &&  (intArray.full (( &( "tmp_" ) ) + ((0 : Int) * sizeof(INT))) k tp)
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.seg cost 1 v out)
  ** (int64Array.undef_seg cost v (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 rows)

noncomputable def solver_partial_solve_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (out : (List Int)) (l1 : (List Int)) (v : Int) (i : Int) (tp0 : (List Int)) (sum : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < s)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k)))) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Int) (out)) = (v - 1))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= s)) (PreH23 : (((@Zlength Int) (hd)) = n)) (PreH24 : (((@Zlength Int) (nx)) = (2 * m))) (PreH25 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH26 : (((@Zlength (List Int)) (rows)) = 105)) (PreH27 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1))) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1))) (PreH30 : (((@Zlength Int) (l1)) = k)) (PreH31 : (mono_nondec l1)) (PreH32 : (((@Zlength Int) (tp0)) = k)) (PreH33 : (TmpPrefix n tree_edges goods v tp0 k)) (PreH34 : (Permutation tp0 l1)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < k)) -> (((0 : Int) <= (Znth j l1 (0 : Int))) ∧ ((Znth j l1 (0 : Int)) <= (n - 1))))) (PreH36 : (sum = (ZSum (((@sublist Int) ((0 : Int)) (i) (l1)))))) ,
  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.seg cost 1 v out)
  ** (int64Array.undef_seg cost v (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.full ( &( "tmp_" ) ) k l1)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 rows)
|--
  “ (i < s) ” &&
  “ (Pre k s tree_edges goods) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= s) ” &&
  “ (s <= k) ” &&
  “ (k <= 100) ” &&
  “ (k <= n) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k))) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default)))))) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (tree_edges))) ” &&
  “ (((@Zlength Int) (edge_u)) = m) ” &&
  “ (((@Zlength Int) (edge_v)) = m) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default)))))) ” &&
  “ (1 <= v) ” &&
  “ (v <= n) ” &&
  “ (((@Zlength Int) (out)) = (v - 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= s) ” &&
  “ (((@Zlength Int) (hd)) = n) ” &&
  “ (((@Zlength Int) (nx)) = (2 * m)) ” &&
  “ (((@Zlength Int) (tlst)) = (2 * m)) ” &&
  “ (((@Zlength (List Int)) (rows)) = 105) ” &&
  “ forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005)) ” &&
  “ (BfsRows n tree_edges goods rows (k + 1)) ” &&
  “ (OutPrefix n s tree_edges goods out (v - 1)) ” &&
  “ (((@Zlength Int) (l1)) = k) ” &&
  “ (mono_nondec l1) ” &&
  “ (((@Zlength Int) (tp0)) = k) ” &&
  “ (TmpPrefix n tree_edges goods v tp0 k) ” &&
  “ (Permutation tp0 l1) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < k)) -> (((0 : Int) <= (Znth j l1 (0 : Int))) ∧ ((Znth j l1 (0 : Int)) <= (n - 1)))) ” &&
  “ (sum = (ZSum (((@sublist Int) ((0 : Int)) (i) (l1))))) ”
  &&  (((( &( "tmp_" ) ) + (i * sizeof(INT)))) # Int |-> ((Znth i l1 (0 : Int))))
  ** (intArray.missing_i ( &( "tmp_" ) ) i (0 : Int) k l1)
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.seg cost 1 v out)
  ** (int64Array.undef_seg cost v (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 rows)

noncomputable def solver_partial_solve_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tree_edges : (List (Int × Int))) (goods : (List Int)) (edge_u : (List Int)) (edge_v : (List Int)) (n : Int) (m : Int) (k : Int) (s : Int) (a : Int) (eu : Int) (ev : Int) (cost : Int) (hd : (List Int)) (nx : (List Int)) (tlst : (List Int)) (rows : (List (List Int))) (out : (List Int)) (l1 : (List Int)) (v : Int) (i : Int) (tp0 : (List Int)) (sum : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i >= s)) (PreH2 : (Pre k s tree_edges goods)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k)))) (PreH12 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH13 : (n = ((@Zlength Int) (goods)))) (PreH14 : (m = ((@Zlength (Int × Int)) (tree_edges)))) (PreH15 : (((@Zlength Int) (edge_u)) = m)) (PreH16 : (((@Zlength Int) (edge_v)) = m)) (PreH17 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Int) (out)) = (v - 1))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= s)) (PreH23 : (((@Zlength Int) (hd)) = n)) (PreH24 : (((@Zlength Int) (nx)) = (2 * m))) (PreH25 : (((@Zlength Int) (tlst)) = (2 * m))) (PreH26 : (((@Zlength (List Int)) (rows)) = 105)) (PreH27 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1))) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1))) (PreH30 : (((@Zlength Int) (l1)) = k)) (PreH31 : (mono_nondec l1)) (PreH32 : (((@Zlength Int) (tp0)) = k)) (PreH33 : (TmpPrefix n tree_edges goods v tp0 k)) (PreH34 : (Permutation tp0 l1)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < k)) -> (((0 : Int) <= (Znth j l1 (0 : Int))) ∧ ((Znth j l1 (0 : Int)) <= (n - 1))))) (PreH36 : (sum = (ZSum (((@sublist Int) ((0 : Int)) (i) (l1)))))) ,
  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.seg cost 1 v out)
  ** (int64Array.undef_seg cost v (n + 1))
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.full ( &( "tmp_" ) ) k l1)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 rows)
|--
  “ (i >= s) ” &&
  “ (Pre k s tree_edges goods) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= s) ” &&
  “ (s <= k) ” &&
  “ (k <= 100) ” &&
  “ (k <= n) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k))) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default)))))) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (tree_edges))) ” &&
  “ (((@Zlength Int) (edge_u)) = m) ” &&
  “ (((@Zlength Int) (edge_v)) = m) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default)))))) ” &&
  “ (1 <= v) ” &&
  “ (v <= n) ” &&
  “ (((@Zlength Int) (out)) = (v - 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= s) ” &&
  “ (((@Zlength Int) (hd)) = n) ” &&
  “ (((@Zlength Int) (nx)) = (2 * m)) ” &&
  “ (((@Zlength Int) (tlst)) = (2 * m)) ” &&
  “ (((@Zlength (List Int)) (rows)) = 105) ” &&
  “ forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc rows __default_2))) = 100005)) ” &&
  “ (BfsRows n tree_edges goods rows (k + 1)) ” &&
  “ (OutPrefix n s tree_edges goods out (v - 1)) ” &&
  “ (((@Zlength Int) (l1)) = k) ” &&
  “ (mono_nondec l1) ” &&
  “ (((@Zlength Int) (tp0)) = k) ” &&
  “ (TmpPrefix n tree_edges goods v tp0 k) ” &&
  “ (Permutation tp0 l1) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < k)) -> (((0 : Int) <= (Znth j l1 (0 : Int))) ∧ ((Znth j l1 (0 : Int)) <= (n - 1)))) ” &&
  “ (sum = (ZSum (((@sublist Int) ((0 : Int)) (i) (l1))))) ”
  &&  (((cost + (v * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_seg cost (v + 1) (n + 1))
  ** (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.seg cost 1 v out)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.full ( &( "tmp_" ) ) k l1)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 rows)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_bfs_type_safety_wit_1 : bfs_type_safety_wit_1 (programVariables := programVariables)
  proof_of_bfs_type_safety_wit_2 : bfs_type_safety_wit_2 (programVariables := programVariables)
  proof_of_bfs_type_safety_wit_3 : bfs_type_safety_wit_3 (programVariables := programVariables)
  proof_of_bfs_type_safety_wit_4 : bfs_type_safety_wit_4 (programVariables := programVariables)
  proof_of_bfs_type_safety_wit_5 : bfs_type_safety_wit_5 (programVariables := programVariables)
  proof_of_bfs_type_safety_wit_6 : bfs_type_safety_wit_6 (programVariables := programVariables)
  proof_of_bfs_type_safety_wit_7 : bfs_type_safety_wit_7 (programVariables := programVariables)
  proof_of_bfs_type_safety_wit_8 : bfs_type_safety_wit_8 (programVariables := programVariables)
  proof_of_bfs_type_safety_wit_9 : bfs_type_safety_wit_9 (programVariables := programVariables)
  proof_of_bfs_type_safety_wit_10 : bfs_type_safety_wit_10 (programVariables := programVariables)
  proof_of_bfs_type_safety_wit_11 : bfs_type_safety_wit_11 (programVariables := programVariables)
  proof_of_bfs_type_safety_wit_12 : bfs_type_safety_wit_12 (programVariables := programVariables)
  proof_of_bfs_type_safety_wit_13 : bfs_type_safety_wit_13 (programVariables := programVariables)
  proof_of_bfs_type_safety_wit_14 : bfs_type_safety_wit_14 (programVariables := programVariables)
  proof_of_bfs_type_safety_wit_15 : bfs_type_safety_wit_15 (programVariables := programVariables)
  proof_of_bfs_type_safety_wit_16 : bfs_type_safety_wit_16 (programVariables := programVariables)
  proof_of_bfs_type_safety_wit_17 : bfs_type_safety_wit_17 (programVariables := programVariables)
  proof_of_bfs_type_safety_wit_18 : bfs_type_safety_wit_18 (programVariables := programVariables)
  proof_of_bfs_type_safety_wit_19 : bfs_type_safety_wit_19 (programVariables := programVariables)
  proof_of_bfs_type_safety_wit_20 : bfs_type_safety_wit_20 (programVariables := programVariables)
  proof_of_bfs_type_safety_wit_21 : bfs_type_safety_wit_21 (programVariables := programVariables)
  proof_of_bfs_type_safety_wit_22 : bfs_type_safety_wit_22 (programVariables := programVariables)
  proof_of_bfs_type_safety_wit_23 : bfs_type_safety_wit_23 (programVariables := programVariables)
  proof_of_bfs_type_safety_wit_24 : bfs_type_safety_wit_24 (programVariables := programVariables)
  proof_of_bfs_type_partial_solve_wit_1 : bfs_type_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_bfs_type_partial_solve_wit_2 : bfs_type_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_bfs_type_partial_solve_wit_3 : bfs_type_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_bfs_type_partial_solve_wit_4 : bfs_type_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_bfs_type_partial_solve_wit_5 : bfs_type_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_bfs_type_partial_solve_wit_6 : bfs_type_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_bfs_type_partial_solve_wit_7 : bfs_type_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_bfs_type_partial_solve_wit_8 : bfs_type_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_bfs_type_partial_solve_wit_9 : bfs_type_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_bfs_type_partial_solve_wit_10 : bfs_type_partial_solve_wit_10 (programVariables := programVariables)
  proof_of_bfs_type_partial_solve_wit_11 : bfs_type_partial_solve_wit_11 (programVariables := programVariables)
  proof_of_bfs_type_partial_solve_wit_12 : bfs_type_partial_solve_wit_12 (programVariables := programVariables)
  proof_of_bfs_type_partial_solve_wit_13 : bfs_type_partial_solve_wit_13 (programVariables := programVariables)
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
  proof_of_solver_safety_wit_35 : solver_safety_wit_35 (programVariables := programVariables)
  proof_of_solver_safety_wit_36 : solver_safety_wit_36 (programVariables := programVariables)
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
  proof_of_bfs_type_entail_wit_1 : bfs_type_entail_wit_1 (programVariables := programVariables)
  proof_of_bfs_type_entail_wit_2 : bfs_type_entail_wit_2 (programVariables := programVariables)
  proof_of_bfs_type_entail_wit_3 : bfs_type_entail_wit_3 (programVariables := programVariables)
  proof_of_bfs_type_entail_wit_4_1 : bfs_type_entail_wit_4_1 (programVariables := programVariables)
  proof_of_bfs_type_entail_wit_4_2 : bfs_type_entail_wit_4_2 (programVariables := programVariables)
  proof_of_bfs_type_entail_wit_5 : bfs_type_entail_wit_5 (programVariables := programVariables)
  proof_of_bfs_type_entail_wit_6 : bfs_type_entail_wit_6 (programVariables := programVariables)
  proof_of_bfs_type_entail_wit_7 : bfs_type_entail_wit_7 (programVariables := programVariables)
  proof_of_bfs_type_entail_wit_8_1 : bfs_type_entail_wit_8_1 (programVariables := programVariables)
  proof_of_bfs_type_entail_wit_8_2 : bfs_type_entail_wit_8_2 (programVariables := programVariables)
  proof_of_bfs_type_entail_wit_9 : bfs_type_entail_wit_9 (programVariables := programVariables)
  proof_of_bfs_type_return_wit_1 : bfs_type_return_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_34 : solver_safety_wit_34 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3 : solver_entail_wit_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_4 : solver_entail_wit_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_5 : solver_entail_wit_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_6 : solver_entail_wit_6 (programVariables := programVariables)
  proof_of_solver_entail_wit_7 : solver_entail_wit_7 (programVariables := programVariables)
  proof_of_solver_entail_wit_8 : solver_entail_wit_8 (programVariables := programVariables)
  proof_of_solver_entail_wit_9_1 : solver_entail_wit_9_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_9_2 : solver_entail_wit_9_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_10 : solver_entail_wit_10 (programVariables := programVariables)
  proof_of_solver_entail_wit_11 : solver_entail_wit_11 (programVariables := programVariables)
  proof_of_solver_entail_wit_12 : solver_entail_wit_12 (programVariables := programVariables)
  proof_of_solver_entail_wit_13 : solver_entail_wit_13 (programVariables := programVariables)
  proof_of_solver_entail_wit_14 : solver_entail_wit_14 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal
