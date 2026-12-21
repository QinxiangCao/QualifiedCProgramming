import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P057_1067B_multihedgehog_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def bfs_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : ((0 : Int) <= src)) (PreH5 : (src < nv)) (PreH6 : (GraphPre nv edges)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  ((( &( "r" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |-> ((0 : Int)))
  ** (intArray.undef_full retval nv)
  ** ((( &( "q" ) )) # Ptr |-> (retval))
  ** ((( &( "src" ) )) # Int |-> (src))
  ** ((( &( "parent" ) )) # Ptr |-> (parent))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full_shape parent nv)
  ** (intArray.full_shape dist nv)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def bfs_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : ((0 : Int) <= src)) (PreH5 : (src < nv)) (PreH6 : (GraphPre nv edges)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  ((( &( "l" ) )) # Int |->_)
  ** (intArray.undef_full retval nv)
  ** ((( &( "q" ) )) # Ptr |-> (retval))
  ** ((( &( "src" ) )) # Int |-> (src))
  ** ((( &( "parent" ) )) # Ptr |-> (parent))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full_shape parent nv)
  ** (intArray.full_shape dist nv)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def bfs_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : ((0 : Int) <= src)) (PreH5 : (src < nv)) (PreH6 : (GraphPre nv edges)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  (((retval + ((0 : Int) * sizeof(INT)))) # Int |-> (src))
  ** (intArray.undef_seg retval 1 nv)
  ** ((( &( "r" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "l" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "q" ) )) # Ptr |-> (retval))
  ** ((( &( "src" ) )) # Int |-> (src))
  ** ((( &( "parent" ) )) # Ptr |-> (parent))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full_shape parent nv)
  ** (intArray.full_shape dist nv)
|--
  “ (((0 : Int) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((0 : Int) + 1)) ”

noncomputable def bfs_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : ((0 : Int) <= src)) (PreH5 : (src < nv)) (PreH6 : (GraphPre nv edges)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  (((retval + ((0 : Int) * sizeof(INT)))) # Int |-> (src))
  ** (intArray.undef_seg retval 1 nv)
  ** ((( &( "r" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "l" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "q" ) )) # Ptr |-> (retval))
  ** ((( &( "src" ) )) # Int |-> (src))
  ** ((( &( "parent" ) )) # Ptr |-> (parent))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full_shape parent nv)
  ** (intArray.full_shape dist nv)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def bfs_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : ((0 : Int) <= src)) (PreH5 : (src < nv)) (PreH6 : (GraphPre nv edges)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  ((( &( "i" ) )) # Int |->_)
  ** (((retval + ((0 : Int) * sizeof(INT)))) # Int |-> (src))
  ** (intArray.undef_seg retval 1 nv)
  ** ((( &( "r" ) )) # Int |-> (((0 : Int) + 1)))
  ** ((( &( "l" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "q" ) )) # Ptr |-> (retval))
  ** ((( &( "src" ) )) # Int |-> (src))
  ** ((( &( "parent" ) )) # Ptr |-> (parent))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full_shape parent nv)
  ** (intArray.full_shape dist nv)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def bfs_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (i : Int) (q : Int) ,
forall (PreH1 : (i < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : ((0 : Int) <= src)) (PreH5 : (src < nv)) (PreH6 : (GraphPre nv edges)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH8 : (l = (0 : Int))) (PreH9 : (r = 1)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= nv)) (PreH12 : (((@Zlength Int) (parent_data)) = nv)) (PreH13 : (((@Zlength Int) (dist_data)) = nv)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j parent_data (0 : Int)) = (-1)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j dist_data (0 : Int)) = (-1)))) ,
  ((( &( "parent" ) )) # Ptr |-> (parent))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "src" ) )) # Int |-> (src))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** (intArray.seg q (0 : Int) 1 (src :: (@List.nil Int)))
  ** (intArray.undef_seg q 1 nv)
  ** (intArray.full parent nv parent_data)
  ** (intArray.full dist nv dist_data)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def bfs_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (i : Int) (q : Int) ,
forall (PreH1 : (i < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : ((0 : Int) <= src)) (PreH5 : (src < nv)) (PreH6 : (GraphPre nv edges)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH8 : (l = (0 : Int))) (PreH9 : (r = 1)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= nv)) (PreH12 : (((@Zlength Int) (parent_data)) = nv)) (PreH13 : (((@Zlength Int) (dist_data)) = nv)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j parent_data (0 : Int)) = (-1)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j dist_data (0 : Int)) = (-1)))) ,
  ((( &( "parent" ) )) # Ptr |-> (parent))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "src" ) )) # Int |-> (src))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** (intArray.seg q (0 : Int) 1 (src :: (@List.nil Int)))
  ** (intArray.undef_seg q 1 nv)
  ** (intArray.full parent nv parent_data)
  ** (intArray.full dist nv dist_data)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def bfs_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (i : Int) (q : Int) ,
forall (PreH1 : (i < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : ((0 : Int) <= src)) (PreH5 : (src < nv)) (PreH6 : (GraphPre nv edges)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH8 : (l = (0 : Int))) (PreH9 : (r = 1)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= nv)) (PreH12 : (((@Zlength Int) (parent_data)) = nv)) (PreH13 : (((@Zlength Int) (dist_data)) = nv)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j parent_data (0 : Int)) = (-1)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j dist_data (0 : Int)) = (-1)))) ,
  (intArray.full dist nv ((@replace_Znth Int) (i) ((-1)) (dist_data)))
  ** ((( &( "parent" ) )) # Ptr |-> (parent))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "src" ) )) # Int |-> (src))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** (intArray.seg q (0 : Int) 1 (src :: (@List.nil Int)))
  ** (intArray.undef_seg q 1 nv)
  ** (intArray.full parent nv parent_data)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def bfs_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (i : Int) (q : Int) ,
forall (PreH1 : (i < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : ((0 : Int) <= src)) (PreH5 : (src < nv)) (PreH6 : (GraphPre nv edges)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH8 : (l = (0 : Int))) (PreH9 : (r = 1)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= nv)) (PreH12 : (((@Zlength Int) (parent_data)) = nv)) (PreH13 : (((@Zlength Int) (dist_data)) = nv)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j parent_data (0 : Int)) = (-1)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j dist_data (0 : Int)) = (-1)))) ,
  (intArray.full dist nv ((@replace_Znth Int) (i) ((-1)) (dist_data)))
  ** ((( &( "parent" ) )) # Ptr |-> (parent))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "src" ) )) # Int |-> (src))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** (intArray.seg q (0 : Int) 1 (src :: (@List.nil Int)))
  ** (intArray.undef_seg q 1 nv)
  ** (intArray.full parent nv parent_data)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def bfs_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (i : Int) (q : Int) ,
forall (PreH1 : (i < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : ((0 : Int) <= src)) (PreH5 : (src < nv)) (PreH6 : (GraphPre nv edges)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH8 : (l = (0 : Int))) (PreH9 : (r = 1)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= nv)) (PreH12 : (((@Zlength Int) (parent_data)) = nv)) (PreH13 : (((@Zlength Int) (dist_data)) = nv)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j parent_data (0 : Int)) = (-1)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j dist_data (0 : Int)) = (-1)))) ,
  (intArray.full parent nv ((@replace_Znth Int) (i) ((-1)) (parent_data)))
  ** (intArray.full dist nv ((@replace_Znth Int) (i) ((-1)) (dist_data)))
  ** ((( &( "parent" ) )) # Ptr |-> (parent))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "src" ) )) # Int |-> (src))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** (intArray.seg q (0 : Int) 1 (src :: (@List.nil Int)))
  ** (intArray.undef_seg q 1 nv)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def bfs_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (i : Int) (q : Int) ,
forall (PreH1 : (i < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : ((0 : Int) <= src)) (PreH5 : (src < nv)) (PreH6 : (GraphPre nv edges)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH8 : (l = (0 : Int))) (PreH9 : (r = 1)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= nv)) (PreH12 : (((@Zlength Int) (parent_data)) = nv)) (PreH13 : (((@Zlength Int) (dist_data)) = nv)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j parent_data (0 : Int)) = (-1)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j dist_data (0 : Int)) = (-1)))) ,
  (intArray.full parent nv ((@replace_Znth Int) (i) ((-1)) (parent_data)))
  ** (intArray.full dist nv ((@replace_Znth Int) (i) ((-1)) (dist_data)))
  ** ((( &( "parent" ) )) # Ptr |-> (parent))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "src" ) )) # Int |-> (src))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** (intArray.seg q (0 : Int) 1 (src :: (@List.nil Int)))
  ** (intArray.undef_seg q 1 nv)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def bfs_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (i : Int) (q : Int) ,
forall (PreH1 : (i >= nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : ((0 : Int) <= src)) (PreH5 : (src < nv)) (PreH6 : (GraphPre nv edges)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH8 : (l = (0 : Int))) (PreH9 : (r = 1)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= nv)) (PreH12 : (((@Zlength Int) (parent_data)) = nv)) (PreH13 : (((@Zlength Int) (dist_data)) = nv)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j parent_data (0 : Int)) = (-1)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j dist_data (0 : Int)) = (-1)))) ,
  ((( &( "parent" ) )) # Ptr |-> (parent))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "src" ) )) # Int |-> (src))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** (intArray.seg q (0 : Int) 1 (src :: (@List.nil Int)))
  ** (intArray.undef_seg q 1 nv)
  ** (intArray.full parent nv parent_data)
  ** (intArray.full dist nv dist_data)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def bfs_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (far : Int) (q : Int) ,
forall (PreH1 : (l < r)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (GraphPre nv edges)) (PreH5 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH6 : ((0 : Int) <= l)) (PreH7 : (l <= r)) (PreH8 : (r = ((@Zlength Int) (queue_data)))) (PreH9 : (r <= nv)) (PreH10 : ((0 : Int) <= far)) (PreH11 : (far < nv)) (PreH12 : forall (qindex : Int), ((((0 : Int) <= qindex) ∧ (qindex < r)) -> (((0 : Int) <= (Znth qindex queue_data (0 : Int))) ∧ ((Znth qindex queue_data (0 : Int)) < nv)))) (PreH13 : (BFSQueueState nv edges src l far queue_data parent_data dist_data)) ,
  (intArray.seg q (0 : Int) r queue_data)
  ** ((( &( "v" ) )) # Int |-> ((Znth (l - (0 : Int)) queue_data (0 : Int))))
  ** ((( &( "parent" ) )) # Ptr |-> (parent))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "src" ) )) # Int |-> (src))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "far" ) )) # Int |-> (far))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** (intArray.undef_seg q r nv)
  ** (intArray.full parent nv parent_data)
  ** (intArray.full dist nv dist_data)
|--
  “ ((l + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (l + 1)) ”

noncomputable def bfs_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (far : Int) (q : Int) ,
forall (PreH1 : (l < r)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (GraphPre nv edges)) (PreH5 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH6 : ((0 : Int) <= l)) (PreH7 : (l <= r)) (PreH8 : (r = ((@Zlength Int) (queue_data)))) (PreH9 : (r <= nv)) (PreH10 : ((0 : Int) <= far)) (PreH11 : (far < nv)) (PreH12 : forall (qindex : Int), ((((0 : Int) <= qindex) ∧ (qindex < r)) -> (((0 : Int) <= (Znth qindex queue_data (0 : Int))) ∧ ((Znth qindex queue_data (0 : Int)) < nv)))) (PreH13 : (BFSQueueState nv edges src l far queue_data parent_data dist_data)) ,
  (intArray.seg q (0 : Int) r queue_data)
  ** ((( &( "v" ) )) # Int |-> ((Znth (l - (0 : Int)) queue_data (0 : Int))))
  ** ((( &( "parent" ) )) # Ptr |-> (parent))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "src" ) )) # Int |-> (src))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "far" ) )) # Int |-> (far))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** (intArray.undef_seg q r nv)
  ** (intArray.full parent nv parent_data)
  ** (intArray.full dist nv dist_data)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def bfs_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (v : Int) (far : Int) (e : Int) (q : Int) ,
forall (PreH1 : (1 <= nv)) (PreH2 : (nv <= 100000)) (PreH3 : (GraphPre nv edges)) (PreH4 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH5 : ((0 : Int) < l)) (PreH6 : (l <= r)) (PreH7 : (r = ((@Zlength Int) (queue_data)))) (PreH8 : (r <= nv)) (PreH9 : ((0 : Int) <= v)) (PreH10 : (v < nv)) (PreH11 : ((0 : Int) <= far)) (PreH12 : (far < nv)) (PreH13 : ((-1) <= e)) (PreH14 : (e < ((2 * nv) - 2))) (PreH15 : ((e ≠ (-1)) -> (((((0 : Int) <= (Znth e to_data (0 : Int))) ∧ ((Znth e to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth e next_data (0 : Int)))) ∧ ((Znth e next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH16 : (((e ≠ (-1)) ∧ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) -> (r < nv))) (PreH17 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e)) ,
  ((( &( "parent" ) )) # Ptr |-> (parent))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "src" ) )) # Int |-> (src))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "far" ) )) # Int |-> (far))
  ** ((( &( "e" ) )) # Int |-> (e))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** (intArray.seg q (0 : Int) r queue_data)
  ** (intArray.undef_seg q r nv)
  ** (intArray.full parent nv parent_data)
  ** (intArray.full dist nv dist_data)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def bfs_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (v : Int) (far : Int) (e : Int) (q : Int) ,
forall (PreH1 : (1 <= nv)) (PreH2 : (nv <= 100000)) (PreH3 : (GraphPre nv edges)) (PreH4 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH5 : ((0 : Int) < l)) (PreH6 : (l <= r)) (PreH7 : (r = ((@Zlength Int) (queue_data)))) (PreH8 : (r <= nv)) (PreH9 : ((0 : Int) <= v)) (PreH10 : (v < nv)) (PreH11 : ((0 : Int) <= far)) (PreH12 : (far < nv)) (PreH13 : ((-1) <= e)) (PreH14 : (e < ((2 * nv) - 2))) (PreH15 : ((e ≠ (-1)) -> (((((0 : Int) <= (Znth e to_data (0 : Int))) ∧ ((Znth e to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth e next_data (0 : Int)))) ∧ ((Znth e next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH16 : (((e ≠ (-1)) ∧ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) -> (r < nv))) (PreH17 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e)) ,
  ((( &( "parent" ) )) # Ptr |-> (parent))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "src" ) )) # Int |-> (src))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "far" ) )) # Int |-> (far))
  ** ((( &( "e" ) )) # Int |-> (e))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** (intArray.seg q (0 : Int) r queue_data)
  ** (intArray.undef_seg q r nv)
  ** (intArray.full parent nv parent_data)
  ** (intArray.full dist nv dist_data)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def bfs_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (v : Int) (far : Int) (e : Int) (q : Int) ,
forall (PreH1 : (e ≠ (-1))) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (GraphPre nv edges)) (PreH5 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH6 : ((0 : Int) < l)) (PreH7 : (l <= r)) (PreH8 : (r = ((@Zlength Int) (queue_data)))) (PreH9 : (r <= nv)) (PreH10 : ((0 : Int) <= v)) (PreH11 : (v < nv)) (PreH12 : ((0 : Int) <= far)) (PreH13 : (far < nv)) (PreH14 : ((-1) <= e)) (PreH15 : (e < ((2 * nv) - 2))) (PreH16 : ((e ≠ (-1)) -> (((((0 : Int) <= (Znth e to_data (0 : Int))) ∧ ((Znth e to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth e next_data (0 : Int)))) ∧ ((Znth e next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH17 : (((e ≠ (-1)) ∧ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) -> (r < nv))) (PreH18 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e)) ,
  (intArray.full dist nv dist_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** ((( &( "parent" ) )) # Ptr |-> (parent))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "src" ) )) # Int |-> (src))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "far" ) )) # Int |-> (far))
  ** ((( &( "e" ) )) # Int |-> (e))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** (intArray.seg q (0 : Int) r queue_data)
  ** (intArray.undef_seg q r nv)
  ** (intArray.full parent nv parent_data)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def bfs_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (v : Int) (far : Int) (e : Int) (q : Int) ,
forall (PreH1 : ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : ((0 : Int) < l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Int) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : ((0 : Int) <= v)) (PreH12 : (v < nv)) (PreH13 : ((0 : Int) <= far)) (PreH14 : (far < nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e < ((2 * nv) - 2))) (PreH17 : ((e ≠ (-1)) -> (((((0 : Int) <= (Znth e to_data (0 : Int))) ∧ ((Znth e to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth e next_data (0 : Int)))) ∧ ((Znth e next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH18 : (((e ≠ (-1)) ∧ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) -> (r < nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e)) ,
  (intArray.full dist nv dist_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** ((( &( "parent" ) )) # Ptr |-> (parent))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "src" ) )) # Int |-> (src))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "far" ) )) # Int |-> (far))
  ** ((( &( "e" ) )) # Int |-> (e))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** (intArray.seg q (0 : Int) r queue_data)
  ** (intArray.undef_seg q r nv)
  ** (intArray.full parent nv parent_data)
|--
  “ (((Znth v dist_data (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth v dist_data (0 : Int)) + 1)) ”
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (v : Int) (far : Int) (e : Int) (q : Int) ,
forall (PreH1 : ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : ((0 : Int) < l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Int) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : ((0 : Int) <= v)) (PreH12 : (v < nv)) (PreH13 : ((0 : Int) <= far)) (PreH14 : (far < nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e < ((2 * nv) - 2))) (PreH17 : ((e ≠ (-1)) -> (((((0 : Int) <= (Znth e to_data (0 : Int))) ∧ ((Znth e to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth e next_data (0 : Int)))) ∧ ((Znth e next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH18 : (((e ≠ (-1)) ∧ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) -> (r < nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e)) ,
  (intArray.full dist nv dist_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** ((( &( "parent" ) )) # Ptr |-> (parent))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "src" ) )) # Int |-> (src))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "far" ) )) # Int |-> (far))
  ** ((( &( "e" ) )) # Int |-> (e))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** (intArray.seg q (0 : Int) r queue_data)
  ** (intArray.undef_seg q r nv)
  ** (intArray.full parent nv parent_data)
|--
  “ (((Znth v dist_data (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth v dist_data (0 : Int)) + 1)) ”
)

noncomputable def bfs_safety_wit_18_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (v : Int) (far : Int) (e : Int) (q : Int) ,
forall (PreH1 : ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : ((0 : Int) < l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Int) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : ((0 : Int) <= v)) (PreH12 : (v < nv)) (PreH13 : ((0 : Int) <= far)) (PreH14 : (far < nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e < ((2 * nv) - 2))) (PreH17 : ((e ≠ (-1)) -> (((((0 : Int) <= (Znth e to_data (0 : Int))) ∧ ((Znth e to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth e next_data (0 : Int)))) ∧ ((Znth e next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH18 : (((e ≠ (-1)) ∧ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) -> (r < nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e)) ,
  (intArray.full dist nv dist_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** ((( &( "parent" ) )) # Ptr |-> (parent))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "src" ) )) # Int |-> (src))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "far" ) )) # Int |-> (far))
  ** ((( &( "e" ) )) # Int |-> (e))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** (intArray.seg q (0 : Int) r queue_data)
  ** (intArray.undef_seg q r nv)
  ** (intArray.full parent nv parent_data)
|--
  “ (((Znth v dist_data (0 : Int)) + 1) <= INT_MAX) ”

noncomputable def bfs_safety_wit_18_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (v : Int) (far : Int) (e : Int) (q : Int) ,
forall (PreH1 : ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : ((0 : Int) < l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Int) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : ((0 : Int) <= v)) (PreH12 : (v < nv)) (PreH13 : ((0 : Int) <= far)) (PreH14 : (far < nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e < ((2 * nv) - 2))) (PreH17 : ((e ≠ (-1)) -> (((((0 : Int) <= (Znth e to_data (0 : Int))) ∧ ((Znth e to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth e next_data (0 : Int)))) ∧ ((Znth e next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH18 : (((e ≠ (-1)) ∧ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) -> (r < nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e)) ,
  (intArray.full dist nv dist_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** ((( &( "parent" ) )) # Ptr |-> (parent))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "src" ) )) # Int |-> (src))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "far" ) )) # Int |-> (far))
  ** ((( &( "e" ) )) # Int |-> (e))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** (intArray.seg q (0 : Int) r queue_data)
  ** (intArray.undef_seg q r nv)
  ** (intArray.full parent nv parent_data)
|--
  “ ((INT_MIN) <= ((Znth v dist_data (0 : Int)) + 1)) ”

noncomputable def bfs_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (v : Int) (far : Int) (e : Int) (q : Int) ,
forall (PreH1 : ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : ((0 : Int) < l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Int) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : ((0 : Int) <= v)) (PreH12 : (v < nv)) (PreH13 : ((0 : Int) <= far)) (PreH14 : (far < nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e < ((2 * nv) - 2))) (PreH17 : ((e ≠ (-1)) -> (((((0 : Int) <= (Znth e to_data (0 : Int))) ∧ ((Znth e to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth e next_data (0 : Int)))) ∧ ((Znth e next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH18 : (((e ≠ (-1)) ∧ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) -> (r < nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e)) ,
  (intArray.full dist nv dist_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** ((( &( "parent" ) )) # Ptr |-> (parent))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "src" ) )) # Int |-> (src))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "far" ) )) # Int |-> (far))
  ** ((( &( "e" ) )) # Int |-> (e))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** (intArray.seg q (0 : Int) r queue_data)
  ** (intArray.undef_seg q r nv)
  ** (intArray.full parent nv parent_data)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def bfs_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (v : Int) (far : Int) (e : Int) (q : Int) ,
forall (PreH1 : ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : ((0 : Int) < l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Int) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : ((0 : Int) <= v)) (PreH12 : (v < nv)) (PreH13 : ((0 : Int) <= far)) (PreH14 : (far < nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e < ((2 * nv) - 2))) (PreH17 : ((e ≠ (-1)) -> (((((0 : Int) <= (Znth e to_data (0 : Int))) ∧ ((Znth e to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth e next_data (0 : Int)))) ∧ ((Znth e next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH18 : (((e ≠ (-1)) ∧ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) -> (r < nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e)) ,
  (intArray.seg q (0 : Int) (r + 1) (queue_data ++ ((Znth e to_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg q (r + 1) nv)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full parent nv ((@replace_Znth Int) ((Znth e to_data (0 : Int))) (v) (parent_data)))
  ** (intArray.full dist nv ((@replace_Znth Int) ((Znth e to_data (0 : Int))) (((Znth v dist_data (0 : Int)) + 1)) (dist_data)))
  ** ((( &( "parent" ) )) # Ptr |-> (parent))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "src" ) )) # Int |-> (src))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "far" ) )) # Int |-> (far))
  ** ((( &( "e" ) )) # Int |-> (e))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** ((( &( "q" ) )) # Ptr |-> (q))
|--
  “ ((r + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (r + 1)) ”

noncomputable def bfs_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (v : Int) (far : Int) (e : Int) (q : Int) ,
forall (PreH1 : ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : ((0 : Int) < l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Int) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : ((0 : Int) <= v)) (PreH12 : (v < nv)) (PreH13 : ((0 : Int) <= far)) (PreH14 : (far < nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e < ((2 * nv) - 2))) (PreH17 : ((e ≠ (-1)) -> (((((0 : Int) <= (Znth e to_data (0 : Int))) ∧ ((Znth e to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth e next_data (0 : Int)))) ∧ ((Znth e next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH18 : (((e ≠ (-1)) ∧ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) -> (r < nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e)) ,
  (intArray.seg q (0 : Int) (r + 1) (queue_data ++ ((Znth e to_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg q (r + 1) nv)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full parent nv ((@replace_Znth Int) ((Znth e to_data (0 : Int))) (v) (parent_data)))
  ** (intArray.full dist nv ((@replace_Znth Int) ((Znth e to_data (0 : Int))) (((Znth v dist_data (0 : Int)) + 1)) (dist_data)))
  ** ((( &( "parent" ) )) # Ptr |-> (parent))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "src" ) )) # Int |-> (src))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "far" ) )) # Int |-> (far))
  ** ((( &( "e" ) )) # Int |-> (e))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** ((( &( "q" ) )) # Ptr |-> (q))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def bfs_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : ((0 : Int) <= src)) (PreH5 : (src < nv)) (PreH6 : (GraphPre nv edges)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  (((retval + ((0 : Int) * sizeof(INT)))) # Int |-> (src))
  ** (intArray.undef_seg retval 1 nv)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full_shape parent nv)
  ** (intArray.full_shape dist nv)
|--
  EX parent_data : (List Int), EX dist_data : (List Int),
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ ((0 : Int) <= src) ” &&
  “ (src < nv) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (((0 : Int) + 1) = 1) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= nv) ” &&
  “ (((@Zlength Int) (parent_data)) = nv) ” &&
  “ (((@Zlength Int) (dist_data)) = nv) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (0 : Int))) -> ((Znth j parent_data (0 : Int)) = (-1))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (0 : Int))) -> ((Znth j dist_data (0 : Int)) = (-1))) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.seg retval (0 : Int) 1 (src :: (@List.nil Int)))
  ** (intArray.undef_seg retval 1 nv)
  ** (intArray.full parent nv parent_data)
  ** (intArray.full dist nv dist_data)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (retval : Int) ,
forall (PreH1 : (src <= INT_MAX)) (PreH2 : (src >= INT_MIN)) (PreH3 : (retval ≠ (0 : Int))) (PreH4 : (1 <= nv)) (PreH5 : (nv <= 100000)) (PreH6 : ((0 : Int) <= src)) (PreH7 : (src < nv)) (PreH8 : (GraphPre nv edges)) (PreH9 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  (((retval + ((0 : Int) * sizeof(INT)))) # Int |-> (src))
  ** (intArray.full_shape parent nv)
  ** (intArray.full_shape dist nv)
|--
  EX parent_data : (List Int), EX dist_data : (List Int),
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ ((0 : Int) <= src) ” &&
  “ (src < nv) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (((0 : Int) + 1) = 1) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= nv) ” &&
  “ (((@Zlength Int) (parent_data)) = nv) ” &&
  “ (((@Zlength Int) (dist_data)) = nv) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (0 : Int))) -> ((Znth j parent_data (0 : Int)) = (-1))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (0 : Int))) -> ((Znth j dist_data (0 : Int)) = (-1))) ”
  &&  (intArray.seg retval (0 : Int) 1 (src :: (@List.nil Int)))
  ** (intArray.full parent nv parent_data)
  ** (intArray.full dist nv dist_data)
)

noncomputable def bfs_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (i : Int) (q : Int) ,
forall (PreH1 : (i < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : ((0 : Int) <= src)) (PreH5 : (src < nv)) (PreH6 : (GraphPre nv edges)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH8 : (l = (0 : Int))) (PreH9 : (r = 1)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= nv)) (PreH12 : (((@Zlength Int) (parent_data)) = nv)) (PreH13 : (((@Zlength Int) (dist_data)) = nv)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j parent_data (0 : Int)) = (-1)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j dist_data (0 : Int)) = (-1)))) ,
  (intArray.full parent nv ((@replace_Znth Int) (i) ((-1)) (parent_data)))
  ** (intArray.full dist nv ((@replace_Znth Int) (i) ((-1)) (dist_data)))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.seg q (0 : Int) 1 (src :: (@List.nil Int)))
  ** (intArray.undef_seg q 1 nv)
|--
  EX parent_data_2 : (List Int), EX dist_data_2 : (List Int),
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ ((0 : Int) <= src) ” &&
  “ (src < nv) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (l = (0 : Int)) ” &&
  “ (r = 1) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= nv) ” &&
  “ (((@Zlength Int) (parent_data_2)) = nv) ” &&
  “ (((@Zlength Int) (dist_data_2)) = nv) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (i + 1))) -> ((Znth j parent_data_2 (0 : Int)) = (-1))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (i + 1))) -> ((Znth j dist_data_2 (0 : Int)) = (-1))) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.seg q (0 : Int) 1 (src :: (@List.nil Int)))
  ** (intArray.undef_seg q 1 nv)
  ** (intArray.full parent nv parent_data_2)
  ** (intArray.full dist nv dist_data_2)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (i : Int) ,
forall (PreH1 : (i < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : ((0 : Int) <= src)) (PreH5 : (src < nv)) (PreH6 : (GraphPre nv edges)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH8 : (l = (0 : Int))) (PreH9 : (r = 1)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= nv)) (PreH12 : (((@Zlength Int) (parent_data)) = nv)) (PreH13 : (((@Zlength Int) (dist_data)) = nv)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j parent_data (0 : Int)) = (-1)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j dist_data (0 : Int)) = (-1)))) ,
  TT && emp 
|--
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (i + 1))) -> ((Znth j ((@replace_Znth Int) (i) ((-1)) (dist_data)) (0 : Int)) = (-1))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (i + 1))) -> ((Znth j ((@replace_Znth Int) (i) ((-1)) (parent_data)) (0 : Int)) = (-1))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (i) ((-1)) (dist_data)))) = nv) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (i) ((-1)) (parent_data)))) = nv) ”
  &&  emp
)

noncomputable def bfs_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (i : Int) ,
forall (PreH1 : (i < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : ((0 : Int) <= src)) (PreH5 : (src < nv)) (PreH6 : (GraphPre nv edges)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH8 : (l = (0 : Int))) (PreH9 : (r = 1)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= nv)) (PreH12 : (((@Zlength Int) (parent_data)) = nv)) (PreH13 : (((@Zlength Int) (dist_data)) = nv)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j parent_data (0 : Int)) = (-1)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j dist_data (0 : Int)) = (-1)))) ,
  forall (j : Int), ((((0 : Int) <= j) ∧ (j < (i + 1))) -> ((Znth j ((@replace_Znth Int) (i) ((-1)) (dist_data)) (0 : Int)) = (-1)))

noncomputable def bfs_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (i : Int) ,
forall (PreH1 : (i < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : ((0 : Int) <= src)) (PreH5 : (src < nv)) (PreH6 : (GraphPre nv edges)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH8 : (l = (0 : Int))) (PreH9 : (r = 1)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= nv)) (PreH12 : (((@Zlength Int) (parent_data)) = nv)) (PreH13 : (((@Zlength Int) (dist_data)) = nv)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j parent_data (0 : Int)) = (-1)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j dist_data (0 : Int)) = (-1)))) ,
  forall (j : Int), ((((0 : Int) <= j) ∧ (j < (i + 1))) -> ((Znth j ((@replace_Znth Int) (i) ((-1)) (parent_data)) (0 : Int)) = (-1)))

noncomputable def bfs_entail_wit_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (i : Int) ,
forall (PreH1 : (i < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : ((0 : Int) <= src)) (PreH5 : (src < nv)) (PreH6 : (GraphPre nv edges)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH8 : (l = (0 : Int))) (PreH9 : (r = 1)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= nv)) (PreH12 : (((@Zlength Int) (parent_data)) = nv)) (PreH13 : (((@Zlength Int) (dist_data)) = nv)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j parent_data (0 : Int)) = (-1)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j dist_data (0 : Int)) = (-1)))) ,
  (((@Zlength Int) (((@replace_Znth Int) (i) ((-1)) (dist_data)))) = nv)

noncomputable def bfs_entail_wit_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (i : Int) ,
forall (PreH1 : (i < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : ((0 : Int) <= src)) (PreH5 : (src < nv)) (PreH6 : (GraphPre nv edges)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH8 : (l = (0 : Int))) (PreH9 : (r = 1)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= nv)) (PreH12 : (((@Zlength Int) (parent_data)) = nv)) (PreH13 : (((@Zlength Int) (dist_data)) = nv)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j parent_data (0 : Int)) = (-1)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j dist_data (0 : Int)) = (-1)))) ,
  (((@Zlength Int) (((@replace_Znth Int) (i) ((-1)) (parent_data)))) = nv)

noncomputable def bfs_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (i : Int) (q : Int) ,
forall (PreH1 : (i >= nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : ((0 : Int) <= src)) (PreH5 : (src < nv)) (PreH6 : (GraphPre nv edges)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH8 : (l = (0 : Int))) (PreH9 : (r = 1)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= nv)) (PreH12 : (((@Zlength Int) (parent_data)) = nv)) (PreH13 : (((@Zlength Int) (dist_data)) = nv)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j parent_data (0 : Int)) = (-1)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j dist_data (0 : Int)) = (-1)))) ,
  (intArray.full dist nv ((@replace_Znth Int) (src) ((0 : Int)) (dist_data)))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.seg q (0 : Int) 1 (src :: (@List.nil Int)))
  ** (intArray.undef_seg q 1 nv)
  ** (intArray.full parent nv parent_data)
|--
  EX queue_data : (List Int), EX parent_data_2 : (List Int), EX dist_data_2 : (List Int),
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l <= r) ” &&
  “ (r = ((@Zlength Int) (queue_data))) ” &&
  “ (r <= nv) ” &&
  “ ((0 : Int) <= src) ” &&
  “ (src < nv) ” &&
  “ forall (qindex : Int), ((((0 : Int) <= qindex) ∧ (qindex < r)) -> (((0 : Int) <= (Znth qindex queue_data (0 : Int))) ∧ ((Znth qindex queue_data (0 : Int)) < nv))) ” &&
  “ (BFSQueueState nv edges src l src queue_data parent_data_2 dist_data_2) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.seg q (0 : Int) r queue_data)
  ** (intArray.undef_seg q r nv)
  ** (intArray.full parent nv parent_data_2)
  ** (intArray.full dist nv dist_data_2)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (i : Int) ,
forall (PreH1 : (i >= nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : ((0 : Int) <= src)) (PreH5 : (src < nv)) (PreH6 : (GraphPre nv edges)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH8 : (l = (0 : Int))) (PreH9 : (r = 1)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= nv)) (PreH12 : (((@Zlength Int) (parent_data)) = nv)) (PreH13 : (((@Zlength Int) (dist_data)) = nv)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j parent_data (0 : Int)) = (-1)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j dist_data (0 : Int)) = (-1)))) ,
  TT && emp 
|--
  “ (BFSQueueState nv edges src (0 : Int) src (src :: (@List.nil Int)) parent_data ((@replace_Znth Int) (src) ((0 : Int)) (dist_data))) ” &&
  “ forall (qindex : Int), ((((0 : Int) <= qindex) ∧ (qindex < 1)) -> (((0 : Int) <= (Znth qindex (src :: (@List.nil Int)) (0 : Int))) ∧ ((Znth qindex (src :: (@List.nil Int)) (0 : Int)) < ((@Zlength Int) (parent_data))))) ” &&
  “ (1 = ((@Zlength Int) ((src :: (@List.nil Int))))) ”
  &&  emp
)

noncomputable def bfs_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (i : Int) ,
forall (PreH1 : (i >= nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : ((0 : Int) <= src)) (PreH5 : (src < nv)) (PreH6 : (GraphPre nv edges)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH8 : (l = (0 : Int))) (PreH9 : (r = 1)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= nv)) (PreH12 : (((@Zlength Int) (parent_data)) = nv)) (PreH13 : (((@Zlength Int) (dist_data)) = nv)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j parent_data (0 : Int)) = (-1)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j dist_data (0 : Int)) = (-1)))) ,
  (BFSQueueState nv edges src (0 : Int) src (src :: (@List.nil Int)) parent_data ((@replace_Znth Int) (src) ((0 : Int)) (dist_data)))

noncomputable def bfs_entail_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (i : Int) ,
forall (PreH1 : (i >= nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : ((0 : Int) <= src)) (PreH5 : (src < nv)) (PreH6 : (GraphPre nv edges)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH8 : (l = (0 : Int))) (PreH9 : (r = 1)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= nv)) (PreH12 : (((@Zlength Int) (parent_data)) = nv)) (PreH13 : (((@Zlength Int) (dist_data)) = nv)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j parent_data (0 : Int)) = (-1)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j dist_data (0 : Int)) = (-1)))) ,
  forall (qindex : Int), ((((0 : Int) <= qindex) ∧ (qindex < 1)) -> (((0 : Int) <= (Znth qindex (src :: (@List.nil Int)) (0 : Int))) ∧ ((Znth qindex (src :: (@List.nil Int)) (0 : Int)) < ((@Zlength Int) (parent_data)))))

noncomputable def bfs_entail_wit_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (i : Int) ,
forall (PreH1 : (i >= nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : ((0 : Int) <= src)) (PreH5 : (src < nv)) (PreH6 : (GraphPre nv edges)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH8 : (l = (0 : Int))) (PreH9 : (r = 1)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= nv)) (PreH12 : (((@Zlength Int) (parent_data)) = nv)) (PreH13 : (((@Zlength Int) (dist_data)) = nv)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j parent_data (0 : Int)) = (-1)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j dist_data (0 : Int)) = (-1)))) ,
  (1 = ((@Zlength Int) ((src :: (@List.nil Int)))))

noncomputable def bfs_entail_wit_4_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (far : Int) (q : Int) ,
forall (PreH1 : ((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) dist_data (0 : Int)) > (Znth far dist_data (0 : Int)))) (PreH2 : (l < r)) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : ((0 : Int) <= l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Int) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : ((0 : Int) <= far)) (PreH12 : (far < nv)) (PreH13 : forall (qindex : Int), ((((0 : Int) <= qindex) ∧ (qindex < r)) -> (((0 : Int) <= (Znth qindex queue_data (0 : Int))) ∧ ((Znth qindex queue_data (0 : Int)) < nv)))) (PreH14 : (BFSQueueState nv edges src l far queue_data parent_data dist_data)) ,
  (intArray.full head_p nv head_data)
  ** (intArray.full dist nv dist_data)
  ** (intArray.seg q (0 : Int) r queue_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.undef_seg q r nv)
  ** (intArray.full parent nv parent_data)
|--
  EX queue_data_2 : (List Int), EX parent_data_2 : (List Int), EX dist_data_2 : (List Int),
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ ((0 : Int) < (l + 1)) ” &&
  “ ((l + 1) <= r) ” &&
  “ (r = ((@Zlength Int) (queue_data_2))) ” &&
  “ (r <= nv) ” &&
  “ ((0 : Int) <= (Znth (l - (0 : Int)) queue_data (0 : Int))) ” &&
  “ ((Znth (l - (0 : Int)) queue_data (0 : Int)) < nv) ” &&
  “ ((0 : Int) <= (Znth (l - (0 : Int)) queue_data (0 : Int))) ” &&
  “ ((Znth (l - (0 : Int)) queue_data (0 : Int)) < nv) ” &&
  “ ((-1) <= (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int))) ” &&
  “ ((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) < ((2 * nv) - 2)) ” &&
  “ (((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) ≠ (-1)) -> (((((0 : Int) <= (Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) to_data (0 : Int))) ∧ ((Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) next_data (0 : Int)))) ∧ ((Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) next_data (0 : Int)) < ((2 * nv) - 2)))) ” &&
  “ ((((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) ≠ (-1)) ∧ ((Znth (Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) to_data (0 : Int)) dist_data_2 (0 : Int)) < (0 : Int))) -> (r < nv)) ” &&
  “ (BFSAdjState nv edges src (l + 1) (Znth (l - (0 : Int)) queue_data (0 : Int)) queue_data_2 parent_data_2 dist_data_2 head_data to_data next_data (Znth (l - (0 : Int)) queue_data (0 : Int)) (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int))) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.seg q (0 : Int) r queue_data_2)
  ** (intArray.undef_seg q r nv)
  ** (intArray.full parent nv parent_data_2)
  ** (intArray.full dist nv dist_data_2)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (far : Int) ,
forall (PreH1 : ((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) dist_data (0 : Int)) > (Znth far dist_data (0 : Int)))) (PreH2 : (l < r)) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : ((0 : Int) <= l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Int) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : ((0 : Int) <= far)) (PreH12 : (far < nv)) (PreH13 : forall (qindex : Int), ((((0 : Int) <= qindex) ∧ (qindex < r)) -> (((0 : Int) <= (Znth qindex queue_data (0 : Int))) ∧ ((Znth qindex queue_data (0 : Int)) < nv)))) (PreH14 : (BFSQueueState nv edges src l far queue_data parent_data dist_data)) ,
  TT && emp 
|--
  “ (BFSAdjState nv edges src (l + 1) (Znth (l - (0 : Int)) queue_data (0 : Int)) queue_data parent_data dist_data head_data to_data next_data (Znth (l - (0 : Int)) queue_data (0 : Int)) (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int))) ” &&
  “ ((((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) ≠ (-1)) ∧ ((Znth (Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) -> (r < nv)) ” &&
  “ (((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) ≠ (-1)) -> (((((0 : Int) <= (Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) to_data (0 : Int))) ∧ ((Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) next_data (0 : Int)))) ∧ ((Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) next_data (0 : Int)) < ((2 * nv) - 2)))) ” &&
  “ ((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) < ((2 * nv) - 2)) ” &&
  “ ((-1) <= (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int))) ”
  &&  emp
)

noncomputable def bfs_entail_wit_4_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (far : Int) ,
forall (PreH1 : ((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) dist_data (0 : Int)) > (Znth far dist_data (0 : Int)))) (PreH2 : (l < r)) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : ((0 : Int) <= l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Int) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : ((0 : Int) <= far)) (PreH12 : (far < nv)) (PreH13 : forall (qindex : Int), ((((0 : Int) <= qindex) ∧ (qindex < r)) -> (((0 : Int) <= (Znth qindex queue_data (0 : Int))) ∧ ((Znth qindex queue_data (0 : Int)) < nv)))) (PreH14 : (BFSQueueState nv edges src l far queue_data parent_data dist_data)) ,
  (BFSAdjState nv edges src (l + 1) (Znth (l - (0 : Int)) queue_data (0 : Int)) queue_data parent_data dist_data head_data to_data next_data (Znth (l - (0 : Int)) queue_data (0 : Int)) (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)))

noncomputable def bfs_entail_wit_4_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (far : Int) ,
forall (PreH1 : ((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) dist_data (0 : Int)) > (Znth far dist_data (0 : Int)))) (PreH2 : (l < r)) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : ((0 : Int) <= l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Int) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : ((0 : Int) <= far)) (PreH12 : (far < nv)) (PreH13 : forall (qindex : Int), ((((0 : Int) <= qindex) ∧ (qindex < r)) -> (((0 : Int) <= (Znth qindex queue_data (0 : Int))) ∧ ((Znth qindex queue_data (0 : Int)) < nv)))) (PreH14 : (BFSQueueState nv edges src l far queue_data parent_data dist_data)) ,
  ((((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) ≠ (-1)) ∧ ((Znth (Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) -> (r < nv))

noncomputable def bfs_entail_wit_4_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (far : Int) ,
forall (PreH1 : ((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) dist_data (0 : Int)) > (Znth far dist_data (0 : Int)))) (PreH2 : (l < r)) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : ((0 : Int) <= l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Int) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : ((0 : Int) <= far)) (PreH12 : (far < nv)) (PreH13 : forall (qindex : Int), ((((0 : Int) <= qindex) ∧ (qindex < r)) -> (((0 : Int) <= (Znth qindex queue_data (0 : Int))) ∧ ((Znth qindex queue_data (0 : Int)) < nv)))) (PreH14 : (BFSQueueState nv edges src l far queue_data parent_data dist_data)) ,
  (((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) ≠ (-1)) -> (((((0 : Int) <= (Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) to_data (0 : Int))) ∧ ((Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) next_data (0 : Int)))) ∧ ((Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) next_data (0 : Int)) < ((2 * nv) - 2))))

noncomputable def bfs_entail_wit_4_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (far : Int) ,
forall (PreH1 : ((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) dist_data (0 : Int)) > (Znth far dist_data (0 : Int)))) (PreH2 : (l < r)) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : ((0 : Int) <= l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Int) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : ((0 : Int) <= far)) (PreH12 : (far < nv)) (PreH13 : forall (qindex : Int), ((((0 : Int) <= qindex) ∧ (qindex < r)) -> (((0 : Int) <= (Znth qindex queue_data (0 : Int))) ∧ ((Znth qindex queue_data (0 : Int)) < nv)))) (PreH14 : (BFSQueueState nv edges src l far queue_data parent_data dist_data)) ,
  ((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) < ((2 * nv) - 2))

noncomputable def bfs_entail_wit_4_1_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (far : Int) ,
forall (PreH1 : ((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) dist_data (0 : Int)) > (Znth far dist_data (0 : Int)))) (PreH2 : (l < r)) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : ((0 : Int) <= l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Int) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : ((0 : Int) <= far)) (PreH12 : (far < nv)) (PreH13 : forall (qindex : Int), ((((0 : Int) <= qindex) ∧ (qindex < r)) -> (((0 : Int) <= (Znth qindex queue_data (0 : Int))) ∧ ((Znth qindex queue_data (0 : Int)) < nv)))) (PreH14 : (BFSQueueState nv edges src l far queue_data parent_data dist_data)) ,
  ((-1) <= (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)))

noncomputable def bfs_entail_wit_4_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (far : Int) (q : Int) ,
forall (PreH1 : ((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) dist_data (0 : Int)) <= (Znth far dist_data (0 : Int)))) (PreH2 : (l < r)) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : ((0 : Int) <= l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Int) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : ((0 : Int) <= far)) (PreH12 : (far < nv)) (PreH13 : forall (qindex : Int), ((((0 : Int) <= qindex) ∧ (qindex < r)) -> (((0 : Int) <= (Znth qindex queue_data (0 : Int))) ∧ ((Znth qindex queue_data (0 : Int)) < nv)))) (PreH14 : (BFSQueueState nv edges src l far queue_data parent_data dist_data)) ,
  (intArray.full head_p nv head_data)
  ** (intArray.full dist nv dist_data)
  ** (intArray.seg q (0 : Int) r queue_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.undef_seg q r nv)
  ** (intArray.full parent nv parent_data)
|--
  EX queue_data_2 : (List Int), EX parent_data_2 : (List Int), EX dist_data_2 : (List Int),
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ ((0 : Int) < (l + 1)) ” &&
  “ ((l + 1) <= r) ” &&
  “ (r = ((@Zlength Int) (queue_data_2))) ” &&
  “ (r <= nv) ” &&
  “ ((0 : Int) <= (Znth (l - (0 : Int)) queue_data (0 : Int))) ” &&
  “ ((Znth (l - (0 : Int)) queue_data (0 : Int)) < nv) ” &&
  “ ((0 : Int) <= far) ” &&
  “ (far < nv) ” &&
  “ ((-1) <= (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int))) ” &&
  “ ((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) < ((2 * nv) - 2)) ” &&
  “ (((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) ≠ (-1)) -> (((((0 : Int) <= (Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) to_data (0 : Int))) ∧ ((Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) next_data (0 : Int)))) ∧ ((Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) next_data (0 : Int)) < ((2 * nv) - 2)))) ” &&
  “ ((((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) ≠ (-1)) ∧ ((Znth (Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) to_data (0 : Int)) dist_data_2 (0 : Int)) < (0 : Int))) -> (r < nv)) ” &&
  “ (BFSAdjState nv edges src (l + 1) far queue_data_2 parent_data_2 dist_data_2 head_data to_data next_data (Znth (l - (0 : Int)) queue_data (0 : Int)) (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int))) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.seg q (0 : Int) r queue_data_2)
  ** (intArray.undef_seg q r nv)
  ** (intArray.full parent nv parent_data_2)
  ** (intArray.full dist nv dist_data_2)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (far : Int) ,
forall (PreH1 : ((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) dist_data (0 : Int)) <= (Znth far dist_data (0 : Int)))) (PreH2 : (l < r)) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : ((0 : Int) <= l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Int) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : ((0 : Int) <= far)) (PreH12 : (far < nv)) (PreH13 : forall (qindex : Int), ((((0 : Int) <= qindex) ∧ (qindex < r)) -> (((0 : Int) <= (Znth qindex queue_data (0 : Int))) ∧ ((Znth qindex queue_data (0 : Int)) < nv)))) (PreH14 : (BFSQueueState nv edges src l far queue_data parent_data dist_data)) ,
  TT && emp 
|--
  “ (BFSAdjState nv edges src (l + 1) far queue_data parent_data dist_data head_data to_data next_data (Znth (l - (0 : Int)) queue_data (0 : Int)) (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int))) ” &&
  “ ((((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) ≠ (-1)) ∧ ((Znth (Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) -> (r < nv)) ” &&
  “ (((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) ≠ (-1)) -> (((((0 : Int) <= (Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) to_data (0 : Int))) ∧ ((Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) next_data (0 : Int)))) ∧ ((Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) next_data (0 : Int)) < ((2 * nv) - 2)))) ” &&
  “ ((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) < ((2 * nv) - 2)) ” &&
  “ ((-1) <= (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int))) ”
  &&  emp
)

noncomputable def bfs_entail_wit_4_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (far : Int) ,
forall (PreH1 : ((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) dist_data (0 : Int)) <= (Znth far dist_data (0 : Int)))) (PreH2 : (l < r)) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : ((0 : Int) <= l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Int) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : ((0 : Int) <= far)) (PreH12 : (far < nv)) (PreH13 : forall (qindex : Int), ((((0 : Int) <= qindex) ∧ (qindex < r)) -> (((0 : Int) <= (Znth qindex queue_data (0 : Int))) ∧ ((Znth qindex queue_data (0 : Int)) < nv)))) (PreH14 : (BFSQueueState nv edges src l far queue_data parent_data dist_data)) ,
  (BFSAdjState nv edges src (l + 1) far queue_data parent_data dist_data head_data to_data next_data (Znth (l - (0 : Int)) queue_data (0 : Int)) (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)))

noncomputable def bfs_entail_wit_4_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (far : Int) ,
forall (PreH1 : ((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) dist_data (0 : Int)) <= (Znth far dist_data (0 : Int)))) (PreH2 : (l < r)) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : ((0 : Int) <= l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Int) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : ((0 : Int) <= far)) (PreH12 : (far < nv)) (PreH13 : forall (qindex : Int), ((((0 : Int) <= qindex) ∧ (qindex < r)) -> (((0 : Int) <= (Znth qindex queue_data (0 : Int))) ∧ ((Znth qindex queue_data (0 : Int)) < nv)))) (PreH14 : (BFSQueueState nv edges src l far queue_data parent_data dist_data)) ,
  ((((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) ≠ (-1)) ∧ ((Znth (Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) -> (r < nv))

noncomputable def bfs_entail_wit_4_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (far : Int) ,
forall (PreH1 : ((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) dist_data (0 : Int)) <= (Znth far dist_data (0 : Int)))) (PreH2 : (l < r)) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : ((0 : Int) <= l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Int) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : ((0 : Int) <= far)) (PreH12 : (far < nv)) (PreH13 : forall (qindex : Int), ((((0 : Int) <= qindex) ∧ (qindex < r)) -> (((0 : Int) <= (Znth qindex queue_data (0 : Int))) ∧ ((Znth qindex queue_data (0 : Int)) < nv)))) (PreH14 : (BFSQueueState nv edges src l far queue_data parent_data dist_data)) ,
  (((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) ≠ (-1)) -> (((((0 : Int) <= (Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) to_data (0 : Int))) ∧ ((Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) next_data (0 : Int)))) ∧ ((Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) next_data (0 : Int)) < ((2 * nv) - 2))))

noncomputable def bfs_entail_wit_4_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (far : Int) ,
forall (PreH1 : ((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) dist_data (0 : Int)) <= (Znth far dist_data (0 : Int)))) (PreH2 : (l < r)) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : ((0 : Int) <= l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Int) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : ((0 : Int) <= far)) (PreH12 : (far < nv)) (PreH13 : forall (qindex : Int), ((((0 : Int) <= qindex) ∧ (qindex < r)) -> (((0 : Int) <= (Znth qindex queue_data (0 : Int))) ∧ ((Znth qindex queue_data (0 : Int)) < nv)))) (PreH14 : (BFSQueueState nv edges src l far queue_data parent_data dist_data)) ,
  ((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) < ((2 * nv) - 2))

noncomputable def bfs_entail_wit_4_2_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (far : Int) ,
forall (PreH1 : ((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) dist_data (0 : Int)) <= (Znth far dist_data (0 : Int)))) (PreH2 : (l < r)) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : ((0 : Int) <= l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Int) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : ((0 : Int) <= far)) (PreH12 : (far < nv)) (PreH13 : forall (qindex : Int), ((((0 : Int) <= qindex) ∧ (qindex < r)) -> (((0 : Int) <= (Znth qindex queue_data (0 : Int))) ∧ ((Znth qindex queue_data (0 : Int)) < nv)))) (PreH14 : (BFSQueueState nv edges src l far queue_data parent_data dist_data)) ,
  ((-1) <= (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)))

noncomputable def bfs_entail_wit_5_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (v : Int) (far : Int) (e : Int) (q : Int) ,
forall (PreH1 : ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : ((0 : Int) < l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Int) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : ((0 : Int) <= v)) (PreH12 : (v < nv)) (PreH13 : ((0 : Int) <= far)) (PreH14 : (far < nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e < ((2 * nv) - 2))) (PreH17 : ((e ≠ (-1)) -> (((((0 : Int) <= (Znth e to_data (0 : Int))) ∧ ((Znth e to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth e next_data (0 : Int)))) ∧ ((Znth e next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH18 : (((e ≠ (-1)) ∧ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) -> (r < nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e)) ,
  (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.seg q (0 : Int) (r + 1) (queue_data ++ ((Znth e to_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg q (r + 1) nv)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full parent nv ((@replace_Znth Int) ((Znth e to_data (0 : Int))) (v) (parent_data)))
  ** (intArray.full dist nv ((@replace_Znth Int) ((Znth e to_data (0 : Int))) (((Znth v dist_data (0 : Int)) + 1)) (dist_data)))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
|--
  EX queue_data_2 : (List Int), EX parent_data_2 : (List Int), EX dist_data_2 : (List Int),
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ ((0 : Int) < l) ” &&
  “ (l <= (r + 1)) ” &&
  “ ((r + 1) = ((@Zlength Int) (queue_data_2))) ” &&
  “ ((r + 1) <= nv) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < nv) ” &&
  “ ((0 : Int) <= far) ” &&
  “ (far < nv) ” &&
  “ ((-1) <= (Znth e next_data (0 : Int))) ” &&
  “ ((Znth e next_data (0 : Int)) < ((2 * nv) - 2)) ” &&
  “ (((Znth e next_data (0 : Int)) ≠ (-1)) -> (((((0 : Int) <= (Znth (Znth e next_data (0 : Int)) to_data (0 : Int))) ∧ ((Znth (Znth e next_data (0 : Int)) to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth (Znth e next_data (0 : Int)) next_data (0 : Int)))) ∧ ((Znth (Znth e next_data (0 : Int)) next_data (0 : Int)) < ((2 * nv) - 2)))) ” &&
  “ ((((Znth e next_data (0 : Int)) ≠ (-1)) ∧ ((Znth (Znth (Znth e next_data (0 : Int)) to_data (0 : Int)) dist_data_2 (0 : Int)) < (0 : Int))) -> ((r + 1) < nv)) ” &&
  “ (BFSAdjState nv edges src l far queue_data_2 parent_data_2 dist_data_2 head_data to_data next_data v (Znth e next_data (0 : Int))) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.seg q (0 : Int) (r + 1) queue_data_2)
  ** (intArray.undef_seg q (r + 1) nv)
  ** (intArray.full parent nv parent_data_2)
  ** (intArray.full dist nv dist_data_2)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (v : Int) (far : Int) (e : Int) ,
forall (PreH1 : ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : ((0 : Int) < l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Int) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : ((0 : Int) <= v)) (PreH12 : (v < nv)) (PreH13 : ((0 : Int) <= far)) (PreH14 : (far < nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e < ((2 * nv) - 2))) (PreH17 : ((e ≠ (-1)) -> (((((0 : Int) <= (Znth e to_data (0 : Int))) ∧ ((Znth e to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth e next_data (0 : Int)))) ∧ ((Znth e next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH18 : (((e ≠ (-1)) ∧ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) -> (r < nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e)) ,
  TT && emp 
|--
  “ (BFSAdjState nv edges src l far (queue_data ++ ((Znth e to_data (0 : Int)) :: (@List.nil Int))) ((@replace_Znth Int) ((Znth e to_data (0 : Int))) (v) (parent_data)) ((@replace_Znth Int) ((Znth e to_data (0 : Int))) (((Znth v dist_data (0 : Int)) + 1)) (dist_data)) head_data to_data next_data v (Znth e next_data (0 : Int))) ” &&
  “ ((((Znth e next_data (0 : Int)) ≠ (-1)) ∧ ((Znth (Znth (Znth e next_data (0 : Int)) to_data (0 : Int)) ((@replace_Znth Int) ((Znth e to_data (0 : Int))) (((Znth v dist_data (0 : Int)) + 1)) (dist_data)) (0 : Int)) < (0 : Int))) -> ((r + 1) < nv)) ” &&
  “ (((Znth e next_data (0 : Int)) ≠ (-1)) -> (((((0 : Int) <= (Znth (Znth e next_data (0 : Int)) to_data (0 : Int))) ∧ ((Znth (Znth e next_data (0 : Int)) to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth (Znth e next_data (0 : Int)) next_data (0 : Int)))) ∧ ((Znth (Znth e next_data (0 : Int)) next_data (0 : Int)) < ((2 * nv) - 2)))) ” &&
  “ ((r + 1) = ((@Zlength Int) ((queue_data ++ ((Znth e to_data (0 : Int)) :: (@List.nil Int)))))) ”
  &&  emp
)

noncomputable def bfs_entail_wit_5_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (v : Int) (far : Int) (e : Int) ,
forall (PreH1 : ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : ((0 : Int) < l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Int) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : ((0 : Int) <= v)) (PreH12 : (v < nv)) (PreH13 : ((0 : Int) <= far)) (PreH14 : (far < nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e < ((2 * nv) - 2))) (PreH17 : ((e ≠ (-1)) -> (((((0 : Int) <= (Znth e to_data (0 : Int))) ∧ ((Znth e to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth e next_data (0 : Int)))) ∧ ((Znth e next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH18 : (((e ≠ (-1)) ∧ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) -> (r < nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e)) ,
  (BFSAdjState nv edges src l far (queue_data ++ ((Znth e to_data (0 : Int)) :: (@List.nil Int))) ((@replace_Znth Int) ((Znth e to_data (0 : Int))) (v) (parent_data)) ((@replace_Znth Int) ((Znth e to_data (0 : Int))) (((Znth v dist_data (0 : Int)) + 1)) (dist_data)) head_data to_data next_data v (Znth e next_data (0 : Int)))

noncomputable def bfs_entail_wit_5_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (v : Int) (far : Int) (e : Int) ,
forall (PreH1 : ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : ((0 : Int) < l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Int) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : ((0 : Int) <= v)) (PreH12 : (v < nv)) (PreH13 : ((0 : Int) <= far)) (PreH14 : (far < nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e < ((2 * nv) - 2))) (PreH17 : ((e ≠ (-1)) -> (((((0 : Int) <= (Znth e to_data (0 : Int))) ∧ ((Znth e to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth e next_data (0 : Int)))) ∧ ((Znth e next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH18 : (((e ≠ (-1)) ∧ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) -> (r < nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e)) ,
  ((((Znth e next_data (0 : Int)) ≠ (-1)) ∧ ((Znth (Znth (Znth e next_data (0 : Int)) to_data (0 : Int)) ((@replace_Znth Int) ((Znth e to_data (0 : Int))) (((Znth v dist_data (0 : Int)) + 1)) (dist_data)) (0 : Int)) < (0 : Int))) -> ((r + 1) < nv))

noncomputable def bfs_entail_wit_5_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (v : Int) (far : Int) (e : Int) ,
forall (PreH1 : ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : ((0 : Int) < l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Int) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : ((0 : Int) <= v)) (PreH12 : (v < nv)) (PreH13 : ((0 : Int) <= far)) (PreH14 : (far < nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e < ((2 * nv) - 2))) (PreH17 : ((e ≠ (-1)) -> (((((0 : Int) <= (Znth e to_data (0 : Int))) ∧ ((Znth e to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth e next_data (0 : Int)))) ∧ ((Znth e next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH18 : (((e ≠ (-1)) ∧ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) -> (r < nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e)) ,
  (((Znth e next_data (0 : Int)) ≠ (-1)) -> (((((0 : Int) <= (Znth (Znth e next_data (0 : Int)) to_data (0 : Int))) ∧ ((Znth (Znth e next_data (0 : Int)) to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth (Znth e next_data (0 : Int)) next_data (0 : Int)))) ∧ ((Znth (Znth e next_data (0 : Int)) next_data (0 : Int)) < ((2 * nv) - 2))))

noncomputable def bfs_entail_wit_5_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (v : Int) (far : Int) (e : Int) ,
forall (PreH1 : ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : ((0 : Int) < l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Int) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : ((0 : Int) <= v)) (PreH12 : (v < nv)) (PreH13 : ((0 : Int) <= far)) (PreH14 : (far < nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e < ((2 * nv) - 2))) (PreH17 : ((e ≠ (-1)) -> (((((0 : Int) <= (Znth e to_data (0 : Int))) ∧ ((Znth e to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth e next_data (0 : Int)))) ∧ ((Znth e next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH18 : (((e ≠ (-1)) ∧ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) -> (r < nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e)) ,
  ((r + 1) = ((@Zlength Int) ((queue_data ++ ((Znth e to_data (0 : Int)) :: (@List.nil Int))))))

noncomputable def bfs_entail_wit_5_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (v : Int) (far : Int) (e : Int) (q : Int) ,
forall (PreH1 : ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) >= (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : ((0 : Int) < l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Int) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : ((0 : Int) <= v)) (PreH12 : (v < nv)) (PreH13 : ((0 : Int) <= far)) (PreH14 : (far < nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e < ((2 * nv) - 2))) (PreH17 : ((e ≠ (-1)) -> (((((0 : Int) <= (Znth e to_data (0 : Int))) ∧ ((Znth e to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth e next_data (0 : Int)))) ∧ ((Znth e next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH18 : (((e ≠ (-1)) ∧ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) -> (r < nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e)) ,
  (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full dist nv dist_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.seg q (0 : Int) r queue_data)
  ** (intArray.undef_seg q r nv)
  ** (intArray.full parent nv parent_data)
|--
  EX queue_data_2 : (List Int), EX parent_data_2 : (List Int), EX dist_data_2 : (List Int),
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ ((0 : Int) < l) ” &&
  “ (l <= r) ” &&
  “ (r = ((@Zlength Int) (queue_data_2))) ” &&
  “ (r <= nv) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < nv) ” &&
  “ ((0 : Int) <= far) ” &&
  “ (far < nv) ” &&
  “ ((-1) <= (Znth e next_data (0 : Int))) ” &&
  “ ((Znth e next_data (0 : Int)) < ((2 * nv) - 2)) ” &&
  “ (((Znth e next_data (0 : Int)) ≠ (-1)) -> (((((0 : Int) <= (Znth (Znth e next_data (0 : Int)) to_data (0 : Int))) ∧ ((Znth (Znth e next_data (0 : Int)) to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth (Znth e next_data (0 : Int)) next_data (0 : Int)))) ∧ ((Znth (Znth e next_data (0 : Int)) next_data (0 : Int)) < ((2 * nv) - 2)))) ” &&
  “ ((((Znth e next_data (0 : Int)) ≠ (-1)) ∧ ((Znth (Znth (Znth e next_data (0 : Int)) to_data (0 : Int)) dist_data_2 (0 : Int)) < (0 : Int))) -> (r < nv)) ” &&
  “ (BFSAdjState nv edges src l far queue_data_2 parent_data_2 dist_data_2 head_data to_data next_data v (Znth e next_data (0 : Int))) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.seg q (0 : Int) r queue_data_2)
  ** (intArray.undef_seg q r nv)
  ** (intArray.full parent nv parent_data_2)
  ** (intArray.full dist nv dist_data_2)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (v : Int) (far : Int) (e : Int) ,
forall (PreH1 : ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) >= (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : ((0 : Int) < l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Int) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : ((0 : Int) <= v)) (PreH12 : (v < nv)) (PreH13 : ((0 : Int) <= far)) (PreH14 : (far < nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e < ((2 * nv) - 2))) (PreH17 : ((e ≠ (-1)) -> (((((0 : Int) <= (Znth e to_data (0 : Int))) ∧ ((Znth e to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth e next_data (0 : Int)))) ∧ ((Znth e next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH18 : (((e ≠ (-1)) ∧ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) -> (r < nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e)) ,
  TT && emp 
|--
  “ (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v (Znth e next_data (0 : Int))) ” &&
  “ ((((Znth e next_data (0 : Int)) ≠ (-1)) ∧ ((Znth (Znth (Znth e next_data (0 : Int)) to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) -> (r < nv)) ” &&
  “ (((Znth e next_data (0 : Int)) ≠ (-1)) -> (((((0 : Int) <= (Znth (Znth e next_data (0 : Int)) to_data (0 : Int))) ∧ ((Znth (Znth e next_data (0 : Int)) to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth (Znth e next_data (0 : Int)) next_data (0 : Int)))) ∧ ((Znth (Znth e next_data (0 : Int)) next_data (0 : Int)) < ((2 * nv) - 2)))) ”
  &&  emp
)

noncomputable def bfs_entail_wit_5_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (v : Int) (far : Int) (e : Int) ,
forall (PreH1 : ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) >= (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : ((0 : Int) < l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Int) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : ((0 : Int) <= v)) (PreH12 : (v < nv)) (PreH13 : ((0 : Int) <= far)) (PreH14 : (far < nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e < ((2 * nv) - 2))) (PreH17 : ((e ≠ (-1)) -> (((((0 : Int) <= (Znth e to_data (0 : Int))) ∧ ((Znth e to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth e next_data (0 : Int)))) ∧ ((Znth e next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH18 : (((e ≠ (-1)) ∧ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) -> (r < nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e)) ,
  (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v (Znth e next_data (0 : Int)))

noncomputable def bfs_entail_wit_5_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (v : Int) (far : Int) (e : Int) ,
forall (PreH1 : ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) >= (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : ((0 : Int) < l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Int) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : ((0 : Int) <= v)) (PreH12 : (v < nv)) (PreH13 : ((0 : Int) <= far)) (PreH14 : (far < nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e < ((2 * nv) - 2))) (PreH17 : ((e ≠ (-1)) -> (((((0 : Int) <= (Znth e to_data (0 : Int))) ∧ ((Znth e to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth e next_data (0 : Int)))) ∧ ((Znth e next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH18 : (((e ≠ (-1)) ∧ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) -> (r < nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e)) ,
  ((((Znth e next_data (0 : Int)) ≠ (-1)) ∧ ((Znth (Znth (Znth e next_data (0 : Int)) to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) -> (r < nv))

noncomputable def bfs_entail_wit_5_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (v : Int) (far : Int) (e : Int) ,
forall (PreH1 : ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) >= (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : ((0 : Int) < l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Int) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : ((0 : Int) <= v)) (PreH12 : (v < nv)) (PreH13 : ((0 : Int) <= far)) (PreH14 : (far < nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e < ((2 * nv) - 2))) (PreH17 : ((e ≠ (-1)) -> (((((0 : Int) <= (Znth e to_data (0 : Int))) ∧ ((Znth e to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth e next_data (0 : Int)))) ∧ ((Znth e next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH18 : (((e ≠ (-1)) ∧ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) -> (r < nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e)) ,
  (((Znth e next_data (0 : Int)) ≠ (-1)) -> (((((0 : Int) <= (Znth (Znth e next_data (0 : Int)) to_data (0 : Int))) ∧ ((Znth (Znth e next_data (0 : Int)) to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth (Znth e next_data (0 : Int)) next_data (0 : Int)))) ∧ ((Znth (Znth e next_data (0 : Int)) next_data (0 : Int)) < ((2 * nv) - 2))))

noncomputable def bfs_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (v : Int) (far : Int) (e : Int) (q : Int) ,
forall (PreH1 : (e = (-1))) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (GraphPre nv edges)) (PreH5 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH6 : ((0 : Int) < l)) (PreH7 : (l <= r)) (PreH8 : (r = ((@Zlength Int) (queue_data)))) (PreH9 : (r <= nv)) (PreH10 : ((0 : Int) <= v)) (PreH11 : (v < nv)) (PreH12 : ((0 : Int) <= far)) (PreH13 : (far < nv)) (PreH14 : ((-1) <= e)) (PreH15 : (e < ((2 * nv) - 2))) (PreH16 : ((e ≠ (-1)) -> (((((0 : Int) <= (Znth e to_data (0 : Int))) ∧ ((Znth e to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth e next_data (0 : Int)))) ∧ ((Znth e next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH17 : (((e ≠ (-1)) ∧ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) -> (r < nv))) (PreH18 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e)) ,
  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.seg q (0 : Int) r queue_data)
  ** (intArray.undef_seg q r nv)
  ** (intArray.full parent nv parent_data)
  ** (intArray.full dist nv dist_data)
|--
  EX queue_data_2 : (List Int), EX parent_data_2 : (List Int), EX dist_data_2 : (List Int),
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l <= r) ” &&
  “ (r = ((@Zlength Int) (queue_data_2))) ” &&
  “ (r <= nv) ” &&
  “ ((0 : Int) <= far) ” &&
  “ (far < nv) ” &&
  “ forall (qindex : Int), ((((0 : Int) <= qindex) ∧ (qindex < r)) -> (((0 : Int) <= (Znth qindex queue_data_2 (0 : Int))) ∧ ((Znth qindex queue_data_2 (0 : Int)) < nv))) ” &&
  “ (BFSQueueState nv edges src l far queue_data_2 parent_data_2 dist_data_2) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.seg q (0 : Int) r queue_data_2)
  ** (intArray.undef_seg q r nv)
  ** (intArray.full parent nv parent_data_2)
  ** (intArray.full dist nv dist_data_2)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (v : Int) (far : Int) (e : Int) ,
forall (PreH1 : (e = (-1))) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (GraphPre nv edges)) (PreH5 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH6 : ((0 : Int) < l)) (PreH7 : (l <= r)) (PreH8 : (r = ((@Zlength Int) (queue_data)))) (PreH9 : (r <= nv)) (PreH10 : ((0 : Int) <= v)) (PreH11 : (v < nv)) (PreH12 : ((0 : Int) <= far)) (PreH13 : (far < nv)) (PreH14 : ((-1) <= e)) (PreH15 : (e < ((2 * nv) - 2))) (PreH16 : ((e ≠ (-1)) -> (((((0 : Int) <= (Znth e to_data (0 : Int))) ∧ ((Znth e to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth e next_data (0 : Int)))) ∧ ((Znth e next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH17 : (((e ≠ (-1)) ∧ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) -> (r < nv))) (PreH18 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e)) ,
  TT && emp 
|--
  “ (BFSQueueState nv edges src l far queue_data parent_data dist_data) ” &&
  “ forall (qindex : Int), ((((0 : Int) <= qindex) ∧ (qindex < r)) -> (((0 : Int) <= (Znth qindex queue_data (0 : Int))) ∧ ((Znth qindex queue_data (0 : Int)) < nv))) ”
  &&  emp
)

noncomputable def bfs_entail_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (v : Int) (far : Int) (e : Int) ,
forall (PreH1 : (e = (-1))) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (GraphPre nv edges)) (PreH5 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH6 : ((0 : Int) < l)) (PreH7 : (l <= r)) (PreH8 : (r = ((@Zlength Int) (queue_data)))) (PreH9 : (r <= nv)) (PreH10 : ((0 : Int) <= v)) (PreH11 : (v < nv)) (PreH12 : ((0 : Int) <= far)) (PreH13 : (far < nv)) (PreH14 : ((-1) <= e)) (PreH15 : (e < ((2 * nv) - 2))) (PreH16 : ((e ≠ (-1)) -> (((((0 : Int) <= (Znth e to_data (0 : Int))) ∧ ((Znth e to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth e next_data (0 : Int)))) ∧ ((Znth e next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH17 : (((e ≠ (-1)) ∧ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) -> (r < nv))) (PreH18 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e)) ,
  (BFSQueueState nv edges src l far queue_data parent_data dist_data)

noncomputable def bfs_entail_wit_6_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (v : Int) (far : Int) (e : Int) ,
forall (PreH1 : (e = (-1))) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (GraphPre nv edges)) (PreH5 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH6 : ((0 : Int) < l)) (PreH7 : (l <= r)) (PreH8 : (r = ((@Zlength Int) (queue_data)))) (PreH9 : (r <= nv)) (PreH10 : ((0 : Int) <= v)) (PreH11 : (v < nv)) (PreH12 : ((0 : Int) <= far)) (PreH13 : (far < nv)) (PreH14 : ((-1) <= e)) (PreH15 : (e < ((2 * nv) - 2))) (PreH16 : ((e ≠ (-1)) -> (((((0 : Int) <= (Znth e to_data (0 : Int))) ∧ ((Znth e to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth e next_data (0 : Int)))) ∧ ((Znth e next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH17 : (((e ≠ (-1)) ∧ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) -> (r < nv))) (PreH18 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e)) ,
  forall (qindex : Int), ((((0 : Int) <= qindex) ∧ (qindex < r)) -> (((0 : Int) <= (Znth qindex queue_data (0 : Int))) ∧ ((Znth qindex queue_data (0 : Int)) < nv)))

noncomputable def bfs_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (far : Int) (q : Int) ,
forall (PreH1 : (l >= r)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (GraphPre nv edges)) (PreH5 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH6 : ((0 : Int) <= l)) (PreH7 : (l <= r)) (PreH8 : (r = ((@Zlength Int) (queue_data)))) (PreH9 : (r <= nv)) (PreH10 : ((0 : Int) <= far)) (PreH11 : (far < nv)) (PreH12 : forall (qindex : Int), ((((0 : Int) <= qindex) ∧ (qindex < r)) -> (((0 : Int) <= (Znth qindex queue_data (0 : Int))) ∧ ((Znth qindex queue_data (0 : Int)) < nv)))) (PreH13 : (BFSQueueState nv edges src l far queue_data parent_data dist_data)) ,
  ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.seg q (0 : Int) r queue_data)
  ** (intArray.undef_seg q r nv)
  ** (intArray.full parent nv parent_data)
  ** (intArray.full dist nv dist_data)
|--
  EX queue_data_2 : (List Int), EX parent_data_2 : (List Int), EX dist_data_2 : (List Int),
  “ (1 <= nv) ” &&
  “ (((@Zlength Int) (queue_data_2)) = nv) ” &&
  “ (BFSResult nv edges src parent_data_2 dist_data_2 far) ”
  &&  ((( &( "l" ) )) # Int |-> (nv))
  ** ((( &( "r" ) )) # Int |-> (nv))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full q nv queue_data_2)
  ** (intArray.full parent nv parent_data_2)
  ** (intArray.full dist nv dist_data_2)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (far : Int) (q : Int) ,
forall (PreH1 : (l >= r)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (GraphPre nv edges)) (PreH5 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH6 : ((0 : Int) <= l)) (PreH7 : (l <= r)) (PreH8 : (r = ((@Zlength Int) (queue_data)))) (PreH9 : (r <= nv)) (PreH10 : ((0 : Int) <= far)) (PreH11 : (far < nv)) (PreH12 : forall (qindex : Int), ((((0 : Int) <= qindex) ∧ (qindex < r)) -> (((0 : Int) <= (Znth qindex queue_data (0 : Int))) ∧ ((Znth qindex queue_data (0 : Int)) < nv)))) (PreH13 : (BFSQueueState nv edges src l far queue_data parent_data dist_data)) ,
  (intArray.seg q (0 : Int) r queue_data)
  ** (intArray.undef_seg q r nv)
|--
  EX queue_data_2 : (List Int),
  “ (r = nv) ” &&
  “ (l = nv) ” &&
  “ (1 <= nv) ” &&
  “ (((@Zlength Int) (queue_data_2)) = nv) ” &&
  “ (BFSResult nv edges src parent_data dist_data far) ”
  &&  (intArray.full q nv queue_data_2)
)

noncomputable def bfs_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (far : Int) ,
forall (PreH1 : (1 <= nv)) (PreH2 : (((@Zlength Int) (queue_data)) = nv)) (PreH3 : (BFSResult nv edges src parent_data dist_data far)) ,
  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent nv parent_data)
  ** (intArray.full dist nv dist_data)
|--
  EX parent_data_2 : (List Int), EX dist_data_2 : (List Int),
  “ (BFSResult nv edges src parent_data_2 dist_data_2 far) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent nv parent_data_2)
  ** (intArray.full dist nv dist_data_2)

noncomputable def bfs_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) ,
forall (PreH1 : (1 <= nv)) (PreH2 : (nv <= 100000)) (PreH3 : ((0 : Int) <= src)) (PreH4 : (src < nv)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full_shape parent nv)
  ** (intArray.full_shape dist nv)
|--
  “ ((0 : Int) <= nv) ” &&
  “ ((nv * sizeof(INT)) = (nv * sizeof(INT))) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ ((0 : Int) <= src) ” &&
  “ (src < nv) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full_shape parent nv)
  ** (intArray.full_shape dist nv)

noncomputable def bfs_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : ((0 : Int) <= src)) (PreH5 : (src < nv)) (PreH6 : (GraphPre nv edges)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  (intArray.undef_full retval nv)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full_shape parent nv)
  ** (intArray.full_shape dist nv)
|--
  “ (retval ≠ (0 : Int)) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ ((0 : Int) <= src) ” &&
  “ (src < nv) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ”
  &&  (((retval + ((0 : Int) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg retval 1 nv)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full_shape parent nv)
  ** (intArray.full_shape dist nv)

noncomputable def bfs_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (i : Int) (q : Int) ,
forall (PreH1 : (i < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : ((0 : Int) <= src)) (PreH5 : (src < nv)) (PreH6 : (GraphPre nv edges)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH8 : (l = (0 : Int))) (PreH9 : (r = 1)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= nv)) (PreH12 : (((@Zlength Int) (parent_data)) = nv)) (PreH13 : (((@Zlength Int) (dist_data)) = nv)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j parent_data (0 : Int)) = (-1)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j dist_data (0 : Int)) = (-1)))) ,
  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.seg q (0 : Int) 1 (src :: (@List.nil Int)))
  ** (intArray.undef_seg q 1 nv)
  ** (intArray.full parent nv parent_data)
  ** (intArray.full dist nv dist_data)
|--
  “ (i < nv) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ ((0 : Int) <= src) ” &&
  “ (src < nv) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (l = (0 : Int)) ” &&
  “ (r = 1) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= nv) ” &&
  “ (((@Zlength Int) (parent_data)) = nv) ” &&
  “ (((@Zlength Int) (dist_data)) = nv) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j parent_data (0 : Int)) = (-1))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j dist_data (0 : Int)) = (-1))) ”
  &&  (((dist + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i dist i (0 : Int) nv dist_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.seg q (0 : Int) 1 (src :: (@List.nil Int)))
  ** (intArray.undef_seg q 1 nv)
  ** (intArray.full parent nv parent_data)

noncomputable def bfs_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (i : Int) (q : Int) ,
forall (PreH1 : (i < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : ((0 : Int) <= src)) (PreH5 : (src < nv)) (PreH6 : (GraphPre nv edges)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH8 : (l = (0 : Int))) (PreH9 : (r = 1)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= nv)) (PreH12 : (((@Zlength Int) (parent_data)) = nv)) (PreH13 : (((@Zlength Int) (dist_data)) = nv)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j parent_data (0 : Int)) = (-1)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j dist_data (0 : Int)) = (-1)))) ,
  (intArray.full dist nv ((@replace_Znth Int) (i) ((-1)) (dist_data)))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.seg q (0 : Int) 1 (src :: (@List.nil Int)))
  ** (intArray.undef_seg q 1 nv)
  ** (intArray.full parent nv parent_data)
|--
  “ (i < nv) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ ((0 : Int) <= src) ” &&
  “ (src < nv) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (l = (0 : Int)) ” &&
  “ (r = 1) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= nv) ” &&
  “ (((@Zlength Int) (parent_data)) = nv) ” &&
  “ (((@Zlength Int) (dist_data)) = nv) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j parent_data (0 : Int)) = (-1))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j dist_data (0 : Int)) = (-1))) ”
  &&  (((parent + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i parent i (0 : Int) nv parent_data)
  ** (intArray.full dist nv ((@replace_Znth Int) (i) ((-1)) (dist_data)))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.seg q (0 : Int) 1 (src :: (@List.nil Int)))
  ** (intArray.undef_seg q 1 nv)

noncomputable def bfs_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (i : Int) (q : Int) ,
forall (PreH1 : (i >= nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : ((0 : Int) <= src)) (PreH5 : (src < nv)) (PreH6 : (GraphPre nv edges)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH8 : (l = (0 : Int))) (PreH9 : (r = 1)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= nv)) (PreH12 : (((@Zlength Int) (parent_data)) = nv)) (PreH13 : (((@Zlength Int) (dist_data)) = nv)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j parent_data (0 : Int)) = (-1)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j dist_data (0 : Int)) = (-1)))) ,
  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.seg q (0 : Int) 1 (src :: (@List.nil Int)))
  ** (intArray.undef_seg q 1 nv)
  ** (intArray.full parent nv parent_data)
  ** (intArray.full dist nv dist_data)
|--
  “ (i >= nv) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ ((0 : Int) <= src) ” &&
  “ (src < nv) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (l = (0 : Int)) ” &&
  “ (r = 1) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= nv) ” &&
  “ (((@Zlength Int) (parent_data)) = nv) ” &&
  “ (((@Zlength Int) (dist_data)) = nv) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j parent_data (0 : Int)) = (-1))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> ((Znth j dist_data (0 : Int)) = (-1))) ”
  &&  (((dist + (src * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i dist src (0 : Int) nv dist_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.seg q (0 : Int) 1 (src :: (@List.nil Int)))
  ** (intArray.undef_seg q 1 nv)
  ** (intArray.full parent nv parent_data)

noncomputable def bfs_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (far : Int) (q : Int) ,
forall (PreH1 : (l < r)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (GraphPre nv edges)) (PreH5 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH6 : ((0 : Int) <= l)) (PreH7 : (l <= r)) (PreH8 : (r = ((@Zlength Int) (queue_data)))) (PreH9 : (r <= nv)) (PreH10 : ((0 : Int) <= far)) (PreH11 : (far < nv)) (PreH12 : forall (qindex : Int), ((((0 : Int) <= qindex) ∧ (qindex < r)) -> (((0 : Int) <= (Znth qindex queue_data (0 : Int))) ∧ ((Znth qindex queue_data (0 : Int)) < nv)))) (PreH13 : (BFSQueueState nv edges src l far queue_data parent_data dist_data)) ,
  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.seg q (0 : Int) r queue_data)
  ** (intArray.undef_seg q r nv)
  ** (intArray.full parent nv parent_data)
  ** (intArray.full dist nv dist_data)
|--
  “ (l < r) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l <= r) ” &&
  “ (r = ((@Zlength Int) (queue_data))) ” &&
  “ (r <= nv) ” &&
  “ ((0 : Int) <= far) ” &&
  “ (far < nv) ” &&
  “ forall (qindex : Int), ((((0 : Int) <= qindex) ∧ (qindex < r)) -> (((0 : Int) <= (Znth qindex queue_data (0 : Int))) ∧ ((Znth qindex queue_data (0 : Int)) < nv))) ” &&
  “ (BFSQueueState nv edges src l far queue_data parent_data dist_data) ”
  &&  (((q + (l * sizeof(INT)))) # Int |-> ((Znth (l - (0 : Int)) queue_data (0 : Int))))
  ** (intArray.missing_i q l (0 : Int) r queue_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.undef_seg q r nv)
  ** (intArray.full parent nv parent_data)
  ** (intArray.full dist nv dist_data)

noncomputable def bfs_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (far : Int) (q : Int) ,
forall (PreH1 : (l < r)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (GraphPre nv edges)) (PreH5 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH6 : ((0 : Int) <= l)) (PreH7 : (l <= r)) (PreH8 : (r = ((@Zlength Int) (queue_data)))) (PreH9 : (r <= nv)) (PreH10 : ((0 : Int) <= far)) (PreH11 : (far < nv)) (PreH12 : forall (qindex : Int), ((((0 : Int) <= qindex) ∧ (qindex < r)) -> (((0 : Int) <= (Znth qindex queue_data (0 : Int))) ∧ ((Znth qindex queue_data (0 : Int)) < nv)))) (PreH13 : (BFSQueueState nv edges src l far queue_data parent_data dist_data)) ,
  (intArray.seg q (0 : Int) r queue_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.undef_seg q r nv)
  ** (intArray.full parent nv parent_data)
  ** (intArray.full dist nv dist_data)
|--
  “ (l < r) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l <= r) ” &&
  “ (r = ((@Zlength Int) (queue_data))) ” &&
  “ (r <= nv) ” &&
  “ ((0 : Int) <= far) ” &&
  “ (far < nv) ” &&
  “ forall (qindex : Int), ((((0 : Int) <= qindex) ∧ (qindex < r)) -> (((0 : Int) <= (Znth qindex queue_data (0 : Int))) ∧ ((Znth qindex queue_data (0 : Int)) < nv))) ” &&
  “ (BFSQueueState nv edges src l far queue_data parent_data dist_data) ”
  &&  (((dist + ((Znth (l - (0 : Int)) queue_data (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) dist_data (0 : Int))))
  ** (intArray.missing_i dist (Znth (l - (0 : Int)) queue_data (0 : Int)) (0 : Int) nv dist_data)
  ** (intArray.seg q (0 : Int) r queue_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.undef_seg q r nv)
  ** (intArray.full parent nv parent_data)

noncomputable def bfs_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (far : Int) (q : Int) ,
forall (PreH1 : (l < r)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (GraphPre nv edges)) (PreH5 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH6 : ((0 : Int) <= l)) (PreH7 : (l <= r)) (PreH8 : (r = ((@Zlength Int) (queue_data)))) (PreH9 : (r <= nv)) (PreH10 : ((0 : Int) <= far)) (PreH11 : (far < nv)) (PreH12 : forall (qindex : Int), ((((0 : Int) <= qindex) ∧ (qindex < r)) -> (((0 : Int) <= (Znth qindex queue_data (0 : Int))) ∧ ((Znth qindex queue_data (0 : Int)) < nv)))) (PreH13 : (BFSQueueState nv edges src l far queue_data parent_data dist_data)) ,
  (intArray.full dist nv dist_data)
  ** (intArray.seg q (0 : Int) r queue_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.undef_seg q r nv)
  ** (intArray.full parent nv parent_data)
|--
  “ (l < r) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l <= r) ” &&
  “ (r = ((@Zlength Int) (queue_data))) ” &&
  “ (r <= nv) ” &&
  “ ((0 : Int) <= far) ” &&
  “ (far < nv) ” &&
  “ forall (qindex : Int), ((((0 : Int) <= qindex) ∧ (qindex < r)) -> (((0 : Int) <= (Znth qindex queue_data (0 : Int))) ∧ ((Znth qindex queue_data (0 : Int)) < nv))) ” &&
  “ (BFSQueueState nv edges src l far queue_data parent_data dist_data) ”
  &&  (((dist + (far * sizeof(INT)))) # Int |-> ((Znth far dist_data (0 : Int))))
  ** (intArray.missing_i dist far (0 : Int) nv dist_data)
  ** (intArray.seg q (0 : Int) r queue_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.undef_seg q r nv)
  ** (intArray.full parent nv parent_data)

noncomputable def bfs_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (far : Int) (q : Int) ,
forall (PreH1 : ((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) dist_data (0 : Int)) > (Znth far dist_data (0 : Int)))) (PreH2 : (l < r)) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : ((0 : Int) <= l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Int) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : ((0 : Int) <= far)) (PreH12 : (far < nv)) (PreH13 : forall (qindex : Int), ((((0 : Int) <= qindex) ∧ (qindex < r)) -> (((0 : Int) <= (Znth qindex queue_data (0 : Int))) ∧ ((Znth qindex queue_data (0 : Int)) < nv)))) (PreH14 : (BFSQueueState nv edges src l far queue_data parent_data dist_data)) ,
  (intArray.full dist nv dist_data)
  ** (intArray.seg q (0 : Int) r queue_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.undef_seg q r nv)
  ** (intArray.full parent nv parent_data)
|--
  “ ((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) dist_data (0 : Int)) > (Znth far dist_data (0 : Int))) ” &&
  “ (l < r) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l <= r) ” &&
  “ (r = ((@Zlength Int) (queue_data))) ” &&
  “ (r <= nv) ” &&
  “ ((0 : Int) <= far) ” &&
  “ (far < nv) ” &&
  “ forall (qindex : Int), ((((0 : Int) <= qindex) ∧ (qindex < r)) -> (((0 : Int) <= (Znth qindex queue_data (0 : Int))) ∧ ((Znth qindex queue_data (0 : Int)) < nv))) ” &&
  “ (BFSQueueState nv edges src l far queue_data parent_data dist_data) ”
  &&  (((head_p + ((Znth (l - (0 : Int)) queue_data (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int))))
  ** (intArray.missing_i head_p (Znth (l - (0 : Int)) queue_data (0 : Int)) (0 : Int) nv head_data)
  ** (intArray.full dist nv dist_data)
  ** (intArray.seg q (0 : Int) r queue_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.undef_seg q r nv)
  ** (intArray.full parent nv parent_data)

noncomputable def bfs_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (far : Int) (q : Int) ,
forall (PreH1 : ((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) dist_data (0 : Int)) <= (Znth far dist_data (0 : Int)))) (PreH2 : (l < r)) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : ((0 : Int) <= l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Int) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : ((0 : Int) <= far)) (PreH12 : (far < nv)) (PreH13 : forall (qindex : Int), ((((0 : Int) <= qindex) ∧ (qindex < r)) -> (((0 : Int) <= (Znth qindex queue_data (0 : Int))) ∧ ((Znth qindex queue_data (0 : Int)) < nv)))) (PreH14 : (BFSQueueState nv edges src l far queue_data parent_data dist_data)) ,
  (intArray.full dist nv dist_data)
  ** (intArray.seg q (0 : Int) r queue_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.undef_seg q r nv)
  ** (intArray.full parent nv parent_data)
|--
  “ ((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) dist_data (0 : Int)) <= (Znth far dist_data (0 : Int))) ” &&
  “ (l < r) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l <= r) ” &&
  “ (r = ((@Zlength Int) (queue_data))) ” &&
  “ (r <= nv) ” &&
  “ ((0 : Int) <= far) ” &&
  “ (far < nv) ” &&
  “ forall (qindex : Int), ((((0 : Int) <= qindex) ∧ (qindex < r)) -> (((0 : Int) <= (Znth qindex queue_data (0 : Int))) ∧ ((Znth qindex queue_data (0 : Int)) < nv))) ” &&
  “ (BFSQueueState nv edges src l far queue_data parent_data dist_data) ”
  &&  (((head_p + ((Znth (l - (0 : Int)) queue_data (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int))))
  ** (intArray.missing_i head_p (Znth (l - (0 : Int)) queue_data (0 : Int)) (0 : Int) nv head_data)
  ** (intArray.full dist nv dist_data)
  ** (intArray.seg q (0 : Int) r queue_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.undef_seg q r nv)
  ** (intArray.full parent nv parent_data)

noncomputable def bfs_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (v : Int) (far : Int) (e : Int) (q : Int) ,
forall (PreH1 : (e ≠ (-1))) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (GraphPre nv edges)) (PreH5 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH6 : ((0 : Int) < l)) (PreH7 : (l <= r)) (PreH8 : (r = ((@Zlength Int) (queue_data)))) (PreH9 : (r <= nv)) (PreH10 : ((0 : Int) <= v)) (PreH11 : (v < nv)) (PreH12 : ((0 : Int) <= far)) (PreH13 : (far < nv)) (PreH14 : ((-1) <= e)) (PreH15 : (e < ((2 * nv) - 2))) (PreH16 : ((e ≠ (-1)) -> (((((0 : Int) <= (Znth e to_data (0 : Int))) ∧ ((Znth e to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth e next_data (0 : Int)))) ∧ ((Znth e next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH17 : (((e ≠ (-1)) ∧ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) -> (r < nv))) (PreH18 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e)) ,
  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.seg q (0 : Int) r queue_data)
  ** (intArray.undef_seg q r nv)
  ** (intArray.full parent nv parent_data)
  ** (intArray.full dist nv dist_data)
|--
  “ (e ≠ (-1)) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ ((0 : Int) < l) ” &&
  “ (l <= r) ” &&
  “ (r = ((@Zlength Int) (queue_data))) ” &&
  “ (r <= nv) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < nv) ” &&
  “ ((0 : Int) <= far) ” &&
  “ (far < nv) ” &&
  “ ((-1) <= e) ” &&
  “ (e < ((2 * nv) - 2)) ” &&
  “ ((e ≠ (-1)) -> (((((0 : Int) <= (Znth e to_data (0 : Int))) ∧ ((Znth e to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth e next_data (0 : Int)))) ∧ ((Znth e next_data (0 : Int)) < ((2 * nv) - 2)))) ” &&
  “ (((e ≠ (-1)) ∧ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) -> (r < nv)) ” &&
  “ (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e) ”
  &&  (((to_p + (e * sizeof(INT)))) # Int |-> ((Znth e to_data (0 : Int))))
  ** (intArray.missing_i to_p e (0 : Int) ((2 * nv) - 2) to_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.seg q (0 : Int) r queue_data)
  ** (intArray.undef_seg q r nv)
  ** (intArray.full parent nv parent_data)
  ** (intArray.full dist nv dist_data)

noncomputable def bfs_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (v : Int) (far : Int) (e : Int) (q : Int) ,
forall (PreH1 : (e ≠ (-1))) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (GraphPre nv edges)) (PreH5 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH6 : ((0 : Int) < l)) (PreH7 : (l <= r)) (PreH8 : (r = ((@Zlength Int) (queue_data)))) (PreH9 : (r <= nv)) (PreH10 : ((0 : Int) <= v)) (PreH11 : (v < nv)) (PreH12 : ((0 : Int) <= far)) (PreH13 : (far < nv)) (PreH14 : ((-1) <= e)) (PreH15 : (e < ((2 * nv) - 2))) (PreH16 : ((e ≠ (-1)) -> (((((0 : Int) <= (Znth e to_data (0 : Int))) ∧ ((Znth e to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth e next_data (0 : Int)))) ∧ ((Znth e next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH17 : (((e ≠ (-1)) ∧ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) -> (r < nv))) (PreH18 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e)) ,
  (intArray.full to_p ((2 * nv) - 2) to_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.seg q (0 : Int) r queue_data)
  ** (intArray.undef_seg q r nv)
  ** (intArray.full parent nv parent_data)
  ** (intArray.full dist nv dist_data)
|--
  “ (e ≠ (-1)) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ ((0 : Int) < l) ” &&
  “ (l <= r) ” &&
  “ (r = ((@Zlength Int) (queue_data))) ” &&
  “ (r <= nv) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < nv) ” &&
  “ ((0 : Int) <= far) ” &&
  “ (far < nv) ” &&
  “ ((-1) <= e) ” &&
  “ (e < ((2 * nv) - 2)) ” &&
  “ ((e ≠ (-1)) -> (((((0 : Int) <= (Znth e to_data (0 : Int))) ∧ ((Znth e to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth e next_data (0 : Int)))) ∧ ((Znth e next_data (0 : Int)) < ((2 * nv) - 2)))) ” &&
  “ (((e ≠ (-1)) ∧ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) -> (r < nv)) ” &&
  “ (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e) ”
  &&  (((dist + ((Znth e to_data (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int))))
  ** (intArray.missing_i dist (Znth e to_data (0 : Int)) (0 : Int) nv dist_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.seg q (0 : Int) r queue_data)
  ** (intArray.undef_seg q r nv)
  ** (intArray.full parent nv parent_data)

noncomputable def bfs_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (v : Int) (far : Int) (e : Int) (q : Int) ,
forall (PreH1 : ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : ((0 : Int) < l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Int) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : ((0 : Int) <= v)) (PreH12 : (v < nv)) (PreH13 : ((0 : Int) <= far)) (PreH14 : (far < nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e < ((2 * nv) - 2))) (PreH17 : ((e ≠ (-1)) -> (((((0 : Int) <= (Znth e to_data (0 : Int))) ∧ ((Znth e to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth e next_data (0 : Int)))) ∧ ((Znth e next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH18 : (((e ≠ (-1)) ∧ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) -> (r < nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e)) ,
  (intArray.full dist nv dist_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.seg q (0 : Int) r queue_data)
  ** (intArray.undef_seg q r nv)
  ** (intArray.full parent nv parent_data)
|--
  “ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int)) ” &&
  “ (e ≠ (-1)) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ ((0 : Int) < l) ” &&
  “ (l <= r) ” &&
  “ (r = ((@Zlength Int) (queue_data))) ” &&
  “ (r <= nv) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < nv) ” &&
  “ ((0 : Int) <= far) ” &&
  “ (far < nv) ” &&
  “ ((-1) <= e) ” &&
  “ (e < ((2 * nv) - 2)) ” &&
  “ ((e ≠ (-1)) -> (((((0 : Int) <= (Znth e to_data (0 : Int))) ∧ ((Znth e to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth e next_data (0 : Int)))) ∧ ((Znth e next_data (0 : Int)) < ((2 * nv) - 2)))) ” &&
  “ (((e ≠ (-1)) ∧ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) -> (r < nv)) ” &&
  “ (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e) ”
  &&  (((to_p + (e * sizeof(INT)))) # Int |-> ((Znth e to_data (0 : Int))))
  ** (intArray.missing_i to_p e (0 : Int) ((2 * nv) - 2) to_data)
  ** (intArray.full dist nv dist_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.seg q (0 : Int) r queue_data)
  ** (intArray.undef_seg q r nv)
  ** (intArray.full parent nv parent_data)

noncomputable def bfs_partial_solve_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (v : Int) (far : Int) (e : Int) (q : Int) ,
forall (PreH1 : ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : ((0 : Int) < l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Int) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : ((0 : Int) <= v)) (PreH12 : (v < nv)) (PreH13 : ((0 : Int) <= far)) (PreH14 : (far < nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e < ((2 * nv) - 2))) (PreH17 : ((e ≠ (-1)) -> (((((0 : Int) <= (Znth e to_data (0 : Int))) ∧ ((Znth e to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth e next_data (0 : Int)))) ∧ ((Znth e next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH18 : (((e ≠ (-1)) ∧ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) -> (r < nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e)) ,
  (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full dist nv dist_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.seg q (0 : Int) r queue_data)
  ** (intArray.undef_seg q r nv)
  ** (intArray.full parent nv parent_data)
|--
  “ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int)) ” &&
  “ (e ≠ (-1)) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ ((0 : Int) < l) ” &&
  “ (l <= r) ” &&
  “ (r = ((@Zlength Int) (queue_data))) ” &&
  “ (r <= nv) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < nv) ” &&
  “ ((0 : Int) <= far) ” &&
  “ (far < nv) ” &&
  “ ((-1) <= e) ” &&
  “ (e < ((2 * nv) - 2)) ” &&
  “ ((e ≠ (-1)) -> (((((0 : Int) <= (Znth e to_data (0 : Int))) ∧ ((Znth e to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth e next_data (0 : Int)))) ∧ ((Znth e next_data (0 : Int)) < ((2 * nv) - 2)))) ” &&
  “ (((e ≠ (-1)) ∧ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) -> (r < nv)) ” &&
  “ (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e) ”
  &&  (((dist + (v * sizeof(INT)))) # Int |-> ((Znth v dist_data (0 : Int))))
  ** (intArray.missing_i dist v (0 : Int) nv dist_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.seg q (0 : Int) r queue_data)
  ** (intArray.undef_seg q r nv)
  ** (intArray.full parent nv parent_data)

noncomputable def bfs_partial_solve_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (v : Int) (far : Int) (e : Int) (q : Int) ,
forall (PreH1 : ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : ((0 : Int) < l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Int) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : ((0 : Int) <= v)) (PreH12 : (v < nv)) (PreH13 : ((0 : Int) <= far)) (PreH14 : (far < nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e < ((2 * nv) - 2))) (PreH17 : ((e ≠ (-1)) -> (((((0 : Int) <= (Znth e to_data (0 : Int))) ∧ ((Znth e to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth e next_data (0 : Int)))) ∧ ((Znth e next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH18 : (((e ≠ (-1)) ∧ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) -> (r < nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e)) ,
  (intArray.full dist nv dist_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.seg q (0 : Int) r queue_data)
  ** (intArray.undef_seg q r nv)
  ** (intArray.full parent nv parent_data)
|--
  “ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int)) ” &&
  “ (e ≠ (-1)) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ ((0 : Int) < l) ” &&
  “ (l <= r) ” &&
  “ (r = ((@Zlength Int) (queue_data))) ” &&
  “ (r <= nv) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < nv) ” &&
  “ ((0 : Int) <= far) ” &&
  “ (far < nv) ” &&
  “ ((-1) <= e) ” &&
  “ (e < ((2 * nv) - 2)) ” &&
  “ ((e ≠ (-1)) -> (((((0 : Int) <= (Znth e to_data (0 : Int))) ∧ ((Znth e to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth e next_data (0 : Int)))) ∧ ((Znth e next_data (0 : Int)) < ((2 * nv) - 2)))) ” &&
  “ (((e ≠ (-1)) ∧ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) -> (r < nv)) ” &&
  “ (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e) ”
  &&  (((dist + ((Znth e to_data (0 : Int)) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i dist (Znth e to_data (0 : Int)) (0 : Int) nv dist_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.seg q (0 : Int) r queue_data)
  ** (intArray.undef_seg q r nv)
  ** (intArray.full parent nv parent_data)

noncomputable def bfs_partial_solve_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (v : Int) (far : Int) (e : Int) (q : Int) ,
forall (PreH1 : ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : ((0 : Int) < l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Int) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : ((0 : Int) <= v)) (PreH12 : (v < nv)) (PreH13 : ((0 : Int) <= far)) (PreH14 : (far < nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e < ((2 * nv) - 2))) (PreH17 : ((e ≠ (-1)) -> (((((0 : Int) <= (Znth e to_data (0 : Int))) ∧ ((Znth e to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth e next_data (0 : Int)))) ∧ ((Znth e next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH18 : (((e ≠ (-1)) ∧ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) -> (r < nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e)) ,
  (intArray.full dist nv ((@replace_Znth Int) ((Znth e to_data (0 : Int))) (((Znth v dist_data (0 : Int)) + 1)) (dist_data)))
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.seg q (0 : Int) r queue_data)
  ** (intArray.undef_seg q r nv)
  ** (intArray.full parent nv parent_data)
|--
  “ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int)) ” &&
  “ (e ≠ (-1)) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ ((0 : Int) < l) ” &&
  “ (l <= r) ” &&
  “ (r = ((@Zlength Int) (queue_data))) ” &&
  “ (r <= nv) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < nv) ” &&
  “ ((0 : Int) <= far) ” &&
  “ (far < nv) ” &&
  “ ((-1) <= e) ” &&
  “ (e < ((2 * nv) - 2)) ” &&
  “ ((e ≠ (-1)) -> (((((0 : Int) <= (Znth e to_data (0 : Int))) ∧ ((Znth e to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth e next_data (0 : Int)))) ∧ ((Znth e next_data (0 : Int)) < ((2 * nv) - 2)))) ” &&
  “ (((e ≠ (-1)) ∧ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) -> (r < nv)) ” &&
  “ (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e) ”
  &&  (((to_p + (e * sizeof(INT)))) # Int |-> ((Znth e to_data (0 : Int))))
  ** (intArray.missing_i to_p e (0 : Int) ((2 * nv) - 2) to_data)
  ** (intArray.full dist nv ((@replace_Znth Int) ((Znth e to_data (0 : Int))) (((Znth v dist_data (0 : Int)) + 1)) (dist_data)))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.seg q (0 : Int) r queue_data)
  ** (intArray.undef_seg q r nv)
  ** (intArray.full parent nv parent_data)

noncomputable def bfs_partial_solve_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (v : Int) (far : Int) (e : Int) (q : Int) ,
forall (PreH1 : ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : ((0 : Int) < l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Int) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : ((0 : Int) <= v)) (PreH12 : (v < nv)) (PreH13 : ((0 : Int) <= far)) (PreH14 : (far < nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e < ((2 * nv) - 2))) (PreH17 : ((e ≠ (-1)) -> (((((0 : Int) <= (Znth e to_data (0 : Int))) ∧ ((Znth e to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth e next_data (0 : Int)))) ∧ ((Znth e next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH18 : (((e ≠ (-1)) ∧ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) -> (r < nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e)) ,
  (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full dist nv ((@replace_Znth Int) ((Znth e to_data (0 : Int))) (((Znth v dist_data (0 : Int)) + 1)) (dist_data)))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.seg q (0 : Int) r queue_data)
  ** (intArray.undef_seg q r nv)
  ** (intArray.full parent nv parent_data)
|--
  “ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int)) ” &&
  “ (e ≠ (-1)) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ ((0 : Int) < l) ” &&
  “ (l <= r) ” &&
  “ (r = ((@Zlength Int) (queue_data))) ” &&
  “ (r <= nv) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < nv) ” &&
  “ ((0 : Int) <= far) ” &&
  “ (far < nv) ” &&
  “ ((-1) <= e) ” &&
  “ (e < ((2 * nv) - 2)) ” &&
  “ ((e ≠ (-1)) -> (((((0 : Int) <= (Znth e to_data (0 : Int))) ∧ ((Znth e to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth e next_data (0 : Int)))) ∧ ((Znth e next_data (0 : Int)) < ((2 * nv) - 2)))) ” &&
  “ (((e ≠ (-1)) ∧ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) -> (r < nv)) ” &&
  “ (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e) ”
  &&  (((parent + ((Znth e to_data (0 : Int)) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i parent (Znth e to_data (0 : Int)) (0 : Int) nv parent_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full dist nv ((@replace_Znth Int) ((Znth e to_data (0 : Int))) (((Znth v dist_data (0 : Int)) + 1)) (dist_data)))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.seg q (0 : Int) r queue_data)
  ** (intArray.undef_seg q r nv)

noncomputable def bfs_partial_solve_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (v : Int) (far : Int) (e : Int) (q : Int) ,
forall (PreH1 : ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : ((0 : Int) < l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Int) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : ((0 : Int) <= v)) (PreH12 : (v < nv)) (PreH13 : ((0 : Int) <= far)) (PreH14 : (far < nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e < ((2 * nv) - 2))) (PreH17 : ((e ≠ (-1)) -> (((((0 : Int) <= (Znth e to_data (0 : Int))) ∧ ((Znth e to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth e next_data (0 : Int)))) ∧ ((Znth e next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH18 : (((e ≠ (-1)) ∧ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) -> (r < nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e)) ,
  (intArray.full parent nv ((@replace_Znth Int) ((Znth e to_data (0 : Int))) (v) (parent_data)))
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full dist nv ((@replace_Znth Int) ((Znth e to_data (0 : Int))) (((Znth v dist_data (0 : Int)) + 1)) (dist_data)))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.seg q (0 : Int) r queue_data)
  ** (intArray.undef_seg q r nv)
|--
  “ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int)) ” &&
  “ (e ≠ (-1)) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ ((0 : Int) < l) ” &&
  “ (l <= r) ” &&
  “ (r = ((@Zlength Int) (queue_data))) ” &&
  “ (r <= nv) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < nv) ” &&
  “ ((0 : Int) <= far) ” &&
  “ (far < nv) ” &&
  “ ((-1) <= e) ” &&
  “ (e < ((2 * nv) - 2)) ” &&
  “ ((e ≠ (-1)) -> (((((0 : Int) <= (Znth e to_data (0 : Int))) ∧ ((Znth e to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth e next_data (0 : Int)))) ∧ ((Znth e next_data (0 : Int)) < ((2 * nv) - 2)))) ” &&
  “ (((e ≠ (-1)) ∧ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) -> (r < nv)) ” &&
  “ (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e) ”
  &&  (((to_p + (e * sizeof(INT)))) # Int |-> ((Znth e to_data (0 : Int))))
  ** (intArray.missing_i to_p e (0 : Int) ((2 * nv) - 2) to_data)
  ** (intArray.full parent nv ((@replace_Znth Int) ((Znth e to_data (0 : Int))) (v) (parent_data)))
  ** (intArray.full dist nv ((@replace_Znth Int) ((Znth e to_data (0 : Int))) (((Znth v dist_data (0 : Int)) + 1)) (dist_data)))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.seg q (0 : Int) r queue_data)
  ** (intArray.undef_seg q r nv)

noncomputable def bfs_partial_solve_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (v : Int) (far : Int) (e : Int) (q : Int) ,
forall (PreH1 : ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : ((0 : Int) < l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Int) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : ((0 : Int) <= v)) (PreH12 : (v < nv)) (PreH13 : ((0 : Int) <= far)) (PreH14 : (far < nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e < ((2 * nv) - 2))) (PreH17 : ((e ≠ (-1)) -> (((((0 : Int) <= (Znth e to_data (0 : Int))) ∧ ((Znth e to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth e next_data (0 : Int)))) ∧ ((Znth e next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH18 : (((e ≠ (-1)) ∧ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) -> (r < nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e)) ,
  (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full parent nv ((@replace_Znth Int) ((Znth e to_data (0 : Int))) (v) (parent_data)))
  ** (intArray.full dist nv ((@replace_Znth Int) ((Znth e to_data (0 : Int))) (((Znth v dist_data (0 : Int)) + 1)) (dist_data)))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.seg q (0 : Int) r queue_data)
  ** (intArray.undef_seg q r nv)
|--
  “ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int)) ” &&
  “ (e ≠ (-1)) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ ((0 : Int) < l) ” &&
  “ (l <= r) ” &&
  “ (r = ((@Zlength Int) (queue_data))) ” &&
  “ (r <= nv) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < nv) ” &&
  “ ((0 : Int) <= far) ” &&
  “ (far < nv) ” &&
  “ ((-1) <= e) ” &&
  “ (e < ((2 * nv) - 2)) ” &&
  “ ((e ≠ (-1)) -> (((((0 : Int) <= (Znth e to_data (0 : Int))) ∧ ((Znth e to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth e next_data (0 : Int)))) ∧ ((Znth e next_data (0 : Int)) < ((2 * nv) - 2)))) ” &&
  “ (((e ≠ (-1)) ∧ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) -> (r < nv)) ” &&
  “ (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e) ”
  &&  (((q + (r * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg q (r + 1) nv)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full parent nv ((@replace_Znth Int) ((Znth e to_data (0 : Int))) (v) (parent_data)))
  ** (intArray.full dist nv ((@replace_Znth Int) ((Znth e to_data (0 : Int))) (((Znth v dist_data (0 : Int)) + 1)) (dist_data)))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.seg q (0 : Int) r queue_data)

noncomputable def bfs_partial_solve_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (v : Int) (far : Int) (e : Int) (q : Int) ,
forall (PreH1 : ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : ((0 : Int) < l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Int) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : ((0 : Int) <= v)) (PreH12 : (v < nv)) (PreH13 : ((0 : Int) <= far)) (PreH14 : (far < nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e < ((2 * nv) - 2))) (PreH17 : ((e ≠ (-1)) -> (((((0 : Int) <= (Znth e to_data (0 : Int))) ∧ ((Znth e to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth e next_data (0 : Int)))) ∧ ((Znth e next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH18 : (((e ≠ (-1)) ∧ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) -> (r < nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e)) ,
  (intArray.seg q (0 : Int) (r + 1) (queue_data ++ ((Znth e to_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg q (r + 1) nv)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full parent nv ((@replace_Znth Int) ((Znth e to_data (0 : Int))) (v) (parent_data)))
  ** (intArray.full dist nv ((@replace_Znth Int) ((Znth e to_data (0 : Int))) (((Znth v dist_data (0 : Int)) + 1)) (dist_data)))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
|--
  “ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int)) ” &&
  “ (e ≠ (-1)) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ ((0 : Int) < l) ” &&
  “ (l <= r) ” &&
  “ (r = ((@Zlength Int) (queue_data))) ” &&
  “ (r <= nv) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < nv) ” &&
  “ ((0 : Int) <= far) ” &&
  “ (far < nv) ” &&
  “ ((-1) <= e) ” &&
  “ (e < ((2 * nv) - 2)) ” &&
  “ ((e ≠ (-1)) -> (((((0 : Int) <= (Znth e to_data (0 : Int))) ∧ ((Znth e to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth e next_data (0 : Int)))) ∧ ((Znth e next_data (0 : Int)) < ((2 * nv) - 2)))) ” &&
  “ (((e ≠ (-1)) ∧ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) -> (r < nv)) ” &&
  “ (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e) ”
  &&  (((next_p + (e * sizeof(INT)))) # Int |-> ((Znth e next_data (0 : Int))))
  ** (intArray.missing_i next_p e (0 : Int) ((2 * nv) - 2) next_data)
  ** (intArray.seg q (0 : Int) (r + 1) (queue_data ++ ((Znth e to_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg q (r + 1) nv)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full parent nv ((@replace_Znth Int) ((Znth e to_data (0 : Int))) (v) (parent_data)))
  ** (intArray.full dist nv ((@replace_Znth Int) ((Znth e to_data (0 : Int))) (((Znth v dist_data (0 : Int)) + 1)) (dist_data)))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)

noncomputable def bfs_partial_solve_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (v : Int) (far : Int) (e : Int) (q : Int) ,
forall (PreH1 : ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) >= (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : ((0 : Int) < l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Int) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : ((0 : Int) <= v)) (PreH12 : (v < nv)) (PreH13 : ((0 : Int) <= far)) (PreH14 : (far < nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e < ((2 * nv) - 2))) (PreH17 : ((e ≠ (-1)) -> (((((0 : Int) <= (Znth e to_data (0 : Int))) ∧ ((Znth e to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth e next_data (0 : Int)))) ∧ ((Znth e next_data (0 : Int)) < ((2 * nv) - 2))))) (PreH18 : (((e ≠ (-1)) ∧ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) -> (r < nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e)) ,
  (intArray.full dist nv dist_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.seg q (0 : Int) r queue_data)
  ** (intArray.undef_seg q r nv)
  ** (intArray.full parent nv parent_data)
|--
  “ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) >= (0 : Int)) ” &&
  “ (e ≠ (-1)) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ ((0 : Int) < l) ” &&
  “ (l <= r) ” &&
  “ (r = ((@Zlength Int) (queue_data))) ” &&
  “ (r <= nv) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < nv) ” &&
  “ ((0 : Int) <= far) ” &&
  “ (far < nv) ” &&
  “ ((-1) <= e) ” &&
  “ (e < ((2 * nv) - 2)) ” &&
  “ ((e ≠ (-1)) -> (((((0 : Int) <= (Znth e to_data (0 : Int))) ∧ ((Znth e to_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth e next_data (0 : Int)))) ∧ ((Znth e next_data (0 : Int)) < ((2 * nv) - 2)))) ” &&
  “ (((e ≠ (-1)) ∧ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) < (0 : Int))) -> (r < nv)) ” &&
  “ (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e) ”
  &&  (((next_p + (e * sizeof(INT)))) # Int |-> ((Znth e next_data (0 : Int))))
  ** (intArray.missing_i next_p e (0 : Int) ((2 * nv) - 2) next_data)
  ** (intArray.full dist nv dist_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.seg q (0 : Int) r queue_data)
  ** (intArray.undef_seg q r nv)
  ** (intArray.full parent nv parent_data)

noncomputable def bfs_partial_solve_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (far : Int) (q : Int) ,
forall (PreH1 : (1 <= nv)) (PreH2 : (((@Zlength Int) (queue_data)) = nv)) (PreH3 : (BFSResult nv edges src parent_data dist_data far)) ,
  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full q nv queue_data)
  ** (intArray.full parent nv parent_data)
  ** (intArray.full dist nv dist_data)
|--
  “ ((0 : Int) <= nv) ” &&
  “ (((@Zlength Int) (queue_data)) = nv) ” &&
  “ (1 <= nv) ” &&
  “ (((@Zlength Int) (queue_data)) = nv) ” &&
  “ (BFSResult nv edges src parent_data dist_data far) ”
  &&  (intArray.full q nv queue_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent nv parent_data)
  ** (intArray.full dist nv dist_data)

noncomputable def solver_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (to_before : Int) (next_before : Int) (nn : Int) (k : Int) (eu : Int) (ev : Int) (retval : Int) (retval_2 : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength (Int × Int)) (edges)) = (nv - 1))) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> ((((1 <= ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i edges __default))) <= nv)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i edges __default))) <= nv)))) (PreH9 : (Pre nv k edges)) (PreH10 : (nn = nv)) (PreH11 : (((@Zlength Int) (eu_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH12 : (((@Zlength Int) (ev_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth i edges __default))) - 1)) ∧ ((Znth i ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth i edges __default))) - 1))))) ,
  (intArray.full retval_2 nv ((@repeat_Z Int) ((0 : Int)) (nv)))
  ** (intArray.undef_full retval nv)
  ** ((( &( "nn" ) )) # Int |-> (nn))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "head" ) )) # Ptr |-> (retval))
  ** ((( &( "to" ) )) # Ptr |-> (to_before))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_before))
  ** ((( &( "deg" ) )) # Ptr |-> (retval_2))
|--
  “ (((2 * nn) - 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * nn) - 2)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (to_before : Int) (next_before : Int) (nn : Int) (k : Int) (eu : Int) (ev : Int) (retval : Int) (retval_2 : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength (Int × Int)) (edges)) = (nv - 1))) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> ((((1 <= ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i edges __default))) <= nv)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i edges __default))) <= nv)))) (PreH9 : (Pre nv k edges)) (PreH10 : (nn = nv)) (PreH11 : (((@Zlength Int) (eu_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH12 : (((@Zlength Int) (ev_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth i edges __default))) - 1)) ∧ ((Znth i ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth i edges __default))) - 1))))) ,
  (intArray.full retval_2 nv ((@repeat_Z Int) ((0 : Int)) (nv)))
  ** (intArray.undef_full retval nv)
  ** ((( &( "nn" ) )) # Int |-> (nn))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "head" ) )) # Ptr |-> (retval))
  ** ((( &( "to" ) )) # Ptr |-> (to_before))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_before))
  ** ((( &( "deg" ) )) # Ptr |-> (retval_2))
|--
  “ ((2 * nn) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * nn)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (to_before : Int) (next_before : Int) (nn : Int) (k : Int) (eu : Int) (ev : Int) (retval : Int) (retval_2 : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength (Int × Int)) (edges)) = (nv - 1))) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> ((((1 <= ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i edges __default))) <= nv)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i edges __default))) <= nv)))) (PreH9 : (Pre nv k edges)) (PreH10 : (nn = nv)) (PreH11 : (((@Zlength Int) (eu_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH12 : (((@Zlength Int) (ev_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth i edges __default))) - 1)) ∧ ((Znth i ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth i edges __default))) - 1))))) ,
  (intArray.full retval_2 nv ((@repeat_Z Int) ((0 : Int)) (nv)))
  ** (intArray.undef_full retval nv)
  ** ((( &( "nn" ) )) # Int |-> (nn))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "head" ) )) # Ptr |-> (retval))
  ** ((( &( "to" ) )) # Ptr |-> (to_before))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_before))
  ** ((( &( "deg" ) )) # Ptr |-> (retval_2))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (to_before : Int) (next_before : Int) (nn : Int) (k : Int) (eu : Int) (ev : Int) (retval : Int) (retval_2 : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength (Int × Int)) (edges)) = (nv - 1))) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> ((((1 <= ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i edges __default))) <= nv)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i edges __default))) <= nv)))) (PreH9 : (Pre nv k edges)) (PreH10 : (nn = nv)) (PreH11 : (((@Zlength Int) (eu_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH12 : (((@Zlength Int) (ev_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth i edges __default))) - 1)) ∧ ((Znth i ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth i edges __default))) - 1))))) ,
  (intArray.full retval_2 nv ((@repeat_Z Int) ((0 : Int)) (nv)))
  ** (intArray.undef_full retval nv)
  ** ((( &( "nn" ) )) # Int |-> (nn))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "head" ) )) # Ptr |-> (retval))
  ** ((( &( "to" ) )) # Ptr |-> (to_before))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_before))
  ** ((( &( "deg" ) )) # Ptr |-> (retval_2))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (next_before : Int) (nn : Int) (k : Int) (eu : Int) (ev : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : (retval ≠ (0 : Int))) (PreH4 : (1 <= nv)) (PreH5 : (nv <= 100000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 1000000000)) (PreH8 : (((@Zlength (Int × Int)) (edges)) = (nv - 1))) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> ((((1 <= ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i edges __default))) <= nv)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i edges __default))) <= nv)))) (PreH10 : (Pre nv k edges)) (PreH11 : (nn = nv)) (PreH12 : (((@Zlength Int) (eu_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH13 : (((@Zlength Int) (ev_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH14 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth i edges __default))) - 1)) ∧ ((Znth i ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth i edges __default))) - 1))))) ,
  (intArray.undef_full retval_3 ((2 * nv) - 2))
  ** (intArray.full retval_2 nv ((@repeat_Z Int) ((0 : Int)) (nv)))
  ** (intArray.undef_full retval nv)
  ** ((( &( "nn" ) )) # Int |-> (nn))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "head" ) )) # Ptr |-> (retval))
  ** ((( &( "to" ) )) # Ptr |-> (retval_3))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_before))
  ** ((( &( "deg" ) )) # Ptr |-> (retval_2))
|--
  “ (((2 * nn) - 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * nn) - 2)) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (next_before : Int) (nn : Int) (k : Int) (eu : Int) (ev : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : (retval ≠ (0 : Int))) (PreH4 : (1 <= nv)) (PreH5 : (nv <= 100000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 1000000000)) (PreH8 : (((@Zlength (Int × Int)) (edges)) = (nv - 1))) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> ((((1 <= ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i edges __default))) <= nv)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i edges __default))) <= nv)))) (PreH10 : (Pre nv k edges)) (PreH11 : (nn = nv)) (PreH12 : (((@Zlength Int) (eu_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH13 : (((@Zlength Int) (ev_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH14 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth i edges __default))) - 1)) ∧ ((Znth i ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth i edges __default))) - 1))))) ,
  (intArray.undef_full retval_3 ((2 * nv) - 2))
  ** (intArray.full retval_2 nv ((@repeat_Z Int) ((0 : Int)) (nv)))
  ** (intArray.undef_full retval nv)
  ** ((( &( "nn" ) )) # Int |-> (nn))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "head" ) )) # Ptr |-> (retval))
  ** ((( &( "to" ) )) # Ptr |-> (retval_3))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_before))
  ** ((( &( "deg" ) )) # Ptr |-> (retval_2))
|--
  “ ((2 * nn) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * nn)) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (next_before : Int) (nn : Int) (k : Int) (eu : Int) (ev : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : (retval ≠ (0 : Int))) (PreH4 : (1 <= nv)) (PreH5 : (nv <= 100000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 1000000000)) (PreH8 : (((@Zlength (Int × Int)) (edges)) = (nv - 1))) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> ((((1 <= ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i edges __default))) <= nv)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i edges __default))) <= nv)))) (PreH10 : (Pre nv k edges)) (PreH11 : (nn = nv)) (PreH12 : (((@Zlength Int) (eu_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH13 : (((@Zlength Int) (ev_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH14 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth i edges __default))) - 1)) ∧ ((Znth i ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth i edges __default))) - 1))))) ,
  (intArray.undef_full retval_3 ((2 * nv) - 2))
  ** (intArray.full retval_2 nv ((@repeat_Z Int) ((0 : Int)) (nv)))
  ** (intArray.undef_full retval nv)
  ** ((( &( "nn" ) )) # Int |-> (nn))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "head" ) )) # Ptr |-> (retval))
  ** ((( &( "to" ) )) # Ptr |-> (retval_3))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_before))
  ** ((( &( "deg" ) )) # Ptr |-> (retval_2))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (next_before : Int) (nn : Int) (k : Int) (eu : Int) (ev : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : (retval ≠ (0 : Int))) (PreH4 : (1 <= nv)) (PreH5 : (nv <= 100000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 1000000000)) (PreH8 : (((@Zlength (Int × Int)) (edges)) = (nv - 1))) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> ((((1 <= ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i edges __default))) <= nv)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i edges __default))) <= nv)))) (PreH10 : (Pre nv k edges)) (PreH11 : (nn = nv)) (PreH12 : (((@Zlength Int) (eu_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH13 : (((@Zlength Int) (ev_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH14 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth i edges __default))) - 1)) ∧ ((Znth i ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth i edges __default))) - 1))))) ,
  (intArray.undef_full retval_3 ((2 * nv) - 2))
  ** (intArray.full retval_2 nv ((@repeat_Z Int) ((0 : Int)) (nv)))
  ** (intArray.undef_full retval nv)
  ** ((( &( "nn" ) )) # Int |-> (nn))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "head" ) )) # Ptr |-> (retval))
  ** ((( &( "to" ) )) # Ptr |-> (retval_3))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_before))
  ** ((( &( "deg" ) )) # Ptr |-> (retval_2))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (nn : Int) (k : Int) (eu : Int) (ev : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval_4 ≠ (0 : Int))) (PreH2 : (retval_3 ≠ (0 : Int))) (PreH3 : (retval_2 ≠ (0 : Int))) (PreH4 : (retval ≠ (0 : Int))) (PreH5 : (1 <= nv)) (PreH6 : (nv <= 100000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (((@Zlength (Int × Int)) (edges)) = (nv - 1))) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> ((((1 <= ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i edges __default))) <= nv)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i edges __default))) <= nv)))) (PreH11 : (Pre nv k edges)) (PreH12 : (nn = nv)) (PreH13 : (((@Zlength Int) (eu_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH14 : (((@Zlength Int) (ev_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH15 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth i edges __default))) - 1)) ∧ ((Znth i ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth i edges __default))) - 1))))) ,
  ((( &( "i" ) )) # Int |->_)
  ** (intArray.undef_full retval_4 ((2 * nv) - 2))
  ** (intArray.undef_full retval_3 ((2 * nv) - 2))
  ** (intArray.full retval_2 nv ((@repeat_Z Int) ((0 : Int)) (nv)))
  ** (intArray.undef_full retval nv)
  ** ((( &( "nn" ) )) # Int |-> (nn))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "head" ) )) # Ptr |-> (retval))
  ** ((( &( "to" ) )) # Ptr |-> (retval_3))
  ** ((( &( "nxt" ) )) # Ptr |-> (retval_4))
  ** ((( &( "deg" ) )) # Ptr |-> (retval_2))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_init : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : (GraphPre nv edges)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= nv)) (PreH10 : (((@Zlength Int) (head_init)) = i)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < i)) -> ((Znth q head_init (0 : Int)) = (-1)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.seg head_p (0 : Int) (i + 1) (head_init ++ ((-1) :: (@List.nil Int))))
  ** (intArray.undef_seg head_p (i + 1) nv)
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.undef_full to_p ((2 * nv) - 2))
  ** (intArray.undef_full next_p ((2 * nv) - 2))
  ** (intArray.full deg_p nv ((@repeat_Z Int) ((0 : Int)) (nv)))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_init : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : (GraphPre nv edges)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= nv)) (PreH10 : (((@Zlength Int) (head_init)) = i)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < i)) -> ((Znth q head_init (0 : Int)) = (-1)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.seg head_p (0 : Int) (i + 1) (head_init ++ ((-1) :: (@List.nil Int))))
  ** (intArray.undef_seg head_p (i + 1) nv)
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.undef_full to_p ((2 * nv) - 2))
  ** (intArray.undef_full next_p ((2 * nv) - 2))
  ** (intArray.full deg_p nv ((@repeat_Z Int) ((0 : Int)) (nv)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_init : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : (GraphPre nv edges)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= nv)) (PreH10 : (((@Zlength Int) (head_init)) = i)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < i)) -> ((Znth q head_init (0 : Int)) = (-1)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.seg head_p (0 : Int) i head_init)
  ** (intArray.undef_seg head_p i nv)
  ** (intArray.undef_full to_p ((2 * nv) - 2))
  ** (intArray.undef_full next_p ((2 * nv) - 2))
  ** (intArray.full deg_p nv ((@repeat_Z Int) ((0 : Int)) (nv)))
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_init : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : (GraphPre nv edges)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= nv)) (PreH10 : (((@Zlength Int) (head_init)) = i)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < i)) -> ((Znth q head_init (0 : Int)) = (-1)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.seg head_p (0 : Int) i head_init)
  ** (intArray.undef_seg head_p i nv)
  ** (intArray.undef_full to_p ((2 * nv) - 2))
  ** (intArray.undef_full next_p ((2 * nv) - 2))
  ** (intArray.full deg_p nv ((@repeat_Z Int) ((0 : Int)) (nv)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_init : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : (GraphPre nv edges)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= nv)) (PreH10 : (((@Zlength Int) (head_init)) = i)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < i)) -> ((Znth q head_init (0 : Int)) = (-1)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  ((( &( "ec" ) )) # Int |->_)
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.seg head_p (0 : Int) i head_init)
  ** (intArray.undef_seg head_p i nv)
  ** (intArray.undef_full to_p ((2 * nv) - 2))
  ** (intArray.undef_full next_p ((2 * nv) - 2))
  ** (intArray.full deg_p nv ((@repeat_Z Int) ((0 : Int)) (nv)))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_init : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : (GraphPre nv edges)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= nv)) (PreH10 : (((@Zlength Int) (head_init)) = i)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < i)) -> ((Znth q head_init (0 : Int)) = (-1)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "ec" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.seg head_p (0 : Int) i head_init)
  ** (intArray.undef_seg head_p i nv)
  ** (intArray.undef_full to_p ((2 * nv) - 2))
  ** (intArray.undef_full next_p ((2 * nv) - 2))
  ** (intArray.full deg_p nv ((@repeat_Z Int) ((0 : Int)) (nv)))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (degree_data : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (1 <= nv)) (PreH2 : (nv <= 100000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (Pre nv k edges)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (nv - 1))) (PreH8 : (ec = (2 * i))) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (to_done)) = ec)) (PreH11 : (((@Zlength Int) (next_done)) = ec)) (PreH12 : (((@Zlength Int) (degree_data)) = nv)) (PreH13 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH14 : (DegreePrefix nv edges i degree_data)) (PreH15 : forall (index : Int), (CurrentEdgeFresh edges index)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.seg to_p (0 : Int) ec to_done)
  ** (intArray.undef_seg to_p ec ((2 * nv) - 2))
  ** (intArray.seg next_p (0 : Int) ec next_done)
  ** (intArray.undef_seg next_p ec ((2 * nv) - 2))
  ** (intArray.full deg_p nv degree_data)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (degree_data : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (1 <= nv)) (PreH2 : (nv <= 100000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (Pre nv k edges)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (nv - 1))) (PreH8 : (ec = (2 * i))) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (to_done)) = ec)) (PreH11 : (((@Zlength Int) (next_done)) = ec)) (PreH12 : (((@Zlength Int) (degree_data)) = nv)) (PreH13 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH14 : (DegreePrefix nv edges i degree_data)) (PreH15 : forall (index : Int), (CurrentEdgeFresh edges index)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.seg to_p (0 : Int) ec to_done)
  ** (intArray.undef_seg to_p ec ((2 * nv) - 2))
  ** (intArray.seg next_p (0 : Int) ec next_done)
  ** (intArray.undef_seg next_p ec ((2 * nv) - 2))
  ** (intArray.full deg_p nv degree_data)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (degree_data : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (nv - 1))) (PreH9 : (ec = (2 * i))) (PreH10 : (((@Zlength Int) (head_data)) = nv)) (PreH11 : (((@Zlength Int) (to_done)) = ec)) (PreH12 : (((@Zlength Int) (next_done)) = ec)) (PreH13 : (((@Zlength Int) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH15 : (DegreePrefix nv edges i degree_data)) (PreH16 : forall (index : Int), (CurrentEdgeFresh edges index)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.full head_p nv ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)))
  ** (intArray.seg next_p (0 : Int) (ec + 1) (next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg next_p (ec + 1) ((2 * nv) - 2))
  ** (intArray.seg to_p (0 : Int) (ec + 1) (to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p (ec + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "v" ) )) # Int |-> ((Znth i ev_data (0 : Int))))
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "u" ) )) # Int |-> ((Znth i eu_data (0 : Int))))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full deg_p nv degree_data)
|--
  “ ((ec + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (ec + 1)) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (degree_data : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (nv - 1))) (PreH9 : (ec = (2 * i))) (PreH10 : (((@Zlength Int) (head_data)) = nv)) (PreH11 : (((@Zlength Int) (to_done)) = ec)) (PreH12 : (((@Zlength Int) (next_done)) = ec)) (PreH13 : (((@Zlength Int) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH15 : (DegreePrefix nv edges i degree_data)) (PreH16 : forall (index : Int), (CurrentEdgeFresh edges index)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.full head_p nv ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)))
  ** (intArray.seg next_p (0 : Int) (ec + 1) (next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg next_p (ec + 1) ((2 * nv) - 2))
  ** (intArray.seg to_p (0 : Int) (ec + 1) (to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p (ec + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "v" ) )) # Int |-> ((Znth i ev_data (0 : Int))))
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "u" ) )) # Int |-> ((Znth i eu_data (0 : Int))))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full deg_p nv degree_data)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (degree_data : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (nv - 1))) (PreH9 : (ec = (2 * i))) (PreH10 : (((@Zlength Int) (head_data)) = nv)) (PreH11 : (((@Zlength Int) (to_done)) = ec)) (PreH12 : (((@Zlength Int) (next_done)) = ec)) (PreH13 : (((@Zlength Int) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH15 : (DegreePrefix nv edges i degree_data)) (PreH16 : forall (index : Int), (CurrentEdgeFresh edges index)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.full head_p nv ((@replace_Znth Int) ((Znth i ev_data (0 : Int))) ((ec + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)))))
  ** (intArray.seg next_p (0 : Int) ((ec + 1) + 1) ((next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)) (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg next_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.seg to_p (0 : Int) ((ec + 1) + 1) ((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "v" ) )) # Int |-> ((Znth i ev_data (0 : Int))))
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "u" ) )) # Int |-> ((Znth i eu_data (0 : Int))))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ec" ) )) # Int |-> ((ec + 1)))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full deg_p nv degree_data)
|--
  “ (((ec + 1) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((ec + 1) + 1)) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (degree_data : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (nv - 1))) (PreH9 : (ec = (2 * i))) (PreH10 : (((@Zlength Int) (head_data)) = nv)) (PreH11 : (((@Zlength Int) (to_done)) = ec)) (PreH12 : (((@Zlength Int) (next_done)) = ec)) (PreH13 : (((@Zlength Int) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH15 : (DegreePrefix nv edges i degree_data)) (PreH16 : forall (index : Int), (CurrentEdgeFresh edges index)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.full head_p nv ((@replace_Znth Int) ((Znth i ev_data (0 : Int))) ((ec + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)))))
  ** (intArray.seg next_p (0 : Int) ((ec + 1) + 1) ((next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)) (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg next_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.seg to_p (0 : Int) ((ec + 1) + 1) ((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "v" ) )) # Int |-> ((Znth i ev_data (0 : Int))))
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "u" ) )) # Int |-> ((Znth i eu_data (0 : Int))))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ec" ) )) # Int |-> ((ec + 1)))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full deg_p nv degree_data)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (degree_data : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (nv - 1))) (PreH9 : (ec = (2 * i))) (PreH10 : (((@Zlength Int) (head_data)) = nv)) (PreH11 : (((@Zlength Int) (to_done)) = ec)) (PreH12 : (((@Zlength Int) (next_done)) = ec)) (PreH13 : (((@Zlength Int) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH15 : (DegreePrefix nv edges i degree_data)) (PreH16 : forall (index : Int), (CurrentEdgeFresh edges index)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.full deg_p nv degree_data)
  ** (intArray.full head_p nv ((@replace_Znth Int) ((Znth i ev_data (0 : Int))) ((ec + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)))))
  ** (intArray.seg next_p (0 : Int) ((ec + 1) + 1) ((next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)) (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg next_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.seg to_p (0 : Int) ((ec + 1) + 1) ((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "v" ) )) # Int |-> ((Znth i ev_data (0 : Int))))
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "u" ) )) # Int |-> ((Znth i eu_data (0 : Int))))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ec" ) )) # Int |-> (((ec + 1) + 1)))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
|--
  “ (((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1)) ”
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (degree_data : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (nv - 1))) (PreH9 : (ec = (2 * i))) (PreH10 : (((@Zlength Int) (head_data)) = nv)) (PreH11 : (((@Zlength Int) (to_done)) = ec)) (PreH12 : (((@Zlength Int) (next_done)) = ec)) (PreH13 : (((@Zlength Int) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH15 : (DegreePrefix nv edges i degree_data)) (PreH16 : forall (index : Int), (CurrentEdgeFresh edges index)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.full deg_p nv degree_data)
  ** (intArray.full head_p nv ((@replace_Znth Int) ((Znth i ev_data (0 : Int))) ((ec + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)))))
  ** (intArray.seg next_p (0 : Int) ((ec + 1) + 1) ((next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)) (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg next_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.seg to_p (0 : Int) ((ec + 1) + 1) ((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "v" ) )) # Int |-> ((Znth i ev_data (0 : Int))))
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "u" ) )) # Int |-> ((Znth i eu_data (0 : Int))))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ec" ) )) # Int |-> (((ec + 1) + 1)))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
|--
  “ (((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1)) ”
)

noncomputable def solver_safety_wit_22_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (degree_data : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (nv - 1))) (PreH9 : (ec = (2 * i))) (PreH10 : (((@Zlength Int) (head_data)) = nv)) (PreH11 : (((@Zlength Int) (to_done)) = ec)) (PreH12 : (((@Zlength Int) (next_done)) = ec)) (PreH13 : (((@Zlength Int) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH15 : (DegreePrefix nv edges i degree_data)) (PreH16 : forall (index : Int), (CurrentEdgeFresh edges index)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.full deg_p nv degree_data)
  ** (intArray.full head_p nv ((@replace_Znth Int) ((Znth i ev_data (0 : Int))) ((ec + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)))))
  ** (intArray.seg next_p (0 : Int) ((ec + 1) + 1) ((next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)) (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg next_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.seg to_p (0 : Int) ((ec + 1) + 1) ((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "v" ) )) # Int |-> ((Znth i ev_data (0 : Int))))
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "u" ) )) # Int |-> ((Znth i eu_data (0 : Int))))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ec" ) )) # Int |-> (((ec + 1) + 1)))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
|--
  “ (((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1) <= INT_MAX) ”

noncomputable def solver_safety_wit_22_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (degree_data : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (nv - 1))) (PreH9 : (ec = (2 * i))) (PreH10 : (((@Zlength Int) (head_data)) = nv)) (PreH11 : (((@Zlength Int) (to_done)) = ec)) (PreH12 : (((@Zlength Int) (next_done)) = ec)) (PreH13 : (((@Zlength Int) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH15 : (DegreePrefix nv edges i degree_data)) (PreH16 : forall (index : Int), (CurrentEdgeFresh edges index)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.full deg_p nv degree_data)
  ** (intArray.full head_p nv ((@replace_Znth Int) ((Znth i ev_data (0 : Int))) ((ec + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)))))
  ** (intArray.seg next_p (0 : Int) ((ec + 1) + 1) ((next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)) (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg next_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.seg to_p (0 : Int) ((ec + 1) + 1) ((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "v" ) )) # Int |-> ((Znth i ev_data (0 : Int))))
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "u" ) )) # Int |-> ((Znth i eu_data (0 : Int))))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ec" ) )) # Int |-> (((ec + 1) + 1)))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
|--
  “ ((INT_MIN) <= ((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1)) ”

noncomputable def solver_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (degree_data : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (nv - 1))) (PreH9 : (ec = (2 * i))) (PreH10 : (((@Zlength Int) (head_data)) = nv)) (PreH11 : (((@Zlength Int) (to_done)) = ec)) (PreH12 : (((@Zlength Int) (next_done)) = ec)) (PreH13 : (((@Zlength Int) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH15 : (DegreePrefix nv edges i degree_data)) (PreH16 : forall (index : Int), (CurrentEdgeFresh edges index)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.full deg_p nv degree_data)
  ** (intArray.full head_p nv ((@replace_Znth Int) ((Znth i ev_data (0 : Int))) ((ec + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)))))
  ** (intArray.seg next_p (0 : Int) ((ec + 1) + 1) ((next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)) (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg next_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.seg to_p (0 : Int) ((ec + 1) + 1) ((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "v" ) )) # Int |-> ((Znth i ev_data (0 : Int))))
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "u" ) )) # Int |-> ((Znth i eu_data (0 : Int))))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ec" ) )) # Int |-> (((ec + 1) + 1)))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (degree_data : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (nv - 1))) (PreH9 : (ec = (2 * i))) (PreH10 : (((@Zlength Int) (head_data)) = nv)) (PreH11 : (((@Zlength Int) (to_done)) = ec)) (PreH12 : (((@Zlength Int) (next_done)) = ec)) (PreH13 : (((@Zlength Int) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH15 : (DegreePrefix nv edges i degree_data)) (PreH16 : forall (index : Int), (CurrentEdgeFresh edges index)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.full deg_p nv ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1)) (degree_data)))
  ** (intArray.full head_p nv ((@replace_Znth Int) ((Znth i ev_data (0 : Int))) ((ec + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)))))
  ** (intArray.seg next_p (0 : Int) ((ec + 1) + 1) ((next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)) (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg next_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.seg to_p (0 : Int) ((ec + 1) + 1) ((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "v" ) )) # Int |-> ((Znth i ev_data (0 : Int))))
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "u" ) )) # Int |-> ((Znth i eu_data (0 : Int))))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ec" ) )) # Int |-> (((ec + 1) + 1)))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
|--
  “ (((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1)) (degree_data)) (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1)) (degree_data)) (0 : Int)) + 1)) ”
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (degree_data : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (nv - 1))) (PreH9 : (ec = (2 * i))) (PreH10 : (((@Zlength Int) (head_data)) = nv)) (PreH11 : (((@Zlength Int) (to_done)) = ec)) (PreH12 : (((@Zlength Int) (next_done)) = ec)) (PreH13 : (((@Zlength Int) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH15 : (DegreePrefix nv edges i degree_data)) (PreH16 : forall (index : Int), (CurrentEdgeFresh edges index)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.full deg_p nv ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1)) (degree_data)))
  ** (intArray.full head_p nv ((@replace_Znth Int) ((Znth i ev_data (0 : Int))) ((ec + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)))))
  ** (intArray.seg next_p (0 : Int) ((ec + 1) + 1) ((next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)) (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg next_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.seg to_p (0 : Int) ((ec + 1) + 1) ((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "v" ) )) # Int |-> ((Znth i ev_data (0 : Int))))
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "u" ) )) # Int |-> ((Znth i eu_data (0 : Int))))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ec" ) )) # Int |-> (((ec + 1) + 1)))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
|--
  “ (((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1)) (degree_data)) (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1)) (degree_data)) (0 : Int)) + 1)) ”
)

noncomputable def solver_safety_wit_24_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (degree_data : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (nv - 1))) (PreH9 : (ec = (2 * i))) (PreH10 : (((@Zlength Int) (head_data)) = nv)) (PreH11 : (((@Zlength Int) (to_done)) = ec)) (PreH12 : (((@Zlength Int) (next_done)) = ec)) (PreH13 : (((@Zlength Int) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH15 : (DegreePrefix nv edges i degree_data)) (PreH16 : forall (index : Int), (CurrentEdgeFresh edges index)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.full deg_p nv ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1)) (degree_data)))
  ** (intArray.full head_p nv ((@replace_Znth Int) ((Znth i ev_data (0 : Int))) ((ec + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)))))
  ** (intArray.seg next_p (0 : Int) ((ec + 1) + 1) ((next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)) (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg next_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.seg to_p (0 : Int) ((ec + 1) + 1) ((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "v" ) )) # Int |-> ((Znth i ev_data (0 : Int))))
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "u" ) )) # Int |-> ((Znth i eu_data (0 : Int))))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ec" ) )) # Int |-> (((ec + 1) + 1)))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
|--
  “ (((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1)) (degree_data)) (0 : Int)) + 1) <= INT_MAX) ”

noncomputable def solver_safety_wit_24_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (degree_data : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (nv - 1))) (PreH9 : (ec = (2 * i))) (PreH10 : (((@Zlength Int) (head_data)) = nv)) (PreH11 : (((@Zlength Int) (to_done)) = ec)) (PreH12 : (((@Zlength Int) (next_done)) = ec)) (PreH13 : (((@Zlength Int) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH15 : (DegreePrefix nv edges i degree_data)) (PreH16 : forall (index : Int), (CurrentEdgeFresh edges index)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.full deg_p nv ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1)) (degree_data)))
  ** (intArray.full head_p nv ((@replace_Znth Int) ((Znth i ev_data (0 : Int))) ((ec + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)))))
  ** (intArray.seg next_p (0 : Int) ((ec + 1) + 1) ((next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)) (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg next_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.seg to_p (0 : Int) ((ec + 1) + 1) ((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "v" ) )) # Int |-> ((Znth i ev_data (0 : Int))))
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "u" ) )) # Int |-> ((Znth i eu_data (0 : Int))))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ec" ) )) # Int |-> (((ec + 1) + 1)))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
|--
  “ ((INT_MIN) <= ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1)) (degree_data)) (0 : Int)) + 1)) ”

noncomputable def solver_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (degree_data : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (nv - 1))) (PreH9 : (ec = (2 * i))) (PreH10 : (((@Zlength Int) (head_data)) = nv)) (PreH11 : (((@Zlength Int) (to_done)) = ec)) (PreH12 : (((@Zlength Int) (next_done)) = ec)) (PreH13 : (((@Zlength Int) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH15 : (DegreePrefix nv edges i degree_data)) (PreH16 : forall (index : Int), (CurrentEdgeFresh edges index)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.full deg_p nv ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1)) (degree_data)))
  ** (intArray.full head_p nv ((@replace_Znth Int) ((Znth i ev_data (0 : Int))) ((ec + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)))))
  ** (intArray.seg next_p (0 : Int) ((ec + 1) + 1) ((next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)) (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg next_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.seg to_p (0 : Int) ((ec + 1) + 1) ((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "v" ) )) # Int |-> ((Znth i ev_data (0 : Int))))
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "u" ) )) # Int |-> ((Znth i eu_data (0 : Int))))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ec" ) )) # Int |-> (((ec + 1) + 1)))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (degree_data : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (nv - 1))) (PreH9 : (ec = (2 * i))) (PreH10 : (((@Zlength Int) (head_data)) = nv)) (PreH11 : (((@Zlength Int) (to_done)) = ec)) (PreH12 : (((@Zlength Int) (next_done)) = ec)) (PreH13 : (((@Zlength Int) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH15 : (DegreePrefix nv edges i degree_data)) (PreH16 : forall (index : Int), (CurrentEdgeFresh edges index)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.full deg_p nv ((@replace_Znth Int) ((Znth i ev_data (0 : Int))) (((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1)) (degree_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1)) (degree_data)))))
  ** (intArray.full head_p nv ((@replace_Znth Int) ((Znth i ev_data (0 : Int))) ((ec + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)))))
  ** (intArray.seg next_p (0 : Int) ((ec + 1) + 1) ((next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)) (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg next_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.seg to_p (0 : Int) ((ec + 1) + 1) ((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ec" ) )) # Int |-> (((ec + 1) + 1)))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (degree_data : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (nv - 1))) (PreH9 : (ec = (2 * i))) (PreH10 : (((@Zlength Int) (head_data)) = nv)) (PreH11 : (((@Zlength Int) (to_done)) = ec)) (PreH12 : (((@Zlength Int) (next_done)) = ec)) (PreH13 : (((@Zlength Int) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH15 : (DegreePrefix nv edges i degree_data)) (PreH16 : forall (index : Int), (CurrentEdgeFresh edges index)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.full deg_p nv ((@replace_Znth Int) ((Znth i ev_data (0 : Int))) (((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1)) (degree_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1)) (degree_data)))))
  ** (intArray.full head_p nv ((@replace_Znth Int) ((Znth i ev_data (0 : Int))) ((ec + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)))))
  ** (intArray.seg next_p (0 : Int) ((ec + 1) + 1) ((next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)) (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg next_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.seg to_p (0 : Int) ((ec + 1) + 1) ((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ec" ) )) # Int |-> (((ec + 1) + 1)))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (ec : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ec = ((2 * nv) - 2))) (PreH4 : (1 <= nv)) (PreH5 : (nv <= 100000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 1000000000)) (PreH8 : (Pre nv k edges)) (PreH9 : (GraphPre nv edges)) (PreH10 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH11 : (DegreePrefix nv edges (nv - 1) degree_data)) ,
  ((( &( "ok" ) )) # Int |->_)
  ** (intArray.full_shape retval_2 nv)
  ** ((( &( "d" ) )) # Ptr |-> (retval_2))
  ** (intArray.full_shape retval nv)
  ** ((( &( "p" ) )) # Ptr |-> (retval))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (ec : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ec = ((2 * nv) - 2))) (PreH4 : (1 <= nv)) (PreH5 : (nv <= 100000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 1000000000)) (PreH8 : (Pre nv k edges)) (PreH9 : (GraphPre nv edges)) (PreH10 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH11 : (DegreePrefix nv edges (nv - 1) degree_data)) ,
  ((( &( "a" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |-> (1))
  ** (intArray.full_shape retval_2 nv)
  ** ((( &( "d" ) )) # Ptr |-> (retval_2))
  ** (intArray.full_shape retval nv)
  ** ((( &( "p" ) )) # Ptr |-> (retval))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ok : Int) (ec : Int) (p : Int) (d : Int) ,
forall (PreH1 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH2 : (BFSResult nv edges a second_parent second_dist b)) (PreH3 : ((0 : Int) <= a)) (PreH4 : (a < nv)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b < nv)) (PreH7 : (ok = 1)) (PreH8 : (ec = ((2 * nv) - 2))) (PreH9 : (1 <= nv)) (PreH10 : (nv <= 100000)) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (GraphPre nv edges)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (DegreePrefix nv edges (nv - 1) degree_data)) ,
  (intArray.full d nv second_dist)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p nv second_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
|--
  “ ((2 * k) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (2 * k)) ”

noncomputable def solver_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ok : Int) (ec : Int) (p : Int) (d : Int) ,
forall (PreH1 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH2 : (BFSResult nv edges a second_parent second_dist b)) (PreH3 : ((0 : Int) <= a)) (PreH4 : (a < nv)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b < nv)) (PreH7 : (ok = 1)) (PreH8 : (ec = ((2 * nv) - 2))) (PreH9 : (1 <= nv)) (PreH10 : (nv <= 100000)) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (GraphPre nv edges)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (DegreePrefix nv edges (nv - 1) degree_data)) ,
  (intArray.full d nv second_dist)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p nv second_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ok : Int) (ec : Int) (p : Int) (d : Int) ,
forall (PreH1 : ((Znth b second_dist (0 : Int)) ≠ (2 * k))) (PreH2 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH3 : (BFSResult nv edges a second_parent second_dist b)) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a < nv)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b < nv)) (PreH8 : (ok = 1)) (PreH9 : (ec = ((2 * nv) - 2))) (PreH10 : (1 <= nv)) (PreH11 : (nv <= 100000)) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (GraphPre nv edges)) (PreH15 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH16 : (DegreePrefix nv edges (nv - 1) degree_data)) ,
  (intArray.full d nv second_dist)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p nv second_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ok : Int) (ec : Int) (p : Int) (d : Int) ,
forall (PreH1 : ((Znth b second_dist (0 : Int)) ≠ (2 * k))) (PreH2 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH3 : (BFSResult nv edges a second_parent second_dist b)) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a < nv)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b < nv)) (PreH8 : (ok = 1)) (PreH9 : (ec = ((2 * nv) - 2))) (PreH10 : (1 <= nv)) (PreH11 : (nv <= 100000)) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (GraphPre nv edges)) (PreH15 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH16 : (DegreePrefix nv edges (nv - 1) degree_data)) ,
  ((( &( "i" ) )) # Int64 |->_)
  ** ((( &( "center" ) )) # Int |-> (b))
  ** (intArray.full d nv second_dist)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ok" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p nv second_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ok : Int) (ec : Int) (p : Int) (d : Int) ,
forall (PreH1 : ((Znth b second_dist (0 : Int)) = (2 * k))) (PreH2 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH3 : (BFSResult nv edges a second_parent second_dist b)) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a < nv)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b < nv)) (PreH8 : (ok = 1)) (PreH9 : (ec = ((2 * nv) - 2))) (PreH10 : (1 <= nv)) (PreH11 : (nv <= 100000)) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (GraphPre nv edges)) (PreH15 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH16 : (DegreePrefix nv edges (nv - 1) degree_data)) ,
  ((( &( "i" ) )) # Int64 |->_)
  ** ((( &( "center" ) )) # Int |-> (b))
  ** (intArray.full d nv second_dist)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p nv second_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (ok : Int) (i : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (ok ≠ (0 : Int))) (PreH3 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH4 : (BFSResult nv edges a second_parent second_dist b)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH8 : (ec = ((2 * nv) - 2))) (PreH9 : (1 <= nv)) (PreH10 : (nv <= 100000)) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (DiameterDecision k second_dist b ok)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= k)) (PreH16 : ((0 : Int) <= center)) (PreH17 : (center < nv)) (PreH18 : (AncestorAfter second_parent b i center)) ,
  (intArray.full p nv second_parent)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "i" ) )) # Int64 |-> (i))
  ** ((( &( "center" ) )) # Int |-> ((Znth center second_parent (0 : Int))))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** (intArray.full d nv second_dist)
|--
  “ ((i + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (i + 1)) ”

noncomputable def solver_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (ok : Int) (i : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (ok ≠ (0 : Int))) (PreH3 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH4 : (BFSResult nv edges a second_parent second_dist b)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH8 : (ec = ((2 * nv) - 2))) (PreH9 : (1 <= nv)) (PreH10 : (nv <= 100000)) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (DiameterDecision k second_dist b ok)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= k)) (PreH16 : ((0 : Int) <= center)) (PreH17 : (center < nv)) (PreH18 : (AncestorAfter second_parent b i center)) ,
  (intArray.full p nv second_parent)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "i" ) )) # Int64 |-> (i))
  ** ((( &( "center" ) )) # Int |-> ((Znth center second_parent (0 : Int))))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** (intArray.full d nv second_dist)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (ok : Int) (i : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : (i >= k)) (PreH2 : (ok ≠ (0 : Int))) (PreH3 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH4 : (BFSResult nv edges a second_parent second_dist b)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH8 : (ec = ((2 * nv) - 2))) (PreH9 : (1 <= nv)) (PreH10 : (nv <= 100000)) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (DiameterDecision k second_dist b ok)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= k)) (PreH16 : ((0 : Int) <= center)) (PreH17 : (center < nv)) (PreH18 : (AncestorAfter second_parent b i center)) (PreH19 : (ok = (0 : Int))) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p nv second_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** (intArray.full d nv second_dist)
|--
  “ False ”

noncomputable def solver_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (ok : Int) (i : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : (ok = (0 : Int))) (PreH2 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH3 : (BFSResult nv edges a second_parent second_dist b)) (PreH4 : (GraphPre nv edges)) (PreH5 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH6 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH7 : (ec = ((2 * nv) - 2))) (PreH8 : (1 <= nv)) (PreH9 : (nv <= 100000)) (PreH10 : (1 <= k)) (PreH11 : (k <= 1000000000)) (PreH12 : (DiameterDecision k second_dist b ok)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= k)) (PreH15 : ((0 : Int) <= center)) (PreH16 : (center < nv)) (PreH17 : (AncestorAfter second_parent b i center)) (PreH18 : (ok ≠ (0 : Int))) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p nv second_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** (intArray.full d nv second_dist)
|--
  “ False ”

noncomputable def solver_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ok : Int) (ec : Int) (center : Int) (p : Int) (d : Int) (retval : Int) (parent_data : (List Int)) (dist_data : (List Int)) ,
forall (PreH1 : (BFSResult nv edges center parent_data dist_data retval)) (PreH2 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH3 : (BFSResult nv edges a second_parent second_dist b)) (PreH4 : (GraphPre nv edges)) (PreH5 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH6 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH7 : (ok = 1)) (PreH8 : (1 <= nv)) (PreH9 : (nv <= 100000)) (PreH10 : (1 <= k)) (PreH11 : (k <= 1000000000)) (PreH12 : (ec = ((2 * nv) - 2))) (PreH13 : ((0 : Int) <= center)) (PreH14 : (center < nv)) (PreH15 : (AncestorAfter second_parent b k center)) (PreH16 : ((Znth b second_dist (0 : Int)) = (2 * k))) ,
  ((( &( "v" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full p nv parent_data)
  ** (intArray.full d nv dist_data)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full deg_p nv degree_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "d" ) )) # Ptr |-> (d))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (ok : Int) (i : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : (ok = (0 : Int))) (PreH2 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH3 : (BFSResult nv edges a second_parent second_dist b)) (PreH4 : (GraphPre nv edges)) (PreH5 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH6 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH7 : (ec = ((2 * nv) - 2))) (PreH8 : (1 <= nv)) (PreH9 : (nv <= 100000)) (PreH10 : (1 <= k)) (PreH11 : (k <= 1000000000)) (PreH12 : (DiameterDecision k second_dist b ok)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= k)) (PreH15 : ((0 : Int) <= center)) (PreH16 : (center < nv)) (PreH17 : (AncestorAfter second_parent b i center)) (PreH18 : (ok = (0 : Int))) ,
  ((( &( "v" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p nv second_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** (intArray.full d nv second_dist)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_41 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : ((Znth v center_dist (0 : Int)) = k)) (PreH2 : ((Znth v center_dist (0 : Int)) <= k)) (PreH3 : (v < nv)) (PreH4 : (ok ≠ (0 : Int))) (PreH5 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH6 : (BFSResult nv edges a second_parent second_dist b)) (PreH7 : (GraphPre nv edges)) (PreH8 : (1 <= k)) (PreH9 : (k <= 1000000000)) (PreH10 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH11 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH12 : (ec = ((2 * nv) - 2))) (PreH13 : ((0 : Int) <= v)) (PreH14 : (v <= nv)) (PreH15 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  (intArray.full deg_p nv degree_data)
  ** (intArray.full d nv center_dist)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p nv center_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_42 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : ((Znth v center_dist (0 : Int)) >= k)) (PreH2 : ((Znth v center_dist (0 : Int)) ≠ k)) (PreH3 : ((Znth v center_dist (0 : Int)) <= k)) (PreH4 : (v < nv)) (PreH5 : (ok ≠ (0 : Int))) (PreH6 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH7 : (BFSResult nv edges a second_parent second_dist b)) (PreH8 : (GraphPre nv edges)) (PreH9 : (1 <= k)) (PreH10 : (k <= 1000000000)) (PreH11 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH12 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH13 : (ec = ((2 * nv) - 2))) (PreH14 : ((0 : Int) <= v)) (PreH15 : (v <= nv)) (PreH16 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  (intArray.full d nv center_dist)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p nv center_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
|--
  “ False ”

noncomputable def solver_safety_wit_43 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : ((Znth v center_dist (0 : Int)) < k)) (PreH2 : ((Znth v degree_data (0 : Int)) = 1)) (PreH3 : ((Znth v center_dist (0 : Int)) = k)) (PreH4 : ((Znth v center_dist (0 : Int)) <= k)) (PreH5 : (v < nv)) (PreH6 : (ok ≠ (0 : Int))) (PreH7 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH8 : (BFSResult nv edges a second_parent second_dist b)) (PreH9 : (GraphPre nv edges)) (PreH10 : (1 <= k)) (PreH11 : (k <= 1000000000)) (PreH12 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH13 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH14 : (ec = ((2 * nv) - 2))) (PreH15 : ((0 : Int) <= v)) (PreH16 : (v <= nv)) (PreH17 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  (intArray.full d nv center_dist)
  ** (intArray.full deg_p nv degree_data)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p nv center_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
|--
  “ False ”

noncomputable def solver_safety_wit_44 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : (v = center)) (PreH2 : ((Znth v center_dist (0 : Int)) < k)) (PreH3 : ((Znth v center_dist (0 : Int)) ≠ k)) (PreH4 : ((Znth v center_dist (0 : Int)) <= k)) (PreH5 : (v < nv)) (PreH6 : (ok ≠ (0 : Int))) (PreH7 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH8 : (BFSResult nv edges a second_parent second_dist b)) (PreH9 : (GraphPre nv edges)) (PreH10 : (1 <= k)) (PreH11 : (k <= 1000000000)) (PreH12 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH13 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH14 : (ec = ((2 * nv) - 2))) (PreH15 : ((0 : Int) <= v)) (PreH16 : (v <= nv)) (PreH17 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  (intArray.full deg_p nv degree_data)
  ** (intArray.full d nv center_dist)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p nv center_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
|--
  “ (3 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 3) ”

noncomputable def solver_safety_wit_45 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : (v ≠ center)) (PreH2 : ((Znth v degree_data (0 : Int)) >= 3)) (PreH3 : (v = center)) (PreH4 : ((Znth v center_dist (0 : Int)) < k)) (PreH5 : ((Znth v center_dist (0 : Int)) ≠ k)) (PreH6 : ((Znth v center_dist (0 : Int)) <= k)) (PreH7 : (v < nv)) (PreH8 : (ok ≠ (0 : Int))) (PreH9 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH10 : (BFSResult nv edges a second_parent second_dist b)) (PreH11 : (GraphPre nv edges)) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH16 : (ec = ((2 * nv) - 2))) (PreH17 : ((0 : Int) <= v)) (PreH18 : (v <= nv)) (PreH19 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  (intArray.full deg_p nv degree_data)
  ** (intArray.full d nv center_dist)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p nv center_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
|--
  “ False ”

noncomputable def solver_safety_wit_46 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : (v = center)) (PreH2 : (v ≠ center)) (PreH3 : ((Znth v center_dist (0 : Int)) < k)) (PreH4 : ((Znth v center_dist (0 : Int)) ≠ k)) (PreH5 : ((Znth v center_dist (0 : Int)) <= k)) (PreH6 : (v < nv)) (PreH7 : (ok ≠ (0 : Int))) (PreH8 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH9 : (BFSResult nv edges a second_parent second_dist b)) (PreH10 : (GraphPre nv edges)) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH14 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH15 : (ec = ((2 * nv) - 2))) (PreH16 : ((0 : Int) <= v)) (PreH17 : (v <= nv)) (PreH18 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  (intArray.full d nv center_dist)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p nv center_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
|--
  “ False ”

noncomputable def solver_safety_wit_47 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : (v ≠ center)) (PreH2 : (v ≠ center)) (PreH3 : ((Znth v center_dist (0 : Int)) < k)) (PreH4 : ((Znth v center_dist (0 : Int)) ≠ k)) (PreH5 : ((Znth v center_dist (0 : Int)) <= k)) (PreH6 : (v < nv)) (PreH7 : (ok ≠ (0 : Int))) (PreH8 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH9 : (BFSResult nv edges a second_parent second_dist b)) (PreH10 : (GraphPre nv edges)) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH14 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH15 : (ec = ((2 * nv) - 2))) (PreH16 : ((0 : Int) <= v)) (PreH17 : (v <= nv)) (PreH18 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  (intArray.full deg_p nv degree_data)
  ** (intArray.full d nv center_dist)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p nv center_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
|--
  “ (4 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 4) ”

noncomputable def solver_safety_wit_48 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : ((Znth v degree_data (0 : Int)) ≠ 1)) (PreH2 : ((Znth v center_dist (0 : Int)) = k)) (PreH3 : ((Znth v center_dist (0 : Int)) <= k)) (PreH4 : (v < nv)) (PreH5 : (ok ≠ (0 : Int))) (PreH6 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH7 : (BFSResult nv edges a second_parent second_dist b)) (PreH8 : (GraphPre nv edges)) (PreH9 : (1 <= k)) (PreH10 : (k <= 1000000000)) (PreH11 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH12 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH13 : (ec = ((2 * nv) - 2))) (PreH14 : ((0 : Int) <= v)) (PreH15 : (v <= nv)) (PreH16 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  (intArray.full deg_p nv degree_data)
  ** (intArray.full d nv center_dist)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p nv center_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_49 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : ((Znth v center_dist (0 : Int)) > k)) (PreH2 : (v < nv)) (PreH3 : (ok ≠ (0 : Int))) (PreH4 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH5 : (BFSResult nv edges a second_parent second_dist b)) (PreH6 : (GraphPre nv edges)) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH10 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH11 : (ec = ((2 * nv) - 2))) (PreH12 : ((0 : Int) <= v)) (PreH13 : (v <= nv)) (PreH14 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  (intArray.full d nv center_dist)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p nv center_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_50 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : ((Znth v degree_data (0 : Int)) < 3)) (PreH2 : (v = center)) (PreH3 : ((Znth v center_dist (0 : Int)) < k)) (PreH4 : ((Znth v center_dist (0 : Int)) ≠ k)) (PreH5 : ((Znth v center_dist (0 : Int)) <= k)) (PreH6 : (v < nv)) (PreH7 : (ok ≠ (0 : Int))) (PreH8 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH9 : (BFSResult nv edges a second_parent second_dist b)) (PreH10 : (GraphPre nv edges)) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH14 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH15 : (ec = ((2 * nv) - 2))) (PreH16 : ((0 : Int) <= v)) (PreH17 : (v <= nv)) (PreH18 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  (intArray.full deg_p nv degree_data)
  ** (intArray.full d nv center_dist)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p nv center_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_51 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : ((Znth v degree_data (0 : Int)) < 4)) (PreH2 : (v ≠ center)) (PreH3 : (v ≠ center)) (PreH4 : ((Znth v center_dist (0 : Int)) < k)) (PreH5 : ((Znth v center_dist (0 : Int)) ≠ k)) (PreH6 : ((Znth v center_dist (0 : Int)) <= k)) (PreH7 : (v < nv)) (PreH8 : (ok ≠ (0 : Int))) (PreH9 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH10 : (BFSResult nv edges a second_parent second_dist b)) (PreH11 : (GraphPre nv edges)) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH16 : (ec = ((2 * nv) - 2))) (PreH17 : ((0 : Int) <= v)) (PreH18 : (v <= nv)) (PreH19 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  (intArray.full deg_p nv degree_data)
  ** (intArray.full d nv center_dist)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p nv center_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_52 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : ((Znth v degree_data (0 : Int)) ≠ 1)) (PreH2 : ((Znth v center_dist (0 : Int)) = k)) (PreH3 : ((Znth v center_dist (0 : Int)) <= k)) (PreH4 : (v < nv)) (PreH5 : (ok ≠ (0 : Int))) (PreH6 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH7 : (BFSResult nv edges a second_parent second_dist b)) (PreH8 : (GraphPre nv edges)) (PreH9 : (1 <= k)) (PreH10 : (k <= 1000000000)) (PreH11 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH12 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH13 : (ec = ((2 * nv) - 2))) (PreH14 : ((0 : Int) <= v)) (PreH15 : (v <= nv)) (PreH16 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  (intArray.full deg_p nv degree_data)
  ** (intArray.full d nv center_dist)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "ok" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p nv center_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
|--
  “ ((v + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (v + 1)) ”

noncomputable def solver_safety_wit_53 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : ((Znth v degree_data (0 : Int)) ≠ 1)) (PreH2 : ((Znth v center_dist (0 : Int)) = k)) (PreH3 : ((Znth v center_dist (0 : Int)) <= k)) (PreH4 : (v < nv)) (PreH5 : (ok ≠ (0 : Int))) (PreH6 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH7 : (BFSResult nv edges a second_parent second_dist b)) (PreH8 : (GraphPre nv edges)) (PreH9 : (1 <= k)) (PreH10 : (k <= 1000000000)) (PreH11 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH12 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH13 : (ec = ((2 * nv) - 2))) (PreH14 : ((0 : Int) <= v)) (PreH15 : (v <= nv)) (PreH16 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  (intArray.full deg_p nv degree_data)
  ** (intArray.full d nv center_dist)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "ok" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p nv center_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_54 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : ((Znth v center_dist (0 : Int)) > k)) (PreH2 : (v < nv)) (PreH3 : (ok ≠ (0 : Int))) (PreH4 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH5 : (BFSResult nv edges a second_parent second_dist b)) (PreH6 : (GraphPre nv edges)) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH10 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH11 : (ec = ((2 * nv) - 2))) (PreH12 : ((0 : Int) <= v)) (PreH13 : (v <= nv)) (PreH14 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  (intArray.full d nv center_dist)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "ok" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p nv center_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
|--
  “ ((v + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (v + 1)) ”

noncomputable def solver_safety_wit_55 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : ((Znth v center_dist (0 : Int)) > k)) (PreH2 : (v < nv)) (PreH3 : (ok ≠ (0 : Int))) (PreH4 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH5 : (BFSResult nv edges a second_parent second_dist b)) (PreH6 : (GraphPre nv edges)) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH10 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH11 : (ec = ((2 * nv) - 2))) (PreH12 : ((0 : Int) <= v)) (PreH13 : (v <= nv)) (PreH14 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  (intArray.full d nv center_dist)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "ok" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p nv center_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_56 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : ((Znth v degree_data (0 : Int)) < 3)) (PreH2 : (v = center)) (PreH3 : ((Znth v center_dist (0 : Int)) < k)) (PreH4 : ((Znth v center_dist (0 : Int)) ≠ k)) (PreH5 : ((Znth v center_dist (0 : Int)) <= k)) (PreH6 : (v < nv)) (PreH7 : (ok ≠ (0 : Int))) (PreH8 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH9 : (BFSResult nv edges a second_parent second_dist b)) (PreH10 : (GraphPre nv edges)) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH14 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH15 : (ec = ((2 * nv) - 2))) (PreH16 : ((0 : Int) <= v)) (PreH17 : (v <= nv)) (PreH18 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  (intArray.full deg_p nv degree_data)
  ** (intArray.full d nv center_dist)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "ok" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p nv center_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
|--
  “ ((v + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (v + 1)) ”

noncomputable def solver_safety_wit_57 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : ((Znth v degree_data (0 : Int)) < 3)) (PreH2 : (v = center)) (PreH3 : ((Znth v center_dist (0 : Int)) < k)) (PreH4 : ((Znth v center_dist (0 : Int)) ≠ k)) (PreH5 : ((Znth v center_dist (0 : Int)) <= k)) (PreH6 : (v < nv)) (PreH7 : (ok ≠ (0 : Int))) (PreH8 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH9 : (BFSResult nv edges a second_parent second_dist b)) (PreH10 : (GraphPre nv edges)) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH14 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH15 : (ec = ((2 * nv) - 2))) (PreH16 : ((0 : Int) <= v)) (PreH17 : (v <= nv)) (PreH18 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  (intArray.full deg_p nv degree_data)
  ** (intArray.full d nv center_dist)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "ok" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p nv center_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_58 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : ((Znth v degree_data (0 : Int)) < 4)) (PreH2 : (v ≠ center)) (PreH3 : (v ≠ center)) (PreH4 : ((Znth v center_dist (0 : Int)) < k)) (PreH5 : ((Znth v center_dist (0 : Int)) ≠ k)) (PreH6 : ((Znth v center_dist (0 : Int)) <= k)) (PreH7 : (v < nv)) (PreH8 : (ok ≠ (0 : Int))) (PreH9 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH10 : (BFSResult nv edges a second_parent second_dist b)) (PreH11 : (GraphPre nv edges)) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH16 : (ec = ((2 * nv) - 2))) (PreH17 : ((0 : Int) <= v)) (PreH18 : (v <= nv)) (PreH19 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  (intArray.full deg_p nv degree_data)
  ** (intArray.full d nv center_dist)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "ok" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p nv center_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
|--
  “ ((v + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (v + 1)) ”

noncomputable def solver_safety_wit_59 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : ((Znth v degree_data (0 : Int)) < 4)) (PreH2 : (v ≠ center)) (PreH3 : (v ≠ center)) (PreH4 : ((Znth v center_dist (0 : Int)) < k)) (PreH5 : ((Znth v center_dist (0 : Int)) ≠ k)) (PreH6 : ((Znth v center_dist (0 : Int)) <= k)) (PreH7 : (v < nv)) (PreH8 : (ok ≠ (0 : Int))) (PreH9 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH10 : (BFSResult nv edges a second_parent second_dist b)) (PreH11 : (GraphPre nv edges)) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH16 : (ec = ((2 * nv) - 2))) (PreH17 : ((0 : Int) <= v)) (PreH18 : (v <= nv)) (PreH19 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  (intArray.full deg_p nv degree_data)
  ** (intArray.full d nv center_dist)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "ok" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p nv center_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_60 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : ((Znth v degree_data (0 : Int)) >= 4)) (PreH2 : (v ≠ center)) (PreH3 : (v ≠ center)) (PreH4 : ((Znth v center_dist (0 : Int)) < k)) (PreH5 : ((Znth v center_dist (0 : Int)) ≠ k)) (PreH6 : ((Znth v center_dist (0 : Int)) <= k)) (PreH7 : (v < nv)) (PreH8 : (ok ≠ (0 : Int))) (PreH9 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH10 : (BFSResult nv edges a second_parent second_dist b)) (PreH11 : (GraphPre nv edges)) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH16 : (ec = ((2 * nv) - 2))) (PreH17 : ((0 : Int) <= v)) (PreH18 : (v <= nv)) (PreH19 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  (intArray.full deg_p nv degree_data)
  ** (intArray.full d nv center_dist)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p nv center_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
|--
  “ ((v + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (v + 1)) ”

noncomputable def solver_safety_wit_61 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : ((Znth v degree_data (0 : Int)) >= 4)) (PreH2 : (v ≠ center)) (PreH3 : (v ≠ center)) (PreH4 : ((Znth v center_dist (0 : Int)) < k)) (PreH5 : ((Znth v center_dist (0 : Int)) ≠ k)) (PreH6 : ((Znth v center_dist (0 : Int)) <= k)) (PreH7 : (v < nv)) (PreH8 : (ok ≠ (0 : Int))) (PreH9 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH10 : (BFSResult nv edges a second_parent second_dist b)) (PreH11 : (GraphPre nv edges)) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH16 : (ec = ((2 * nv) - 2))) (PreH17 : ((0 : Int) <= v)) (PreH18 : (v <= nv)) (PreH19 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  (intArray.full deg_p nv degree_data)
  ** (intArray.full d nv center_dist)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p nv center_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_62 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : (v = center)) (PreH2 : ((Znth v degree_data (0 : Int)) >= 3)) (PreH3 : (v = center)) (PreH4 : ((Znth v center_dist (0 : Int)) < k)) (PreH5 : ((Znth v center_dist (0 : Int)) ≠ k)) (PreH6 : ((Znth v center_dist (0 : Int)) <= k)) (PreH7 : (v < nv)) (PreH8 : (ok ≠ (0 : Int))) (PreH9 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH10 : (BFSResult nv edges a second_parent second_dist b)) (PreH11 : (GraphPre nv edges)) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH16 : (ec = ((2 * nv) - 2))) (PreH17 : ((0 : Int) <= v)) (PreH18 : (v <= nv)) (PreH19 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  (intArray.full deg_p nv degree_data)
  ** (intArray.full d nv center_dist)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p nv center_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
|--
  “ ((v + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (v + 1)) ”

noncomputable def solver_safety_wit_63 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : (v = center)) (PreH2 : ((Znth v degree_data (0 : Int)) >= 3)) (PreH3 : (v = center)) (PreH4 : ((Znth v center_dist (0 : Int)) < k)) (PreH5 : ((Znth v center_dist (0 : Int)) ≠ k)) (PreH6 : ((Znth v center_dist (0 : Int)) <= k)) (PreH7 : (v < nv)) (PreH8 : (ok ≠ (0 : Int))) (PreH9 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH10 : (BFSResult nv edges a second_parent second_dist b)) (PreH11 : (GraphPre nv edges)) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH16 : (ec = ((2 * nv) - 2))) (PreH17 : ((0 : Int) <= v)) (PreH18 : (v <= nv)) (PreH19 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  (intArray.full deg_p nv degree_data)
  ** (intArray.full d nv center_dist)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p nv center_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_64 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : ((Znth v center_dist (0 : Int)) >= k)) (PreH2 : ((Znth v degree_data (0 : Int)) = 1)) (PreH3 : ((Znth v center_dist (0 : Int)) = k)) (PreH4 : ((Znth v center_dist (0 : Int)) <= k)) (PreH5 : (v < nv)) (PreH6 : (ok ≠ (0 : Int))) (PreH7 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH8 : (BFSResult nv edges a second_parent second_dist b)) (PreH9 : (GraphPre nv edges)) (PreH10 : (1 <= k)) (PreH11 : (k <= 1000000000)) (PreH12 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH13 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH14 : (ec = ((2 * nv) - 2))) (PreH15 : ((0 : Int) <= v)) (PreH16 : (v <= nv)) (PreH17 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  (intArray.full d nv center_dist)
  ** (intArray.full deg_p nv degree_data)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p nv center_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
|--
  “ ((v + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (v + 1)) ”

noncomputable def solver_safety_wit_65 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : ((Znth v center_dist (0 : Int)) >= k)) (PreH2 : ((Znth v degree_data (0 : Int)) = 1)) (PreH3 : ((Znth v center_dist (0 : Int)) = k)) (PreH4 : ((Znth v center_dist (0 : Int)) <= k)) (PreH5 : (v < nv)) (PreH6 : (ok ≠ (0 : Int))) (PreH7 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH8 : (BFSResult nv edges a second_parent second_dist b)) (PreH9 : (GraphPre nv edges)) (PreH10 : (1 <= k)) (PreH11 : (k <= 1000000000)) (PreH12 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH13 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH14 : (ec = ((2 * nv) - 2))) (PreH15 : ((0 : Int) <= v)) (PreH16 : (v <= nv)) (PreH17 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  (intArray.full d nv center_dist)
  ** (intArray.full deg_p nv degree_data)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p nv center_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (nn : Int) (k : Int) (eu : Int) (ev : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval_4 ≠ (0 : Int))) (PreH2 : (retval_3 ≠ (0 : Int))) (PreH3 : (retval_2 ≠ (0 : Int))) (PreH4 : (retval ≠ (0 : Int))) (PreH5 : (1 <= nv)) (PreH6 : (nv <= 100000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (((@Zlength (Int × Int)) (edges)) = (nv - 1))) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> ((((1 <= ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i edges __default))) <= nv)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i edges __default))) <= nv)))) (PreH11 : (Pre nv k edges)) (PreH12 : (nn = nv)) (PreH13 : (((@Zlength Int) (eu_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH14 : (((@Zlength Int) (ev_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH15 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth i edges __default))) - 1)) ∧ ((Znth i ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth i edges __default))) - 1))))) ,
  (intArray.undef_full retval_4 ((2 * nv) - 2))
  ** (intArray.undef_full retval_3 ((2 * nv) - 2))
  ** (intArray.full retval_2 nv ((@repeat_Z Int) ((0 : Int)) (nv)))
  ** (intArray.undef_full retval nv)
  ** ((( &( "nn" ) )) # Int |-> (nn))
  ** (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "head" ) )) # Ptr |-> (retval))
  ** ((( &( "to" ) )) # Ptr |-> (retval_3))
  ** ((( &( "nxt" ) )) # Ptr |-> (retval_4))
  ** ((( &( "deg" ) )) # Ptr |-> (retval_2))
|--
  EX head_p : Int, EX to_p : Int, EX next_p : Int, EX deg_p : Int, EX head_init : (List Int),
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre nv k edges) ” &&
  “ (GraphPre nv edges) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= nv) ” &&
  “ (((@Zlength Int) (head_init)) = (0 : Int)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (0 : Int))) -> ((Znth q head_init (0 : Int)) = (-1))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1)))) ”
  &&  ((( &( "nn" ) )) # Int |-> (nv))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.seg head_p (0 : Int) (0 : Int) head_init)
  ** (intArray.undef_seg head_p (0 : Int) nv)
  ** (intArray.undef_full to_p ((2 * nv) - 2))
  ** (intArray.undef_full next_p ((2 * nv) - 2))
  ** (intArray.full deg_p nv ((@repeat_Z Int) ((0 : Int)) (nv)))
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (nn : Int) (k : Int) (eu : Int) (ev : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval_4 ≠ (0 : Int))) (PreH2 : (retval_3 ≠ (0 : Int))) (PreH3 : (retval_2 ≠ (0 : Int))) (PreH4 : (retval ≠ (0 : Int))) (PreH5 : (1 <= nv)) (PreH6 : (nv <= 100000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (((@Zlength (Int × Int)) (edges)) = (nv - 1))) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> ((((1 <= ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i edges __default))) <= nv)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i edges __default))) <= nv)))) (PreH11 : (Pre nv k edges)) (PreH12 : (nn = nv)) (PreH13 : (((@Zlength Int) (eu_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH14 : (((@Zlength Int) (ev_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH15 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth i edges __default))) - 1)) ∧ ((Znth i ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth i edges __default))) - 1))))) ,
  (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
|--
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (0 : Int))) -> ((Znth q (@List.nil Int) (0 : Int)) = (-1))) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ” &&
  “ (GraphPre nv edges) ”
  &&  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (nn : Int) (k : Int) (eu : Int) (ev : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval_4 ≠ (0 : Int))) (PreH2 : (retval_3 ≠ (0 : Int))) (PreH3 : (retval_2 ≠ (0 : Int))) (PreH4 : (retval ≠ (0 : Int))) (PreH5 : (1 <= nv)) (PreH6 : (nv <= 100000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (((@Zlength (Int × Int)) (edges)) = (nv - 1))) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> ((((1 <= ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i edges __default))) <= nv)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i edges __default))) <= nv)))) (PreH11 : (Pre nv k edges)) (PreH12 : (nn = nv)) (PreH13 : (((@Zlength Int) (eu_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH14 : (((@Zlength Int) (ev_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH15 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth i edges __default))) - 1)) ∧ ((Znth i ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth i edges __default))) - 1))))) ,
  (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
|--
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1)))) ”

noncomputable def solver_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (nn : Int) (k : Int) (eu : Int) (ev : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval_4 ≠ (0 : Int))) (PreH2 : (retval_3 ≠ (0 : Int))) (PreH3 : (retval_2 ≠ (0 : Int))) (PreH4 : (retval ≠ (0 : Int))) (PreH5 : (1 <= nv)) (PreH6 : (nv <= 100000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (((@Zlength (Int × Int)) (edges)) = (nv - 1))) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> ((((1 <= ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i edges __default))) <= nv)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i edges __default))) <= nv)))) (PreH11 : (Pre nv k edges)) (PreH12 : (nn = nv)) (PreH13 : (((@Zlength Int) (eu_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH14 : (((@Zlength Int) (ev_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH15 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth i edges __default))) - 1)) ∧ ((Znth i ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth i edges __default))) - 1))))) ,
  (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
|--
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (0 : Int))) -> ((Znth q (@List.nil Int) (0 : Int)) = (-1))) ”

noncomputable def solver_entail_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (nn : Int) (k : Int) (eu : Int) (ev : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval_4 ≠ (0 : Int))) (PreH2 : (retval_3 ≠ (0 : Int))) (PreH3 : (retval_2 ≠ (0 : Int))) (PreH4 : (retval ≠ (0 : Int))) (PreH5 : (1 <= nv)) (PreH6 : (nv <= 100000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (((@Zlength (Int × Int)) (edges)) = (nv - 1))) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> ((((1 <= ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i edges __default))) <= nv)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i edges __default))) <= nv)))) (PreH11 : (Pre nv k edges)) (PreH12 : (nn = nv)) (PreH13 : (((@Zlength Int) (eu_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH14 : (((@Zlength Int) (ev_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH15 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth i edges __default))) - 1)) ∧ ((Znth i ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth i edges __default))) - 1))))) ,
  (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
|--
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ”

noncomputable def solver_entail_wit_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (nn : Int) (k : Int) (eu : Int) (ev : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval_4 ≠ (0 : Int))) (PreH2 : (retval_3 ≠ (0 : Int))) (PreH3 : (retval_2 ≠ (0 : Int))) (PreH4 : (retval ≠ (0 : Int))) (PreH5 : (1 <= nv)) (PreH6 : (nv <= 100000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (((@Zlength (Int × Int)) (edges)) = (nv - 1))) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> ((((1 <= ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i edges __default))) <= nv)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i edges __default))) <= nv)))) (PreH11 : (Pre nv k edges)) (PreH12 : (nn = nv)) (PreH13 : (((@Zlength Int) (eu_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH14 : (((@Zlength Int) (ev_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH15 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth i edges __default))) - 1)) ∧ ((Znth i ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth i edges __default))) - 1))))) ,
  (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
|--
  “ (GraphPre nv edges) ”

noncomputable def solver_entail_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (nn : Int) (k : Int) (eu : Int) (ev : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval_4 ≠ (0 : Int))) (PreH2 : (retval_3 ≠ (0 : Int))) (PreH3 : (retval_2 ≠ (0 : Int))) (PreH4 : (retval ≠ (0 : Int))) (PreH5 : (1 <= nv)) (PreH6 : (nv <= 100000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (((@Zlength (Int × Int)) (edges)) = (nv - 1))) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> ((((1 <= ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i edges __default))) <= nv)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i edges __default))) <= nv)))) (PreH11 : (Pre nv k edges)) (PreH12 : (nn = nv)) (PreH13 : (((@Zlength Int) (eu_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH14 : (((@Zlength Int) (ev_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH15 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth i edges __default))) - 1)) ∧ ((Znth i ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth i edges __default))) - 1))))) ,
  (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
|--
  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_init : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : (GraphPre nv edges)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= nv)) (PreH10 : (((@Zlength Int) (head_init)) = i)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < i)) -> ((Znth q head_init (0 : Int)) = (-1)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.seg head_p (0 : Int) (i + 1) (head_init ++ ((-1) :: (@List.nil Int))))
  ** (intArray.undef_seg head_p (i + 1) nv)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.undef_full to_p ((2 * nv) - 2))
  ** (intArray.undef_full next_p ((2 * nv) - 2))
  ** (intArray.full deg_p nv ((@repeat_Z Int) ((0 : Int)) (nv)))
|--
  EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX deg_p_2 : Int, EX head_init_2 : (List Int),
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre nv k edges) ” &&
  “ (GraphPre nv edges) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= nv) ” &&
  “ (((@Zlength Int) (head_init_2)) = (i + 1)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (i + 1))) -> ((Znth q head_init_2 (0 : Int)) = (-1))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1)))) ”
  &&  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p_2))
  ** (intArray.seg head_p_2 (0 : Int) (i + 1) head_init_2)
  ** (intArray.undef_seg head_p_2 (i + 1) nv)
  ** (intArray.undef_full to_p_2 ((2 * nv) - 2))
  ** (intArray.undef_full next_p_2 ((2 * nv) - 2))
  ** (intArray.full deg_p_2 nv ((@repeat_Z Int) ((0 : Int)) (nv)))
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (head_init : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : (GraphPre nv edges)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= nv)) (PreH10 : (((@Zlength Int) (head_init)) = i)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < i)) -> ((Znth q head_init (0 : Int)) = (-1)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  TT && emp 
|--
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (i + 1))) -> ((Znth q (head_init ++ ((-1) :: (@List.nil Int))) (0 : Int)) = (-1))) ” &&
  “ (((@Zlength Int) ((head_init ++ ((-1) :: (@List.nil Int))))) = (i + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (head_init : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : (GraphPre nv edges)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= nv)) (PreH10 : (((@Zlength Int) (head_init)) = i)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < i)) -> ((Znth q head_init (0 : Int)) = (-1)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  forall (q : Int), ((((0 : Int) <= q) ∧ (q < (i + 1))) -> ((Znth q (head_init ++ ((-1) :: (@List.nil Int))) (0 : Int)) = (-1)))

noncomputable def solver_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (head_init : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : (GraphPre nv edges)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= nv)) (PreH10 : (((@Zlength Int) (head_init)) = i)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < i)) -> ((Znth q head_init (0 : Int)) = (-1)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (((@Zlength Int) ((head_init ++ ((-1) :: (@List.nil Int))))) = (i + 1))

noncomputable def solver_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_init : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : (GraphPre nv edges)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= nv)) (PreH10 : (((@Zlength Int) (head_init)) = i)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < i)) -> ((Znth q head_init (0 : Int)) = (-1)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.seg head_p (0 : Int) i head_init)
  ** (intArray.undef_seg head_p i nv)
  ** (intArray.undef_full to_p ((2 * nv) - 2))
  ** (intArray.undef_full next_p ((2 * nv) - 2))
  ** (intArray.full deg_p nv ((@repeat_Z Int) ((0 : Int)) (nv)))
|--
  EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX deg_p_2 : Int, EX head_data : (List Int), EX to_done : (List Int), EX next_done : (List Int), EX degree_data : (List Int),
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre nv k edges) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (nv - 1)) ” &&
  “ ((0 : Int) = (2 * (0 : Int))) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ (((@Zlength Int) (to_done)) = (0 : Int)) ” &&
  “ (((@Zlength Int) (next_done)) = (0 : Int)) ” &&
  “ (((@Zlength Int) (degree_data)) = nv) ” &&
  “ (AdjacencyBuildState nv edges (0 : Int) head_data to_done next_done) ” &&
  “ (DegreePrefix nv edges (0 : Int) degree_data) ” &&
  “ forall (index : Int), (CurrentEdgeFresh edges index) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1)))) ”
  &&  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p_2))
  ** (intArray.full head_p_2 nv head_data)
  ** (intArray.seg to_p_2 (0 : Int) (0 : Int) to_done)
  ** (intArray.undef_seg to_p_2 (0 : Int) ((2 * nv) - 2))
  ** (intArray.seg next_p_2 (0 : Int) (0 : Int) next_done)
  ** (intArray.undef_seg next_p_2 (0 : Int) ((2 * nv) - 2))
  ** (intArray.full deg_p_2 nv degree_data)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (head_init : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : (GraphPre nv edges)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= nv)) (PreH10 : (((@Zlength Int) (head_init)) = i)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < i)) -> ((Znth q head_init (0 : Int)) = (-1)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  TT && emp 
|--
  “ forall (index : Int), (CurrentEdgeFresh edges index) ” &&
  “ (DegreePrefix nv edges (0 : Int) ((@repeat_Z Int) ((0 : Int)) (nv))) ” &&
  “ (AdjacencyBuildState nv edges (0 : Int) head_init (@List.nil Int) (@List.nil Int)) ” &&
  “ (((@Zlength Int) (((@repeat_Z Int) ((0 : Int)) (nv)))) = nv) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (head_init : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : (GraphPre nv edges)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= nv)) (PreH10 : (((@Zlength Int) (head_init)) = i)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < i)) -> ((Znth q head_init (0 : Int)) = (-1)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  forall (index : Int), (CurrentEdgeFresh edges index)

noncomputable def solver_entail_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (head_init : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : (GraphPre nv edges)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= nv)) (PreH10 : (((@Zlength Int) (head_init)) = i)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < i)) -> ((Znth q head_init (0 : Int)) = (-1)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (DegreePrefix nv edges (0 : Int) ((@repeat_Z Int) ((0 : Int)) (nv)))

noncomputable def solver_entail_wit_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (head_init : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : (GraphPre nv edges)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= nv)) (PreH10 : (((@Zlength Int) (head_init)) = i)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < i)) -> ((Znth q head_init (0 : Int)) = (-1)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (AdjacencyBuildState nv edges (0 : Int) head_init (@List.nil Int) (@List.nil Int))

noncomputable def solver_entail_wit_3_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (head_init : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : (GraphPre nv edges)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= nv)) (PreH10 : (((@Zlength Int) (head_init)) = i)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < i)) -> ((Znth q head_init (0 : Int)) = (-1)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (((@Zlength Int) (((@repeat_Z Int) ((0 : Int)) (nv)))) = nv)

noncomputable def solver_entail_wit_3_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (head_init : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : (GraphPre nv edges)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= nv)) (PreH10 : (((@Zlength Int) (head_init)) = i)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < i)) -> ((Znth q head_init (0 : Int)) = (-1)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (((@Zlength Int) ((@List.nil Int))) = (0 : Int))

noncomputable def solver_entail_wit_3_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (head_init : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : (GraphPre nv edges)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= nv)) (PreH10 : (((@Zlength Int) (head_init)) = i)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < i)) -> ((Znth q head_init (0 : Int)) = (-1)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (((@Zlength Int) ((@List.nil Int))) = (0 : Int))

noncomputable def solver_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (degree_data : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (nv - 1))) (PreH9 : (ec = (2 * i))) (PreH10 : (((@Zlength Int) (head_data)) = nv)) (PreH11 : (((@Zlength Int) (to_done)) = ec)) (PreH12 : (((@Zlength Int) (next_done)) = ec)) (PreH13 : (((@Zlength Int) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH15 : (DegreePrefix nv edges i degree_data)) (PreH16 : forall (index : Int), (CurrentEdgeFresh edges index)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.full deg_p nv ((@replace_Znth Int) ((Znth i ev_data (0 : Int))) (((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1)) (degree_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1)) (degree_data)))))
  ** (intArray.full head_p nv ((@replace_Znth Int) ((Znth i ev_data (0 : Int))) ((ec + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)))))
  ** (intArray.seg next_p (0 : Int) ((ec + 1) + 1) ((next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)) (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg next_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.seg to_p (0 : Int) ((ec + 1) + 1) ((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
|--
  EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX deg_p_2 : Int, EX head_data_2 : (List Int), EX to_done_2 : (List Int), EX next_done_2 : (List Int), EX degree_data_2 : (List Int),
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre nv k edges) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (nv - 1)) ” &&
  “ (((ec + 1) + 1) = (2 * (i + 1))) ” &&
  “ (((@Zlength Int) (head_data_2)) = nv) ” &&
  “ (((@Zlength Int) (to_done_2)) = ((ec + 1) + 1)) ” &&
  “ (((@Zlength Int) (next_done_2)) = ((ec + 1) + 1)) ” &&
  “ (((@Zlength Int) (degree_data_2)) = nv) ” &&
  “ (AdjacencyBuildState nv edges (i + 1) head_data_2 to_done_2 next_done_2) ” &&
  “ (DegreePrefix nv edges (i + 1) degree_data_2) ” &&
  “ forall (index : Int), (CurrentEdgeFresh edges index) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1)))) ”
  &&  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p_2))
  ** (intArray.full head_p_2 nv head_data_2)
  ** (intArray.seg to_p_2 (0 : Int) ((ec + 1) + 1) to_done_2)
  ** (intArray.undef_seg to_p_2 ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.seg next_p_2 (0 : Int) ((ec + 1) + 1) next_done_2)
  ** (intArray.undef_seg next_p_2 ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.full deg_p_2 nv degree_data_2)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (degree_data : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (nv - 1))) (PreH9 : (ec = (2 * i))) (PreH10 : (((@Zlength Int) (head_data)) = nv)) (PreH11 : (((@Zlength Int) (to_done)) = ec)) (PreH12 : (((@Zlength Int) (next_done)) = ec)) (PreH13 : (((@Zlength Int) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH15 : (DegreePrefix nv edges i degree_data)) (PreH16 : forall (index : Int), (CurrentEdgeFresh edges index)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  TT && emp 
|--
  “ (DegreePrefix nv edges (i + 1) ((@replace_Znth Int) ((Znth i ev_data (0 : Int))) (((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1)) (degree_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1)) (degree_data))))) ” &&
  “ (AdjacencyBuildState nv edges (i + 1) ((@replace_Znth Int) ((Znth i ev_data (0 : Int))) (((2 * i) + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) ((2 * i)) (head_data)))) ((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))) ((next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) ((2 * i)) (head_data)) (0 : Int)) :: (@List.nil Int)))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) ((Znth i ev_data (0 : Int))) (((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1)) (degree_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1)) (degree_data)))))) = nv) ” &&
  “ (((@Zlength Int) (((next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) ((2 * i)) (head_data)) (0 : Int)) :: (@List.nil Int))))) = (((2 * i) + 1) + 1)) ” &&
  “ (((@Zlength Int) (((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))))) = (((2 * i) + 1) + 1)) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) ((Znth i ev_data (0 : Int))) (((2 * i) + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) ((2 * i)) (head_data)))))) = nv) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (degree_data : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (nv - 1))) (PreH9 : (ec = (2 * i))) (PreH10 : (((@Zlength Int) (head_data)) = nv)) (PreH11 : (((@Zlength Int) (to_done)) = ec)) (PreH12 : (((@Zlength Int) (next_done)) = ec)) (PreH13 : (((@Zlength Int) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH15 : (DegreePrefix nv edges i degree_data)) (PreH16 : forall (index : Int), (CurrentEdgeFresh edges index)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (DegreePrefix nv edges (i + 1) ((@replace_Znth Int) ((Znth i ev_data (0 : Int))) (((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1)) (degree_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1)) (degree_data)))))

noncomputable def solver_entail_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (degree_data : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (nv - 1))) (PreH9 : (ec = (2 * i))) (PreH10 : (((@Zlength Int) (head_data)) = nv)) (PreH11 : (((@Zlength Int) (to_done)) = ec)) (PreH12 : (((@Zlength Int) (next_done)) = ec)) (PreH13 : (((@Zlength Int) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH15 : (DegreePrefix nv edges i degree_data)) (PreH16 : forall (index : Int), (CurrentEdgeFresh edges index)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (AdjacencyBuildState nv edges (i + 1) ((@replace_Znth Int) ((Znth i ev_data (0 : Int))) (((2 * i) + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) ((2 * i)) (head_data)))) ((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))) ((next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) ((2 * i)) (head_data)) (0 : Int)) :: (@List.nil Int))))

noncomputable def solver_entail_wit_4_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (degree_data : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (nv - 1))) (PreH9 : (ec = (2 * i))) (PreH10 : (((@Zlength Int) (head_data)) = nv)) (PreH11 : (((@Zlength Int) (to_done)) = ec)) (PreH12 : (((@Zlength Int) (next_done)) = ec)) (PreH13 : (((@Zlength Int) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH15 : (DegreePrefix nv edges i degree_data)) (PreH16 : forall (index : Int), (CurrentEdgeFresh edges index)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (((@Zlength Int) (((@replace_Znth Int) ((Znth i ev_data (0 : Int))) (((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1)) (degree_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1)) (degree_data)))))) = nv)

noncomputable def solver_entail_wit_4_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (degree_data : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (nv - 1))) (PreH9 : (ec = (2 * i))) (PreH10 : (((@Zlength Int) (head_data)) = nv)) (PreH11 : (((@Zlength Int) (to_done)) = ec)) (PreH12 : (((@Zlength Int) (next_done)) = ec)) (PreH13 : (((@Zlength Int) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH15 : (DegreePrefix nv edges i degree_data)) (PreH16 : forall (index : Int), (CurrentEdgeFresh edges index)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (((@Zlength Int) (((next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) ((2 * i)) (head_data)) (0 : Int)) :: (@List.nil Int))))) = (((2 * i) + 1) + 1))

noncomputable def solver_entail_wit_4_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (degree_data : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (nv - 1))) (PreH9 : (ec = (2 * i))) (PreH10 : (((@Zlength Int) (head_data)) = nv)) (PreH11 : (((@Zlength Int) (to_done)) = ec)) (PreH12 : (((@Zlength Int) (next_done)) = ec)) (PreH13 : (((@Zlength Int) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH15 : (DegreePrefix nv edges i degree_data)) (PreH16 : forall (index : Int), (CurrentEdgeFresh edges index)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (((@Zlength Int) (((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))))) = (((2 * i) + 1) + 1))

noncomputable def solver_entail_wit_4_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (degree_data : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (nv - 1))) (PreH9 : (ec = (2 * i))) (PreH10 : (((@Zlength Int) (head_data)) = nv)) (PreH11 : (((@Zlength Int) (to_done)) = ec)) (PreH12 : (((@Zlength Int) (next_done)) = ec)) (PreH13 : (((@Zlength Int) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH15 : (DegreePrefix nv edges i degree_data)) (PreH16 : forall (index : Int), (CurrentEdgeFresh edges index)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (((@Zlength Int) (((@replace_Znth Int) ((Znth i ev_data (0 : Int))) (((2 * i) + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) ((2 * i)) (head_data)))))) = nv)

noncomputable def solver_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (degree_data : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) >= nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (nv - 1))) (PreH9 : (ec = (2 * i))) (PreH10 : (((@Zlength Int) (head_data)) = nv)) (PreH11 : (((@Zlength Int) (to_done)) = ec)) (PreH12 : (((@Zlength Int) (next_done)) = ec)) (PreH13 : (((@Zlength Int) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH15 : (DegreePrefix nv edges i degree_data)) (PreH16 : forall (index : Int), (CurrentEdgeFresh edges index)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.seg to_p (0 : Int) ec to_done)
  ** (intArray.undef_seg to_p ec ((2 * nv) - 2))
  ** (intArray.seg next_p (0 : Int) ec next_done)
  ** (intArray.undef_seg next_p ec ((2 * nv) - 2))
  ** (intArray.full deg_p nv degree_data)
|--
  EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX deg_p_2 : Int, EX head_data_2 : (List Int), EX to_data : (List Int), EX next_data : (List Int), EX degree_data_2 : (List Int),
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre nv k edges) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data next_data) ” &&
  “ (DegreePrefix nv edges (nv - 1) degree_data_2) ”
  &&  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p_2))
  ** (intArray.full head_p_2 nv head_data_2)
  ** (intArray.full to_p_2 ((2 * nv) - 2) to_data)
  ** (intArray.full next_p_2 ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p_2 nv degree_data_2)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (degree_data : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) >= nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (nv - 1))) (PreH9 : (ec = (2 * i))) (PreH10 : (((@Zlength Int) (head_data)) = nv)) (PreH11 : (((@Zlength Int) (to_done)) = ec)) (PreH12 : (((@Zlength Int) (next_done)) = ec)) (PreH13 : (((@Zlength Int) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH15 : (DegreePrefix nv edges i degree_data)) (PreH16 : forall (index : Int), (CurrentEdgeFresh edges index)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  TT && emp 
|--
  “ (DegreePrefix nv edges (nv - 1) degree_data) ” &&
  “ (AdjacencyModel nv edges head_data to_done next_done) ” &&
  “ (GraphPre nv edges) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (degree_data : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) >= nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (nv - 1))) (PreH9 : (ec = (2 * i))) (PreH10 : (((@Zlength Int) (head_data)) = nv)) (PreH11 : (((@Zlength Int) (to_done)) = ec)) (PreH12 : (((@Zlength Int) (next_done)) = ec)) (PreH13 : (((@Zlength Int) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH15 : (DegreePrefix nv edges i degree_data)) (PreH16 : forall (index : Int), (CurrentEdgeFresh edges index)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (DegreePrefix nv edges (nv - 1) degree_data)

noncomputable def solver_entail_wit_5_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (degree_data : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) >= nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (nv - 1))) (PreH9 : (ec = (2 * i))) (PreH10 : (((@Zlength Int) (head_data)) = nv)) (PreH11 : (((@Zlength Int) (to_done)) = ec)) (PreH12 : (((@Zlength Int) (next_done)) = ec)) (PreH13 : (((@Zlength Int) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH15 : (DegreePrefix nv edges i degree_data)) (PreH16 : forall (index : Int), (CurrentEdgeFresh edges index)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (AdjacencyModel nv edges head_data to_done next_done)

noncomputable def solver_entail_wit_5_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (degree_data : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) >= nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (nv - 1))) (PreH9 : (ec = (2 * i))) (PreH10 : (((@Zlength Int) (head_data)) = nv)) (PreH11 : (((@Zlength Int) (to_done)) = ec)) (PreH12 : (((@Zlength Int) (next_done)) = ec)) (PreH13 : (((@Zlength Int) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH15 : (DegreePrefix nv edges i degree_data)) (PreH16 : forall (index : Int), (CurrentEdgeFresh edges index)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (GraphPre nv edges)

noncomputable def solver_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (ec : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (parent_data : (List Int)) (dist_data : (List Int)) ,
forall (PreH1 : (BFSResult nv edges (0 : Int) parent_data dist_data retval_3)) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : (retval ≠ (0 : Int))) (PreH4 : (ec = ((2 * nv) - 2))) (PreH5 : (1 <= nv)) (PreH6 : (nv <= 100000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (Pre nv k edges)) (PreH10 : (GraphPre nv edges)) (PreH11 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH12 : (DegreePrefix nv edges (nv - 1) degree_data)) ,
  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full retval nv parent_data)
  ** (intArray.full retval_2 nv dist_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full deg_p nv degree_data)
|--
  EX first_parent : (List Int), EX first_dist : (List Int), EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX deg_p_2 : Int, EX head_data_2 : (List Int), EX to_data_2 : (List Int), EX next_data_2 : (List Int), EX degree_data_2 : (List Int),
  “ (BFSResult nv edges (0 : Int) first_parent first_dist retval_3) ” &&
  “ (1 = 1) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2) ” &&
  “ (DegreePrefix nv edges (nv - 1) degree_data_2) ”
  &&  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p_2))
  ** (intArray.full head_p_2 nv head_data_2)
  ** (intArray.full to_p_2 ((2 * nv) - 2) to_data_2)
  ** (intArray.full next_p_2 ((2 * nv) - 2) next_data_2)
  ** (intArray.full deg_p_2 nv degree_data_2)
  ** (intArray.full_shape retval nv)
  ** (intArray.full_shape retval_2 nv)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (k : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (ec : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (parent_data : (List Int)) (dist_data : (List Int)) ,
forall (PreH1 : (BFSResult nv edges (0 : Int) parent_data dist_data retval_3)) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : (retval ≠ (0 : Int))) (PreH4 : (ec = ((2 * nv) - 2))) (PreH5 : (1 <= nv)) (PreH6 : (nv <= 100000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (Pre nv k edges)) (PreH10 : (GraphPre nv edges)) (PreH11 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH12 : (DegreePrefix nv edges (nv - 1) degree_data)) ,
  (intArray.full retval nv parent_data)
  ** (intArray.full retval_2 nv dist_data)
|--
  EX first_parent : (List Int), EX first_dist : (List Int),
  “ (BFSResult nv edges (0 : Int) first_parent first_dist retval_3) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (DegreePrefix nv edges (nv - 1) degree_data) ”
  &&  (intArray.full_shape retval nv)
  ** (intArray.full_shape retval_2 nv)
)

noncomputable def solver_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (ok : Int) (ec : Int) (p : Int) (d : Int) (retval : Int) (parent_data : (List Int)) (dist_data : (List Int)) ,
forall (PreH1 : (BFSResult nv edges a parent_data dist_data retval)) (PreH2 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH3 : (ok = 1)) (PreH4 : (ec = ((2 * nv) - 2))) (PreH5 : (1 <= nv)) (PreH6 : (nv <= 100000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (GraphPre nv edges)) (PreH10 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH11 : (DegreePrefix nv edges (nv - 1) degree_data)) ,
  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full p nv parent_data)
  ** (intArray.full d nv dist_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full deg_p nv degree_data)
|--
  EX first_parent_2 : (List Int), EX first_dist_2 : (List Int), EX second_parent : (List Int), EX second_dist : (List Int), EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX deg_p_2 : Int, EX head_data_2 : (List Int), EX to_data_2 : (List Int), EX next_data_2 : (List Int), EX degree_data_2 : (List Int),
  “ (BFSResult nv edges (0 : Int) first_parent_2 first_dist_2 a) ” &&
  “ (BFSResult nv edges a second_parent second_dist retval) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (a < nv) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < nv) ” &&
  “ (ok = 1) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2) ” &&
  “ (DegreePrefix nv edges (nv - 1) degree_data_2) ”
  &&  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p_2))
  ** (intArray.full head_p_2 nv head_data_2)
  ** (intArray.full to_p_2 ((2 * nv) - 2) to_data_2)
  ** (intArray.full next_p_2 ((2 * nv) - 2) next_data_2)
  ** (intArray.full deg_p_2 nv degree_data_2)
  ** (intArray.full p nv second_parent)
  ** (intArray.full d nv second_dist)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (k : Int) (first_parent : (List Int)) (first_dist : (List Int)) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (ok : Int) (ec : Int) (retval : Int) (parent_data : (List Int)) (dist_data : (List Int)) ,
forall (PreH1 : (BFSResult nv edges a parent_data dist_data retval)) (PreH2 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH3 : (ok = 1)) (PreH4 : (ec = ((2 * nv) - 2))) (PreH5 : (1 <= nv)) (PreH6 : (nv <= 100000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (GraphPre nv edges)) (PreH10 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH11 : (DegreePrefix nv edges (nv - 1) degree_data)) ,
  TT && emp 
|--
  “ (retval < nv) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (a < nv) ” &&
  “ ((0 : Int) <= a) ”
  &&  emp
)

noncomputable def solver_entail_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (k : Int) (first_parent : (List Int)) (first_dist : (List Int)) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (ok : Int) (ec : Int) (retval : Int) (parent_data : (List Int)) (dist_data : (List Int)) ,
forall (PreH1 : (BFSResult nv edges a parent_data dist_data retval)) (PreH2 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH3 : (ok = 1)) (PreH4 : (ec = ((2 * nv) - 2))) (PreH5 : (1 <= nv)) (PreH6 : (nv <= 100000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (GraphPre nv edges)) (PreH10 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH11 : (DegreePrefix nv edges (nv - 1) degree_data)) ,
  (retval < nv)

noncomputable def solver_entail_wit_7_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (k : Int) (first_parent : (List Int)) (first_dist : (List Int)) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (ok : Int) (ec : Int) (retval : Int) (parent_data : (List Int)) (dist_data : (List Int)) ,
forall (PreH1 : (BFSResult nv edges a parent_data dist_data retval)) (PreH2 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH3 : (ok = 1)) (PreH4 : (ec = ((2 * nv) - 2))) (PreH5 : (1 <= nv)) (PreH6 : (nv <= 100000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (GraphPre nv edges)) (PreH10 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH11 : (DegreePrefix nv edges (nv - 1) degree_data)) ,
  ((0 : Int) <= retval)

noncomputable def solver_entail_wit_7_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (k : Int) (first_parent : (List Int)) (first_dist : (List Int)) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (ok : Int) (ec : Int) (retval : Int) (parent_data : (List Int)) (dist_data : (List Int)) ,
forall (PreH1 : (BFSResult nv edges a parent_data dist_data retval)) (PreH2 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH3 : (ok = 1)) (PreH4 : (ec = ((2 * nv) - 2))) (PreH5 : (1 <= nv)) (PreH6 : (nv <= 100000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (GraphPre nv edges)) (PreH10 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH11 : (DegreePrefix nv edges (nv - 1) degree_data)) ,
  (a < nv)

noncomputable def solver_entail_wit_7_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (k : Int) (first_parent : (List Int)) (first_dist : (List Int)) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (ok : Int) (ec : Int) (retval : Int) (parent_data : (List Int)) (dist_data : (List Int)) ,
forall (PreH1 : (BFSResult nv edges a parent_data dist_data retval)) (PreH2 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH3 : (ok = 1)) (PreH4 : (ec = ((2 * nv) - 2))) (PreH5 : (1 <= nv)) (PreH6 : (nv <= 100000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (GraphPre nv edges)) (PreH10 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH11 : (DegreePrefix nv edges (nv - 1) degree_data)) ,
  ((0 : Int) <= a)

noncomputable def solver_entail_wit_8_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ok : Int) (ec : Int) (p : Int) (d : Int) ,
forall (PreH1 : ((Znth b second_dist (0 : Int)) ≠ (2 * k))) (PreH2 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH3 : (BFSResult nv edges a second_parent second_dist b)) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a < nv)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b < nv)) (PreH8 : (ok = 1)) (PreH9 : (ec = ((2 * nv) - 2))) (PreH10 : (1 <= nv)) (PreH11 : (nv <= 100000)) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (GraphPre nv edges)) (PreH15 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH16 : (DegreePrefix nv edges (nv - 1) degree_data)) ,
  (intArray.full d nv second_dist)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** (intArray.full p nv second_parent)
|--
  EX first_parent_2 : (List Int), EX first_dist_2 : (List Int), EX second_parent_2 : (List Int), EX second_dist_2 : (List Int), EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX deg_p_2 : Int, EX head_data_2 : (List Int), EX to_data_2 : (List Int), EX next_data_2 : (List Int), EX degree_data_2 : (List Int),
  “ (BFSResult nv edges (0 : Int) first_parent_2 first_dist_2 a) ” &&
  “ (BFSResult nv edges a second_parent_2 second_dist_2 b) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2) ” &&
  “ (DegreePrefix nv edges (nv - 1) degree_data_2) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (DiameterDecision k second_dist_2 b (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= k) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b < nv) ” &&
  “ (AncestorAfter second_parent_2 b (0 : Int) b) ”
  &&  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p_2))
  ** (intArray.full head_p_2 nv head_data_2)
  ** (intArray.full to_p_2 ((2 * nv) - 2) to_data_2)
  ** (intArray.full next_p_2 ((2 * nv) - 2) next_data_2)
  ** (intArray.full deg_p_2 nv degree_data_2)
  ** (intArray.full p nv second_parent_2)
  ** (intArray.full d nv second_dist_2)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (k : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ok : Int) (ec : Int) ,
forall (PreH1 : ((Znth b second_dist (0 : Int)) ≠ (2 * k))) (PreH2 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH3 : (BFSResult nv edges a second_parent second_dist b)) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a < nv)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b < nv)) (PreH8 : (ok = 1)) (PreH9 : (ec = ((2 * nv) - 2))) (PreH10 : (1 <= nv)) (PreH11 : (nv <= 100000)) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (GraphPre nv edges)) (PreH15 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH16 : (DegreePrefix nv edges (nv - 1) degree_data)) ,
  TT && emp 
|--
  “ (AncestorAfter second_parent b (0 : Int) b) ” &&
  “ (DiameterDecision k second_dist b (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_8_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (k : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ok : Int) (ec : Int) ,
forall (PreH1 : ((Znth b second_dist (0 : Int)) ≠ (2 * k))) (PreH2 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH3 : (BFSResult nv edges a second_parent second_dist b)) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a < nv)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b < nv)) (PreH8 : (ok = 1)) (PreH9 : (ec = ((2 * nv) - 2))) (PreH10 : (1 <= nv)) (PreH11 : (nv <= 100000)) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (GraphPre nv edges)) (PreH15 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH16 : (DegreePrefix nv edges (nv - 1) degree_data)) ,
  (AncestorAfter second_parent b (0 : Int) b)

noncomputable def solver_entail_wit_8_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (k : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ok : Int) (ec : Int) ,
forall (PreH1 : ((Znth b second_dist (0 : Int)) ≠ (2 * k))) (PreH2 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH3 : (BFSResult nv edges a second_parent second_dist b)) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a < nv)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b < nv)) (PreH8 : (ok = 1)) (PreH9 : (ec = ((2 * nv) - 2))) (PreH10 : (1 <= nv)) (PreH11 : (nv <= 100000)) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (GraphPre nv edges)) (PreH15 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH16 : (DegreePrefix nv edges (nv - 1) degree_data)) ,
  (DiameterDecision k second_dist b (0 : Int))

noncomputable def solver_entail_wit_8_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ok : Int) (ec : Int) (p : Int) (d : Int) ,
forall (PreH1 : ((Znth b second_dist (0 : Int)) = (2 * k))) (PreH2 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH3 : (BFSResult nv edges a second_parent second_dist b)) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a < nv)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b < nv)) (PreH8 : (ok = 1)) (PreH9 : (ec = ((2 * nv) - 2))) (PreH10 : (1 <= nv)) (PreH11 : (nv <= 100000)) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (GraphPre nv edges)) (PreH15 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH16 : (DegreePrefix nv edges (nv - 1) degree_data)) ,
  (intArray.full d nv second_dist)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** (intArray.full p nv second_parent)
|--
  EX first_parent_2 : (List Int), EX first_dist_2 : (List Int), EX second_parent_2 : (List Int), EX second_dist_2 : (List Int), EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX deg_p_2 : Int, EX head_data_2 : (List Int), EX to_data_2 : (List Int), EX next_data_2 : (List Int), EX degree_data_2 : (List Int),
  “ (BFSResult nv edges (0 : Int) first_parent_2 first_dist_2 a) ” &&
  “ (BFSResult nv edges a second_parent_2 second_dist_2 b) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2) ” &&
  “ (DegreePrefix nv edges (nv - 1) degree_data_2) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (DiameterDecision k second_dist_2 b ok) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= k) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b < nv) ” &&
  “ (AncestorAfter second_parent_2 b (0 : Int) b) ”
  &&  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p_2))
  ** (intArray.full head_p_2 nv head_data_2)
  ** (intArray.full to_p_2 ((2 * nv) - 2) to_data_2)
  ** (intArray.full next_p_2 ((2 * nv) - 2) next_data_2)
  ** (intArray.full deg_p_2 nv degree_data_2)
  ** (intArray.full p nv second_parent_2)
  ** (intArray.full d nv second_dist_2)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (k : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ok : Int) (ec : Int) ,
forall (PreH1 : ((Znth b second_dist (0 : Int)) = (2 * k))) (PreH2 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH3 : (BFSResult nv edges a second_parent second_dist b)) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a < nv)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b < nv)) (PreH8 : (ok = 1)) (PreH9 : (ec = ((2 * nv) - 2))) (PreH10 : (1 <= nv)) (PreH11 : (nv <= 100000)) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (GraphPre nv edges)) (PreH15 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH16 : (DegreePrefix nv edges (nv - 1) degree_data)) ,
  TT && emp 
|--
  “ (AncestorAfter second_parent b (0 : Int) b) ” &&
  “ (DiameterDecision k second_dist b 1) ”
  &&  emp
)

noncomputable def solver_entail_wit_8_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (k : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ok : Int) (ec : Int) ,
forall (PreH1 : ((Znth b second_dist (0 : Int)) = (2 * k))) (PreH2 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH3 : (BFSResult nv edges a second_parent second_dist b)) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a < nv)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b < nv)) (PreH8 : (ok = 1)) (PreH9 : (ec = ((2 * nv) - 2))) (PreH10 : (1 <= nv)) (PreH11 : (nv <= 100000)) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (GraphPre nv edges)) (PreH15 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH16 : (DegreePrefix nv edges (nv - 1) degree_data)) ,
  (AncestorAfter second_parent b (0 : Int) b)

noncomputable def solver_entail_wit_8_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (k : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ok : Int) (ec : Int) ,
forall (PreH1 : ((Znth b second_dist (0 : Int)) = (2 * k))) (PreH2 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH3 : (BFSResult nv edges a second_parent second_dist b)) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a < nv)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b < nv)) (PreH8 : (ok = 1)) (PreH9 : (ec = ((2 * nv) - 2))) (PreH10 : (1 <= nv)) (PreH11 : (nv <= 100000)) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (GraphPre nv edges)) (PreH15 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH16 : (DegreePrefix nv edges (nv - 1) degree_data)) ,
  (DiameterDecision k second_dist b 1)

noncomputable def solver_entail_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (ok : Int) (i : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (ok ≠ (0 : Int))) (PreH3 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH4 : (BFSResult nv edges a second_parent second_dist b)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH8 : (ec = ((2 * nv) - 2))) (PreH9 : (1 <= nv)) (PreH10 : (nv <= 100000)) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (DiameterDecision k second_dist b ok)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= k)) (PreH16 : ((0 : Int) <= center)) (PreH17 : (center < nv)) (PreH18 : (AncestorAfter second_parent b i center)) ,
  (intArray.full p nv second_parent)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** (intArray.full d nv second_dist)
|--
  EX first_parent_2 : (List Int), EX first_dist_2 : (List Int), EX second_parent_2 : (List Int), EX second_dist_2 : (List Int), EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX deg_p_2 : Int, EX head_data_2 : (List Int), EX to_data_2 : (List Int), EX next_data_2 : (List Int), EX degree_data_2 : (List Int),
  “ (BFSResult nv edges (0 : Int) first_parent_2 first_dist_2 a) ” &&
  “ (BFSResult nv edges a second_parent_2 second_dist_2 b) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2) ” &&
  “ (DegreePrefix nv edges (nv - 1) degree_data_2) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (DiameterDecision k second_dist_2 b ok) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= k) ” &&
  “ ((0 : Int) <= (Znth center second_parent (0 : Int))) ” &&
  “ ((Znth center second_parent (0 : Int)) < nv) ” &&
  “ (AncestorAfter second_parent_2 b (i + 1) (Znth center second_parent (0 : Int))) ”
  &&  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p_2))
  ** (intArray.full head_p_2 nv head_data_2)
  ** (intArray.full to_p_2 ((2 * nv) - 2) to_data_2)
  ** (intArray.full next_p_2 ((2 * nv) - 2) next_data_2)
  ** (intArray.full deg_p_2 nv degree_data_2)
  ** (intArray.full p nv second_parent_2)
  ** (intArray.full d nv second_dist_2)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (k : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (ok : Int) (i : Int) (center : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (ok ≠ (0 : Int))) (PreH3 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH4 : (BFSResult nv edges a second_parent second_dist b)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH8 : (ec = ((2 * nv) - 2))) (PreH9 : (1 <= nv)) (PreH10 : (nv <= 100000)) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (DiameterDecision k second_dist b ok)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= k)) (PreH16 : ((0 : Int) <= center)) (PreH17 : (center < nv)) (PreH18 : (AncestorAfter second_parent b i center)) ,
  TT && emp 
|--
  “ (AncestorAfter second_parent b (i + 1) (Znth center second_parent (0 : Int))) ” &&
  “ ((Znth center second_parent (0 : Int)) < nv) ” &&
  “ ((0 : Int) <= (Znth center second_parent (0 : Int))) ”
  &&  emp
)

noncomputable def solver_entail_wit_9_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (k : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (ok : Int) (i : Int) (center : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (ok ≠ (0 : Int))) (PreH3 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH4 : (BFSResult nv edges a second_parent second_dist b)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH8 : (ec = ((2 * nv) - 2))) (PreH9 : (1 <= nv)) (PreH10 : (nv <= 100000)) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (DiameterDecision k second_dist b ok)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= k)) (PreH16 : ((0 : Int) <= center)) (PreH17 : (center < nv)) (PreH18 : (AncestorAfter second_parent b i center)) ,
  (AncestorAfter second_parent b (i + 1) (Znth center second_parent (0 : Int)))

noncomputable def solver_entail_wit_9_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (k : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (ok : Int) (i : Int) (center : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (ok ≠ (0 : Int))) (PreH3 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH4 : (BFSResult nv edges a second_parent second_dist b)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH8 : (ec = ((2 * nv) - 2))) (PreH9 : (1 <= nv)) (PreH10 : (nv <= 100000)) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (DiameterDecision k second_dist b ok)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= k)) (PreH16 : ((0 : Int) <= center)) (PreH17 : (center < nv)) (PreH18 : (AncestorAfter second_parent b i center)) ,
  ((Znth center second_parent (0 : Int)) < nv)

noncomputable def solver_entail_wit_9_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (k : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (ok : Int) (i : Int) (center : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (ok ≠ (0 : Int))) (PreH3 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH4 : (BFSResult nv edges a second_parent second_dist b)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH8 : (ec = ((2 * nv) - 2))) (PreH9 : (1 <= nv)) (PreH10 : (nv <= 100000)) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (DiameterDecision k second_dist b ok)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= k)) (PreH16 : ((0 : Int) <= center)) (PreH17 : (center < nv)) (PreH18 : (AncestorAfter second_parent b i center)) ,
  ((0 : Int) <= (Znth center second_parent (0 : Int)))

noncomputable def solver_entail_wit_10_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (ok : Int) (i : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : (ok = (0 : Int))) (PreH2 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH3 : (BFSResult nv edges a second_parent second_dist b)) (PreH4 : (GraphPre nv edges)) (PreH5 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH6 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH7 : (ec = ((2 * nv) - 2))) (PreH8 : (1 <= nv)) (PreH9 : (nv <= 100000)) (PreH10 : (1 <= k)) (PreH11 : (k <= 1000000000)) (PreH12 : (DiameterDecision k second_dist b ok)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= k)) (PreH15 : ((0 : Int) <= center)) (PreH16 : (center < nv)) (PreH17 : (AncestorAfter second_parent b i center)) (PreH18 : (ok = (0 : Int))) ,
  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** (intArray.full p nv second_parent)
  ** (intArray.full d nv second_dist)
|--
  “ (ok = (0 : Int)) ” &&
  “ (BFSResult nv edges (0 : Int) first_parent first_dist a) ” &&
  “ (BFSResult nv edges a second_parent second_dist b) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (DegreePrefix nv edges (nv - 1) degree_data) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (DiameterDecision k second_dist b ok) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= k) ” &&
  “ ((0 : Int) <= center) ” &&
  “ (center < nv) ” &&
  “ (AncestorAfter second_parent b i center) ” &&
  “ (ok = (0 : Int)) ”
  &&  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** (intArray.full p nv second_parent)
  ** (intArray.full d nv second_dist)

noncomputable def solver_entail_wit_10_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (ok : Int) (i : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : (i >= k)) (PreH2 : (ok ≠ (0 : Int))) (PreH3 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH4 : (BFSResult nv edges a second_parent second_dist b)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH8 : (ec = ((2 * nv) - 2))) (PreH9 : (1 <= nv)) (PreH10 : (nv <= 100000)) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (DiameterDecision k second_dist b ok)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= k)) (PreH16 : ((0 : Int) <= center)) (PreH17 : (center < nv)) (PreH18 : (AncestorAfter second_parent b i center)) (PreH19 : (ok = (0 : Int))) ,
  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** (intArray.full p nv second_parent)
  ** (intArray.full d nv second_dist)
|--
  “ (ok = (0 : Int)) ” &&
  “ (BFSResult nv edges (0 : Int) first_parent first_dist a) ” &&
  “ (BFSResult nv edges a second_parent second_dist b) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (DegreePrefix nv edges (nv - 1) degree_data) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (DiameterDecision k second_dist b ok) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= k) ” &&
  “ ((0 : Int) <= center) ” &&
  “ (center < nv) ” &&
  “ (AncestorAfter second_parent b i center) ” &&
  “ (ok = (0 : Int)) ”
  &&  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** (intArray.full p nv second_parent)
  ** (intArray.full d nv second_dist)

noncomputable def solver_entail_wit_11_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (ok : Int) (i : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : (ok = (0 : Int))) (PreH2 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH3 : (BFSResult nv edges a second_parent second_dist b)) (PreH4 : (GraphPre nv edges)) (PreH5 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH6 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH7 : (ec = ((2 * nv) - 2))) (PreH8 : (1 <= nv)) (PreH9 : (nv <= 100000)) (PreH10 : (1 <= k)) (PreH11 : (k <= 1000000000)) (PreH12 : (DiameterDecision k second_dist b ok)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= k)) (PreH15 : ((0 : Int) <= center)) (PreH16 : (center < nv)) (PreH17 : (AncestorAfter second_parent b i center)) (PreH18 : (ok ≠ (0 : Int))) ,
  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** (intArray.full p nv second_parent)
  ** (intArray.full d nv second_dist)
|--
  “ (i >= k) ” &&
  “ (ok ≠ (0 : Int)) ” &&
  “ (BFSResult nv edges (0 : Int) first_parent first_dist a) ” &&
  “ (BFSResult nv edges a second_parent second_dist b) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (DegreePrefix nv edges (nv - 1) degree_data) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (DiameterDecision k second_dist b ok) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= k) ” &&
  “ ((0 : Int) <= center) ” &&
  “ (center < nv) ” &&
  “ (AncestorAfter second_parent b i center) ” &&
  “ (ok ≠ (0 : Int)) ”
  &&  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** (intArray.full p nv second_parent)
  ** (intArray.full d nv second_dist)

noncomputable def solver_entail_wit_11_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (ok : Int) (i : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : (i >= k)) (PreH2 : (ok ≠ (0 : Int))) (PreH3 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH4 : (BFSResult nv edges a second_parent second_dist b)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH8 : (ec = ((2 * nv) - 2))) (PreH9 : (1 <= nv)) (PreH10 : (nv <= 100000)) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (DiameterDecision k second_dist b ok)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= k)) (PreH16 : ((0 : Int) <= center)) (PreH17 : (center < nv)) (PreH18 : (AncestorAfter second_parent b i center)) (PreH19 : (ok ≠ (0 : Int))) ,
  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** (intArray.full p nv second_parent)
  ** (intArray.full d nv second_dist)
|--
  “ (i >= k) ” &&
  “ (ok ≠ (0 : Int)) ” &&
  “ (BFSResult nv edges (0 : Int) first_parent first_dist a) ” &&
  “ (BFSResult nv edges a second_parent second_dist b) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (DegreePrefix nv edges (nv - 1) degree_data) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (DiameterDecision k second_dist b ok) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= k) ” &&
  “ ((0 : Int) <= center) ” &&
  “ (center < nv) ” &&
  “ (AncestorAfter second_parent b i center) ” &&
  “ (ok ≠ (0 : Int)) ”
  &&  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** (intArray.full p nv second_parent)
  ** (intArray.full d nv second_dist)

noncomputable def solver_entail_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (ok : Int) (i : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : (i >= k)) (PreH2 : (ok ≠ (0 : Int))) (PreH3 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH4 : (BFSResult nv edges a second_parent second_dist b)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH8 : (ec = ((2 * nv) - 2))) (PreH9 : (1 <= nv)) (PreH10 : (nv <= 100000)) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (DiameterDecision k second_dist b ok)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= k)) (PreH16 : ((0 : Int) <= center)) (PreH17 : (center < nv)) (PreH18 : (AncestorAfter second_parent b i center)) (PreH19 : (ok ≠ (0 : Int))) ,
  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** (intArray.full p nv second_parent)
  ** (intArray.full d nv second_dist)
|--
  EX first_parent_2 : (List Int), EX first_dist_2 : (List Int), EX second_parent_2 : (List Int), EX second_dist_2 : (List Int), EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX deg_p_2 : Int, EX head_data_2 : (List Int), EX to_data_2 : (List Int), EX next_data_2 : (List Int), EX degree_data_2 : (List Int),
  “ (BFSResult nv edges (0 : Int) first_parent_2 first_dist_2 a) ” &&
  “ (BFSResult nv edges a second_parent_2 second_dist_2 b) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2) ” &&
  “ (DegreePrefix nv edges (nv - 1) degree_data_2) ” &&
  “ (ok = 1) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ ((0 : Int) <= center) ” &&
  “ (center < nv) ” &&
  “ (AncestorAfter second_parent_2 b k center) ” &&
  “ ((Znth b second_dist_2 (0 : Int)) = (2 * k)) ”
  &&  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p_2))
  ** (intArray.full head_p_2 nv head_data_2)
  ** (intArray.full to_p_2 ((2 * nv) - 2) to_data_2)
  ** (intArray.full next_p_2 ((2 * nv) - 2) next_data_2)
  ** (intArray.full deg_p_2 nv degree_data_2)
  ** (intArray.full_shape p nv)
  ** (intArray.full_shape d nv)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (k : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (ok : Int) (i : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : (i >= k)) (PreH2 : (ok ≠ (0 : Int))) (PreH3 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH4 : (BFSResult nv edges a second_parent second_dist b)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH8 : (ec = ((2 * nv) - 2))) (PreH9 : (1 <= nv)) (PreH10 : (nv <= 100000)) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (DiameterDecision k second_dist b ok)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= k)) (PreH16 : ((0 : Int) <= center)) (PreH17 : (center < nv)) (PreH18 : (AncestorAfter second_parent b i center)) (PreH19 : (ok ≠ (0 : Int))) ,
  (intArray.full p nv second_parent)
  ** (intArray.full d nv second_dist)
|--
  EX first_parent_2 : (List Int), EX first_dist_2 : (List Int), EX second_parent_2 : (List Int), EX second_dist_2 : (List Int),
  “ (BFSResult nv edges (0 : Int) first_parent_2 first_dist_2 a) ” &&
  “ (BFSResult nv edges a second_parent_2 second_dist_2 b) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (DegreePrefix nv edges (nv - 1) degree_data) ” &&
  “ (ok = 1) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ ((0 : Int) <= center) ” &&
  “ (center < nv) ” &&
  “ (AncestorAfter second_parent_2 b k center) ” &&
  “ ((Znth b second_dist_2 (0 : Int)) = (2 * k)) ”
  &&  (intArray.full_shape p nv)
  ** (intArray.full_shape d nv)
)

noncomputable def solver_entail_wit_13_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ok : Int) (ec : Int) (center : Int) (p : Int) (d : Int) (retval : Int) (parent_data : (List Int)) (dist_data : (List Int)) ,
forall (PreH1 : (BFSResult nv edges center parent_data dist_data retval)) (PreH2 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH3 : (BFSResult nv edges a second_parent second_dist b)) (PreH4 : (GraphPre nv edges)) (PreH5 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH6 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH7 : (ok = 1)) (PreH8 : (1 <= nv)) (PreH9 : (nv <= 100000)) (PreH10 : (1 <= k)) (PreH11 : (k <= 1000000000)) (PreH12 : (ec = ((2 * nv) - 2))) (PreH13 : ((0 : Int) <= center)) (PreH14 : (center < nv)) (PreH15 : (AncestorAfter second_parent b k center)) (PreH16 : ((Znth b second_dist (0 : Int)) = (2 * k))) ,
  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full p nv parent_data)
  ** (intArray.full d nv dist_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full deg_p nv degree_data)
|--
  EX first_parent_2 : (List Int), EX first_dist_2 : (List Int), EX second_parent_2 : (List Int), EX second_dist_2 : (List Int), EX center_parent : (List Int), EX center_dist : (List Int), EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX deg_p_2 : Int, EX head_data_2 : (List Int), EX to_data_2 : (List Int), EX next_data_2 : (List Int), EX degree_data_2 : (List Int),
  “ (BFSResult nv edges (0 : Int) first_parent_2 first_dist_2 a) ” &&
  “ (BFSResult nv edges a second_parent_2 second_dist_2 b) ” &&
  “ (GraphPre nv edges) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2) ” &&
  “ (DegreePrefix nv edges (nv - 1) degree_data_2) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= nv) ” &&
  “ (SolverDecision nv k edges second_parent_2 second_dist_2 b center center_parent center_dist degree_data_2 (0 : Int) ok) ”
  &&  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p_2))
  ** (intArray.full head_p_2 nv head_data_2)
  ** (intArray.full to_p_2 ((2 * nv) - 2) to_data_2)
  ** (intArray.full next_p_2 ((2 * nv) - 2) next_data_2)
  ** (intArray.full deg_p_2 nv degree_data_2)
  ** (intArray.full p nv center_parent)
  ** (intArray.full d nv center_dist)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (k : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ok : Int) (ec : Int) (center : Int) (retval : Int) (parent_data : (List Int)) (dist_data : (List Int)) ,
forall (PreH1 : (BFSResult nv edges center parent_data dist_data retval)) (PreH2 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH3 : (BFSResult nv edges a second_parent second_dist b)) (PreH4 : (GraphPre nv edges)) (PreH5 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH6 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH7 : (ok = 1)) (PreH8 : (1 <= nv)) (PreH9 : (nv <= 100000)) (PreH10 : (1 <= k)) (PreH11 : (k <= 1000000000)) (PreH12 : (ec = ((2 * nv) - 2))) (PreH13 : ((0 : Int) <= center)) (PreH14 : (center < nv)) (PreH15 : (AncestorAfter second_parent b k center)) (PreH16 : ((Znth b second_dist (0 : Int)) = (2 * k))) ,
  TT && emp 
|--
  EX second_parent_2 : (List Int), EX second_dist_2 : (List Int),
  “ (BFSResult nv edges a second_parent_2 second_dist_2 b) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= nv) ” &&
  “ (SolverDecision nv k edges second_parent_2 second_dist_2 b center parent_data dist_data degree_data (0 : Int) 1) ”
  &&  emp
)

noncomputable def solver_entail_wit_13_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (ok : Int) (i : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : (ok = (0 : Int))) (PreH2 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH3 : (BFSResult nv edges a second_parent second_dist b)) (PreH4 : (GraphPre nv edges)) (PreH5 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH6 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH7 : (ec = ((2 * nv) - 2))) (PreH8 : (1 <= nv)) (PreH9 : (nv <= 100000)) (PreH10 : (1 <= k)) (PreH11 : (k <= 1000000000)) (PreH12 : (DiameterDecision k second_dist b ok)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= k)) (PreH15 : ((0 : Int) <= center)) (PreH16 : (center < nv)) (PreH17 : (AncestorAfter second_parent b i center)) (PreH18 : (ok = (0 : Int))) ,
  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** (intArray.full p nv second_parent)
  ** (intArray.full d nv second_dist)
|--
  EX first_parent_2 : (List Int), EX first_dist_2 : (List Int), EX second_parent_2 : (List Int), EX second_dist_2 : (List Int), EX center_parent : (List Int), EX center_dist : (List Int), EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX deg_p_2 : Int, EX head_data_2 : (List Int), EX to_data_2 : (List Int), EX next_data_2 : (List Int), EX degree_data_2 : (List Int),
  “ (BFSResult nv edges (0 : Int) first_parent_2 first_dist_2 a) ” &&
  “ (BFSResult nv edges a second_parent_2 second_dist_2 b) ” &&
  “ (GraphPre nv edges) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2) ” &&
  “ (DegreePrefix nv edges (nv - 1) degree_data_2) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= nv) ” &&
  “ (SolverDecision nv k edges second_parent_2 second_dist_2 b center center_parent center_dist degree_data_2 (0 : Int) ok) ”
  &&  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p_2))
  ** (intArray.full head_p_2 nv head_data_2)
  ** (intArray.full to_p_2 ((2 * nv) - 2) to_data_2)
  ** (intArray.full next_p_2 ((2 * nv) - 2) next_data_2)
  ** (intArray.full deg_p_2 nv degree_data_2)
  ** (intArray.full p nv center_parent)
  ** (intArray.full d nv center_dist)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (k : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (ok : Int) (i : Int) (center : Int) ,
forall (PreH1 : (ok = (0 : Int))) (PreH2 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH3 : (BFSResult nv edges a second_parent second_dist b)) (PreH4 : (GraphPre nv edges)) (PreH5 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH6 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH7 : (ec = ((2 * nv) - 2))) (PreH8 : (1 <= nv)) (PreH9 : (nv <= 100000)) (PreH10 : (1 <= k)) (PreH11 : (k <= 1000000000)) (PreH12 : (DiameterDecision k second_dist b ok)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= k)) (PreH15 : ((0 : Int) <= center)) (PreH16 : (center < nv)) (PreH17 : (AncestorAfter second_parent b i center)) (PreH18 : (ok = (0 : Int))) ,
  TT && emp 
|--
  EX second_parent_2 : (List Int), EX second_dist_2 : (List Int),
  “ (BFSResult nv edges a second_parent_2 second_dist_2 b) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= nv) ” &&
  “ (SolverDecision nv k edges second_parent_2 second_dist_2 b center second_parent second_dist degree_data (0 : Int) (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_14_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : ((Znth v degree_data (0 : Int)) ≠ 1)) (PreH2 : ((Znth v center_dist (0 : Int)) = k)) (PreH3 : ((Znth v center_dist (0 : Int)) <= k)) (PreH4 : (v < nv)) (PreH5 : (ok ≠ (0 : Int))) (PreH6 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH7 : (BFSResult nv edges a second_parent second_dist b)) (PreH8 : (GraphPre nv edges)) (PreH9 : (1 <= k)) (PreH10 : (k <= 1000000000)) (PreH11 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH12 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH13 : (ec = ((2 * nv) - 2))) (PreH14 : ((0 : Int) <= v)) (PreH15 : (v <= nv)) (PreH16 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  (intArray.full deg_p nv degree_data)
  ** (intArray.full d nv center_dist)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full p nv center_parent)
|--
  EX first_parent_2 : (List Int), EX first_dist_2 : (List Int), EX second_parent_2 : (List Int), EX second_dist_2 : (List Int), EX center_parent_2 : (List Int), EX center_dist_2 : (List Int), EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX deg_p_2 : Int, EX head_data_2 : (List Int), EX to_data_2 : (List Int), EX next_data_2 : (List Int), EX degree_data_2 : (List Int),
  “ (BFSResult nv edges (0 : Int) first_parent_2 first_dist_2 a) ” &&
  “ (BFSResult nv edges a second_parent_2 second_dist_2 b) ” &&
  “ (GraphPre nv edges) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2) ” &&
  “ (DegreePrefix nv edges (nv - 1) degree_data_2) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ ((0 : Int) <= (v + 1)) ” &&
  “ ((v + 1) <= nv) ” &&
  “ (SolverDecision nv k edges second_parent_2 second_dist_2 b center center_parent_2 center_dist_2 degree_data_2 (v + 1) (0 : Int)) ”
  &&  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p_2))
  ** (intArray.full head_p_2 nv head_data_2)
  ** (intArray.full to_p_2 ((2 * nv) - 2) to_data_2)
  ** (intArray.full next_p_2 ((2 * nv) - 2) next_data_2)
  ** (intArray.full deg_p_2 nv degree_data_2)
  ** (intArray.full p nv center_parent_2)
  ** (intArray.full d nv center_dist_2)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (k : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) ,
forall (PreH1 : ((Znth v degree_data (0 : Int)) ≠ 1)) (PreH2 : ((Znth v center_dist (0 : Int)) = k)) (PreH3 : ((Znth v center_dist (0 : Int)) <= k)) (PreH4 : (v < nv)) (PreH5 : (ok ≠ (0 : Int))) (PreH6 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH7 : (BFSResult nv edges a second_parent second_dist b)) (PreH8 : (GraphPre nv edges)) (PreH9 : (1 <= k)) (PreH10 : (k <= 1000000000)) (PreH11 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH12 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH13 : (ec = ((2 * nv) - 2))) (PreH14 : ((0 : Int) <= v)) (PreH15 : (v <= nv)) (PreH16 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  TT && emp 
|--
  EX second_parent_2 : (List Int), EX second_dist_2 : (List Int),
  “ (BFSResult nv edges a second_parent_2 second_dist_2 b) ” &&
  “ ((0 : Int) <= (v + 1)) ” &&
  “ ((v + 1) <= nv) ” &&
  “ (SolverDecision nv (Znth v center_dist (0 : Int)) edges second_parent_2 second_dist_2 b center center_parent center_dist degree_data (v + 1) (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_14_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : ((Znth v center_dist (0 : Int)) > k)) (PreH2 : (v < nv)) (PreH3 : (ok ≠ (0 : Int))) (PreH4 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH5 : (BFSResult nv edges a second_parent second_dist b)) (PreH6 : (GraphPre nv edges)) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH10 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH11 : (ec = ((2 * nv) - 2))) (PreH12 : ((0 : Int) <= v)) (PreH13 : (v <= nv)) (PreH14 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  (intArray.full d nv center_dist)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** (intArray.full p nv center_parent)
|--
  EX first_parent_2 : (List Int), EX first_dist_2 : (List Int), EX second_parent_2 : (List Int), EX second_dist_2 : (List Int), EX center_parent_2 : (List Int), EX center_dist_2 : (List Int), EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX deg_p_2 : Int, EX head_data_2 : (List Int), EX to_data_2 : (List Int), EX next_data_2 : (List Int), EX degree_data_2 : (List Int),
  “ (BFSResult nv edges (0 : Int) first_parent_2 first_dist_2 a) ” &&
  “ (BFSResult nv edges a second_parent_2 second_dist_2 b) ” &&
  “ (GraphPre nv edges) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2) ” &&
  “ (DegreePrefix nv edges (nv - 1) degree_data_2) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ ((0 : Int) <= (v + 1)) ” &&
  “ ((v + 1) <= nv) ” &&
  “ (SolverDecision nv k edges second_parent_2 second_dist_2 b center center_parent_2 center_dist_2 degree_data_2 (v + 1) (0 : Int)) ”
  &&  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p_2))
  ** (intArray.full head_p_2 nv head_data_2)
  ** (intArray.full to_p_2 ((2 * nv) - 2) to_data_2)
  ** (intArray.full next_p_2 ((2 * nv) - 2) next_data_2)
  ** (intArray.full deg_p_2 nv degree_data_2)
  ** (intArray.full p nv center_parent_2)
  ** (intArray.full d nv center_dist_2)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (k : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) ,
forall (PreH1 : ((Znth v center_dist (0 : Int)) > k)) (PreH2 : (v < nv)) (PreH3 : (ok ≠ (0 : Int))) (PreH4 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH5 : (BFSResult nv edges a second_parent second_dist b)) (PreH6 : (GraphPre nv edges)) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH10 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH11 : (ec = ((2 * nv) - 2))) (PreH12 : ((0 : Int) <= v)) (PreH13 : (v <= nv)) (PreH14 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  TT && emp 
|--
  EX second_parent_2 : (List Int), EX second_dist_2 : (List Int),
  “ (BFSResult nv edges a second_parent_2 second_dist_2 b) ” &&
  “ ((0 : Int) <= (v + 1)) ” &&
  “ ((v + 1) <= nv) ” &&
  “ (SolverDecision nv k edges second_parent_2 second_dist_2 b center center_parent center_dist degree_data (v + 1) (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_14_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : ((Znth v degree_data (0 : Int)) < 3)) (PreH2 : (v = center)) (PreH3 : ((Znth v center_dist (0 : Int)) < k)) (PreH4 : ((Znth v center_dist (0 : Int)) ≠ k)) (PreH5 : ((Znth v center_dist (0 : Int)) <= k)) (PreH6 : (v < nv)) (PreH7 : (ok ≠ (0 : Int))) (PreH8 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH9 : (BFSResult nv edges a second_parent second_dist b)) (PreH10 : (GraphPre nv edges)) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH14 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH15 : (ec = ((2 * nv) - 2))) (PreH16 : ((0 : Int) <= v)) (PreH17 : (v <= nv)) (PreH18 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  (intArray.full deg_p nv degree_data)
  ** (intArray.full d nv center_dist)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full p nv center_parent)
|--
  EX first_parent_2 : (List Int), EX first_dist_2 : (List Int), EX second_parent_2 : (List Int), EX second_dist_2 : (List Int), EX center_parent_2 : (List Int), EX center_dist_2 : (List Int), EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX deg_p_2 : Int, EX head_data_2 : (List Int), EX to_data_2 : (List Int), EX next_data_2 : (List Int), EX degree_data_2 : (List Int),
  “ (BFSResult nv edges (0 : Int) first_parent_2 first_dist_2 a) ” &&
  “ (BFSResult nv edges a second_parent_2 second_dist_2 b) ” &&
  “ (GraphPre nv edges) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2) ” &&
  “ (DegreePrefix nv edges (nv - 1) degree_data_2) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ ((0 : Int) <= (v + 1)) ” &&
  “ ((v + 1) <= nv) ” &&
  “ (SolverDecision nv k edges second_parent_2 second_dist_2 b center center_parent_2 center_dist_2 degree_data_2 (v + 1) (0 : Int)) ”
  &&  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p_2))
  ** (intArray.full head_p_2 nv head_data_2)
  ** (intArray.full to_p_2 ((2 * nv) - 2) to_data_2)
  ** (intArray.full next_p_2 ((2 * nv) - 2) next_data_2)
  ** (intArray.full deg_p_2 nv degree_data_2)
  ** (intArray.full p nv center_parent_2)
  ** (intArray.full d nv center_dist_2)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (k : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) ,
forall (PreH1 : ((Znth v degree_data (0 : Int)) < 3)) (PreH2 : (v = center)) (PreH3 : ((Znth v center_dist (0 : Int)) < k)) (PreH4 : ((Znth v center_dist (0 : Int)) ≠ k)) (PreH5 : ((Znth v center_dist (0 : Int)) <= k)) (PreH6 : (v < nv)) (PreH7 : (ok ≠ (0 : Int))) (PreH8 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH9 : (BFSResult nv edges a second_parent second_dist b)) (PreH10 : (GraphPre nv edges)) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH14 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH15 : (ec = ((2 * nv) - 2))) (PreH16 : ((0 : Int) <= v)) (PreH17 : (v <= nv)) (PreH18 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  TT && emp 
|--
  EX second_parent_2 : (List Int), EX second_dist_2 : (List Int),
  “ (BFSResult nv edges a second_parent_2 second_dist_2 b) ” &&
  “ ((0 : Int) <= (center + 1)) ” &&
  “ ((center + 1) <= nv) ” &&
  “ (SolverDecision nv k edges second_parent_2 second_dist_2 b center center_parent center_dist degree_data (center + 1) (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_14_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : ((Znth v degree_data (0 : Int)) < 4)) (PreH2 : (v ≠ center)) (PreH3 : (v ≠ center)) (PreH4 : ((Znth v center_dist (0 : Int)) < k)) (PreH5 : ((Znth v center_dist (0 : Int)) ≠ k)) (PreH6 : ((Znth v center_dist (0 : Int)) <= k)) (PreH7 : (v < nv)) (PreH8 : (ok ≠ (0 : Int))) (PreH9 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH10 : (BFSResult nv edges a second_parent second_dist b)) (PreH11 : (GraphPre nv edges)) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH16 : (ec = ((2 * nv) - 2))) (PreH17 : ((0 : Int) <= v)) (PreH18 : (v <= nv)) (PreH19 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  (intArray.full deg_p nv degree_data)
  ** (intArray.full d nv center_dist)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full p nv center_parent)
|--
  EX first_parent_2 : (List Int), EX first_dist_2 : (List Int), EX second_parent_2 : (List Int), EX second_dist_2 : (List Int), EX center_parent_2 : (List Int), EX center_dist_2 : (List Int), EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX deg_p_2 : Int, EX head_data_2 : (List Int), EX to_data_2 : (List Int), EX next_data_2 : (List Int), EX degree_data_2 : (List Int),
  “ (BFSResult nv edges (0 : Int) first_parent_2 first_dist_2 a) ” &&
  “ (BFSResult nv edges a second_parent_2 second_dist_2 b) ” &&
  “ (GraphPre nv edges) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2) ” &&
  “ (DegreePrefix nv edges (nv - 1) degree_data_2) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ ((0 : Int) <= (v + 1)) ” &&
  “ ((v + 1) <= nv) ” &&
  “ (SolverDecision nv k edges second_parent_2 second_dist_2 b center center_parent_2 center_dist_2 degree_data_2 (v + 1) (0 : Int)) ”
  &&  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p_2))
  ** (intArray.full head_p_2 nv head_data_2)
  ** (intArray.full to_p_2 ((2 * nv) - 2) to_data_2)
  ** (intArray.full next_p_2 ((2 * nv) - 2) next_data_2)
  ** (intArray.full deg_p_2 nv degree_data_2)
  ** (intArray.full p nv center_parent_2)
  ** (intArray.full d nv center_dist_2)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (k : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) ,
forall (PreH1 : ((Znth v degree_data (0 : Int)) < 4)) (PreH2 : (v ≠ center)) (PreH3 : (v ≠ center)) (PreH4 : ((Znth v center_dist (0 : Int)) < k)) (PreH5 : ((Znth v center_dist (0 : Int)) ≠ k)) (PreH6 : ((Znth v center_dist (0 : Int)) <= k)) (PreH7 : (v < nv)) (PreH8 : (ok ≠ (0 : Int))) (PreH9 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH10 : (BFSResult nv edges a second_parent second_dist b)) (PreH11 : (GraphPre nv edges)) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH16 : (ec = ((2 * nv) - 2))) (PreH17 : ((0 : Int) <= v)) (PreH18 : (v <= nv)) (PreH19 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  TT && emp 
|--
  EX second_parent_2 : (List Int), EX second_dist_2 : (List Int),
  “ (BFSResult nv edges a second_parent_2 second_dist_2 b) ” &&
  “ ((0 : Int) <= (v + 1)) ” &&
  “ ((v + 1) <= nv) ” &&
  “ (SolverDecision nv k edges second_parent_2 second_dist_2 b center center_parent center_dist degree_data (v + 1) (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_14_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : ((Znth v degree_data (0 : Int)) >= 4)) (PreH2 : (v ≠ center)) (PreH3 : (v ≠ center)) (PreH4 : ((Znth v center_dist (0 : Int)) < k)) (PreH5 : ((Znth v center_dist (0 : Int)) ≠ k)) (PreH6 : ((Znth v center_dist (0 : Int)) <= k)) (PreH7 : (v < nv)) (PreH8 : (ok ≠ (0 : Int))) (PreH9 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH10 : (BFSResult nv edges a second_parent second_dist b)) (PreH11 : (GraphPre nv edges)) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH16 : (ec = ((2 * nv) - 2))) (PreH17 : ((0 : Int) <= v)) (PreH18 : (v <= nv)) (PreH19 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  (intArray.full deg_p nv degree_data)
  ** (intArray.full d nv center_dist)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full p nv center_parent)
|--
  EX first_parent_2 : (List Int), EX first_dist_2 : (List Int), EX second_parent_2 : (List Int), EX second_dist_2 : (List Int), EX center_parent_2 : (List Int), EX center_dist_2 : (List Int), EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX deg_p_2 : Int, EX head_data_2 : (List Int), EX to_data_2 : (List Int), EX next_data_2 : (List Int), EX degree_data_2 : (List Int),
  “ (BFSResult nv edges (0 : Int) first_parent_2 first_dist_2 a) ” &&
  “ (BFSResult nv edges a second_parent_2 second_dist_2 b) ” &&
  “ (GraphPre nv edges) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2) ” &&
  “ (DegreePrefix nv edges (nv - 1) degree_data_2) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ ((0 : Int) <= (v + 1)) ” &&
  “ ((v + 1) <= nv) ” &&
  “ (SolverDecision nv k edges second_parent_2 second_dist_2 b center center_parent_2 center_dist_2 degree_data_2 (v + 1) ok) ”
  &&  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p_2))
  ** (intArray.full head_p_2 nv head_data_2)
  ** (intArray.full to_p_2 ((2 * nv) - 2) to_data_2)
  ** (intArray.full next_p_2 ((2 * nv) - 2) next_data_2)
  ** (intArray.full deg_p_2 nv degree_data_2)
  ** (intArray.full p nv center_parent_2)
  ** (intArray.full d nv center_dist_2)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (k : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) ,
forall (PreH1 : ((Znth v degree_data (0 : Int)) >= 4)) (PreH2 : (v ≠ center)) (PreH3 : (v ≠ center)) (PreH4 : ((Znth v center_dist (0 : Int)) < k)) (PreH5 : ((Znth v center_dist (0 : Int)) ≠ k)) (PreH6 : ((Znth v center_dist (0 : Int)) <= k)) (PreH7 : (v < nv)) (PreH8 : (ok ≠ (0 : Int))) (PreH9 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH10 : (BFSResult nv edges a second_parent second_dist b)) (PreH11 : (GraphPre nv edges)) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH16 : (ec = ((2 * nv) - 2))) (PreH17 : ((0 : Int) <= v)) (PreH18 : (v <= nv)) (PreH19 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  TT && emp 
|--
  EX second_parent_2 : (List Int), EX second_dist_2 : (List Int),
  “ (BFSResult nv edges a second_parent_2 second_dist_2 b) ” &&
  “ ((0 : Int) <= (v + 1)) ” &&
  “ ((v + 1) <= nv) ” &&
  “ (SolverDecision nv k edges second_parent_2 second_dist_2 b center center_parent center_dist degree_data (v + 1) ok) ”
  &&  emp
)

noncomputable def solver_entail_wit_14_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : (v = center)) (PreH2 : ((Znth v degree_data (0 : Int)) >= 3)) (PreH3 : (v = center)) (PreH4 : ((Znth v center_dist (0 : Int)) < k)) (PreH5 : ((Znth v center_dist (0 : Int)) ≠ k)) (PreH6 : ((Znth v center_dist (0 : Int)) <= k)) (PreH7 : (v < nv)) (PreH8 : (ok ≠ (0 : Int))) (PreH9 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH10 : (BFSResult nv edges a second_parent second_dist b)) (PreH11 : (GraphPre nv edges)) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH16 : (ec = ((2 * nv) - 2))) (PreH17 : ((0 : Int) <= v)) (PreH18 : (v <= nv)) (PreH19 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  (intArray.full deg_p nv degree_data)
  ** (intArray.full d nv center_dist)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full p nv center_parent)
|--
  EX first_parent_2 : (List Int), EX first_dist_2 : (List Int), EX second_parent_2 : (List Int), EX second_dist_2 : (List Int), EX center_parent_2 : (List Int), EX center_dist_2 : (List Int), EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX deg_p_2 : Int, EX head_data_2 : (List Int), EX to_data_2 : (List Int), EX next_data_2 : (List Int), EX degree_data_2 : (List Int),
  “ (BFSResult nv edges (0 : Int) first_parent_2 first_dist_2 a) ” &&
  “ (BFSResult nv edges a second_parent_2 second_dist_2 b) ” &&
  “ (GraphPre nv edges) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2) ” &&
  “ (DegreePrefix nv edges (nv - 1) degree_data_2) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ ((0 : Int) <= (v + 1)) ” &&
  “ ((v + 1) <= nv) ” &&
  “ (SolverDecision nv k edges second_parent_2 second_dist_2 b center center_parent_2 center_dist_2 degree_data_2 (v + 1) ok) ”
  &&  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p_2))
  ** (intArray.full head_p_2 nv head_data_2)
  ** (intArray.full to_p_2 ((2 * nv) - 2) to_data_2)
  ** (intArray.full next_p_2 ((2 * nv) - 2) next_data_2)
  ** (intArray.full deg_p_2 nv degree_data_2)
  ** (intArray.full p nv center_parent_2)
  ** (intArray.full d nv center_dist_2)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (k : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) ,
forall (PreH1 : (v = center)) (PreH2 : ((Znth v degree_data (0 : Int)) >= 3)) (PreH3 : (v = center)) (PreH4 : ((Znth v center_dist (0 : Int)) < k)) (PreH5 : ((Znth v center_dist (0 : Int)) ≠ k)) (PreH6 : ((Znth v center_dist (0 : Int)) <= k)) (PreH7 : (v < nv)) (PreH8 : (ok ≠ (0 : Int))) (PreH9 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH10 : (BFSResult nv edges a second_parent second_dist b)) (PreH11 : (GraphPre nv edges)) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH16 : (ec = ((2 * nv) - 2))) (PreH17 : ((0 : Int) <= v)) (PreH18 : (v <= nv)) (PreH19 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  TT && emp 
|--
  EX second_parent_2 : (List Int), EX second_dist_2 : (List Int),
  “ (BFSResult nv edges a second_parent_2 second_dist_2 b) ” &&
  “ ((0 : Int) <= (center + 1)) ” &&
  “ ((center + 1) <= nv) ” &&
  “ (SolverDecision nv k edges second_parent_2 second_dist_2 b center center_parent center_dist degree_data (center + 1) ok) ”
  &&  emp
)

noncomputable def solver_entail_wit_14_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : ((Znth v center_dist (0 : Int)) >= k)) (PreH2 : ((Znth v degree_data (0 : Int)) = 1)) (PreH3 : ((Znth v center_dist (0 : Int)) = k)) (PreH4 : ((Znth v center_dist (0 : Int)) <= k)) (PreH5 : (v < nv)) (PreH6 : (ok ≠ (0 : Int))) (PreH7 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH8 : (BFSResult nv edges a second_parent second_dist b)) (PreH9 : (GraphPre nv edges)) (PreH10 : (1 <= k)) (PreH11 : (k <= 1000000000)) (PreH12 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH13 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH14 : (ec = ((2 * nv) - 2))) (PreH15 : ((0 : Int) <= v)) (PreH16 : (v <= nv)) (PreH17 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  (intArray.full d nv center_dist)
  ** (intArray.full deg_p nv degree_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full p nv center_parent)
|--
  EX first_parent_2 : (List Int), EX first_dist_2 : (List Int), EX second_parent_2 : (List Int), EX second_dist_2 : (List Int), EX center_parent_2 : (List Int), EX center_dist_2 : (List Int), EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX deg_p_2 : Int, EX head_data_2 : (List Int), EX to_data_2 : (List Int), EX next_data_2 : (List Int), EX degree_data_2 : (List Int),
  “ (BFSResult nv edges (0 : Int) first_parent_2 first_dist_2 a) ” &&
  “ (BFSResult nv edges a second_parent_2 second_dist_2 b) ” &&
  “ (GraphPre nv edges) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2) ” &&
  “ (DegreePrefix nv edges (nv - 1) degree_data_2) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ ((0 : Int) <= (v + 1)) ” &&
  “ ((v + 1) <= nv) ” &&
  “ (SolverDecision nv k edges second_parent_2 second_dist_2 b center center_parent_2 center_dist_2 degree_data_2 (v + 1) ok) ”
  &&  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p_2))
  ** (intArray.full head_p_2 nv head_data_2)
  ** (intArray.full to_p_2 ((2 * nv) - 2) to_data_2)
  ** (intArray.full next_p_2 ((2 * nv) - 2) next_data_2)
  ** (intArray.full deg_p_2 nv degree_data_2)
  ** (intArray.full p nv center_parent_2)
  ** (intArray.full d nv center_dist_2)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (k : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) ,
forall (PreH1 : ((Znth v center_dist (0 : Int)) >= k)) (PreH2 : ((Znth v degree_data (0 : Int)) = 1)) (PreH3 : ((Znth v center_dist (0 : Int)) = k)) (PreH4 : ((Znth v center_dist (0 : Int)) <= k)) (PreH5 : (v < nv)) (PreH6 : (ok ≠ (0 : Int))) (PreH7 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH8 : (BFSResult nv edges a second_parent second_dist b)) (PreH9 : (GraphPre nv edges)) (PreH10 : (1 <= k)) (PreH11 : (k <= 1000000000)) (PreH12 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH13 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH14 : (ec = ((2 * nv) - 2))) (PreH15 : ((0 : Int) <= v)) (PreH16 : (v <= nv)) (PreH17 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  TT && emp 
|--
  EX second_parent_2 : (List Int), EX second_dist_2 : (List Int),
  “ (BFSResult nv edges a second_parent_2 second_dist_2 b) ” &&
  “ ((0 : Int) <= (v + 1)) ” &&
  “ ((v + 1) <= nv) ” &&
  “ (SolverDecision nv (Znth v center_dist (0 : Int)) edges second_parent_2 second_dist_2 b center center_parent center_dist degree_data (v + 1) ok) ”
  &&  emp
)

noncomputable def solver_entail_wit_15_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : (ok = (0 : Int))) (PreH2 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH3 : (BFSResult nv edges a second_parent second_dist b)) (PreH4 : (GraphPre nv edges)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH8 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH9 : (ec = ((2 * nv) - 2))) (PreH10 : ((0 : Int) <= v)) (PreH11 : (v <= nv)) (PreH12 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** (intArray.full p nv center_parent)
  ** (intArray.full d nv center_dist)
|--
  EX first_parent_2 : (List Int), EX first_dist_2 : (List Int), EX second_parent_2 : (List Int), EX second_dist_2 : (List Int), EX center_parent_2 : (List Int), EX center_dist_2 : (List Int), EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX deg_p_2 : Int, EX head_data_2 : (List Int), EX to_data_2 : (List Int), EX next_data_2 : (List Int), EX degree_data_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (GraphPre nv edges) ” &&
  “ (SolverCertificate nv k edges first_parent_2 first_dist_2 a second_parent_2 second_dist_2 b center center_parent_2 center_dist_2 degree_data_2 ok) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2) ”
  &&  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p_2))
  ** (intArray.full head_p_2 nv head_data_2)
  ** (intArray.full to_p_2 ((2 * nv) - 2) to_data_2)
  ** (intArray.full next_p_2 ((2 * nv) - 2) next_data_2)
  ** (intArray.full deg_p_2 nv degree_data_2)
  ** (intArray.full p nv center_parent_2)
  ** (intArray.full d nv center_dist_2)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (k : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) ,
forall (PreH1 : (ok = (0 : Int))) (PreH2 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH3 : (BFSResult nv edges a second_parent second_dist b)) (PreH4 : (GraphPre nv edges)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH8 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH9 : (ec = ((2 * nv) - 2))) (PreH10 : ((0 : Int) <= v)) (PreH11 : (v <= nv)) (PreH12 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  TT && emp 
|--
  EX first_parent_2 : (List Int), EX first_dist_2 : (List Int), EX second_parent_2 : (List Int), EX second_dist_2 : (List Int),
  “ (SolverCertificate nv k edges first_parent_2 first_dist_2 a second_parent_2 second_dist_2 b center center_parent center_dist degree_data (0 : Int)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_15_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : (v >= nv)) (PreH2 : (ok ≠ (0 : Int))) (PreH3 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH4 : (BFSResult nv edges a second_parent second_dist b)) (PreH5 : (GraphPre nv edges)) (PreH6 : (1 <= k)) (PreH7 : (k <= 1000000000)) (PreH8 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH9 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH10 : (ec = ((2 * nv) - 2))) (PreH11 : ((0 : Int) <= v)) (PreH12 : (v <= nv)) (PreH13 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** (intArray.full p nv center_parent)
  ** (intArray.full d nv center_dist)
|--
  EX first_parent_2 : (List Int), EX first_dist_2 : (List Int), EX second_parent_2 : (List Int), EX second_dist_2 : (List Int), EX center_parent_2 : (List Int), EX center_dist_2 : (List Int), EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX deg_p_2 : Int, EX head_data_2 : (List Int), EX to_data_2 : (List Int), EX next_data_2 : (List Int), EX degree_data_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (GraphPre nv edges) ” &&
  “ (SolverCertificate nv k edges first_parent_2 first_dist_2 a second_parent_2 second_dist_2 b center center_parent_2 center_dist_2 degree_data_2 ok) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2) ”
  &&  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p_2))
  ** (intArray.full head_p_2 nv head_data_2)
  ** (intArray.full to_p_2 ((2 * nv) - 2) to_data_2)
  ** (intArray.full next_p_2 ((2 * nv) - 2) next_data_2)
  ** (intArray.full deg_p_2 nv degree_data_2)
  ** (intArray.full p nv center_parent_2)
  ** (intArray.full d nv center_dist_2)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (k : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) ,
forall (PreH1 : (v >= nv)) (PreH2 : (ok ≠ (0 : Int))) (PreH3 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH4 : (BFSResult nv edges a second_parent second_dist b)) (PreH5 : (GraphPre nv edges)) (PreH6 : (1 <= k)) (PreH7 : (k <= 1000000000)) (PreH8 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH9 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH10 : (ec = ((2 * nv) - 2))) (PreH11 : ((0 : Int) <= v)) (PreH12 : (v <= nv)) (PreH13 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  TT && emp 
|--
  EX first_parent_2 : (List Int), EX first_dist_2 : (List Int), EX second_parent_2 : (List Int), EX second_dist_2 : (List Int),
  “ (SolverCertificate nv k edges first_parent_2 first_dist_2 a second_parent_2 second_dist_2 b center center_parent center_dist degree_data ok) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok) ”
  &&  emp
)

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (ec : Int) (ok : Int) (center : Int) (b : Int) (a : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (ec = ((2 * nv) - 2))) (PreH4 : (GraphPre nv edges)) (PreH5 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok)) (PreH6 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
|--
  EX head_after : Int, EX to_after : Int, EX next_after : Int, EX deg_after : Int,
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok) ”
  &&  (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_after))
  ** ((( &( "to" ) )) # Ptr |-> (to_after))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_after))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_after))
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (ec : Int) (ok : Int) (center : Int) (b : Int) (a : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (ec = ((2 * nv) - 2))) (PreH4 : (GraphPre nv edges)) (PreH5 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok)) (PreH6 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
|--
  (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
)

noncomputable def solver_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (ec : Int) (ok : Int) (center : Int) (b : Int) (a : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (ec = ((2 * nv) - 2))) (PreH4 : (GraphPre nv edges)) (PreH5 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok)) (PreH6 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
|--
  (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (head_before : Int) (to_before : Int) (next_before : Int) (deg_before : Int) (nn : Int) (k : Int) (eu : Int) (ev : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (1 <= nv)) (PreH2 : (nv <= 100000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (((@Zlength (Int × Int)) (edges)) = (nv - 1))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> ((((1 <= ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i edges __default))) <= nv)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i edges __default))) <= nv)))) (PreH7 : (Pre nv k edges)) (PreH8 : (nn = nv)) (PreH9 : (((@Zlength Int) (eu_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH10 : (((@Zlength Int) (ev_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth i edges __default))) - 1)) ∧ ((Znth i ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth i edges __default))) - 1))))) ,
  (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "head" ) )) # Ptr |-> (head_before))
  ** ((( &( "to" ) )) # Ptr |-> (to_before))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_before))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_before))
|--
  “ ((0 : Int) <= nv) ” &&
  “ ((nn * sizeof(INT)) = (nv * sizeof(INT))) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (((@Zlength (Int × Int)) (edges)) = (nv - 1)) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> ((((1 <= ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i edges __default))) <= nv)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i edges __default))) <= nv))) ” &&
  “ (Pre nv k edges) ” &&
  “ (nn = nv) ” &&
  “ (((@Zlength Int) (eu_data)) = ((@Zlength (Int × Int)) (edges))) ” &&
  “ (((@Zlength Int) (ev_data)) = ((@Zlength (Int × Int)) (edges))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth i edges __default))) - 1)) ∧ ((Znth i ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth i edges __default))) - 1)))) ”
  &&  (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "head" ) )) # Ptr |-> (head_before))
  ** ((( &( "to" ) )) # Ptr |-> (to_before))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_before))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_before))

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (to_before : Int) (next_before : Int) (deg_before : Int) (nn : Int) (k : Int) (eu : Int) (ev : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (((@Zlength (Int × Int)) (edges)) = (nv - 1))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> ((((1 <= ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i edges __default))) <= nv)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i edges __default))) <= nv)))) (PreH8 : (Pre nv k edges)) (PreH9 : (nn = nv)) (PreH10 : (((@Zlength Int) (eu_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH11 : (((@Zlength Int) (ev_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth i edges __default))) - 1)) ∧ ((Znth i ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth i edges __default))) - 1))))) ,
  (intArray.undef_full retval nv)
  ** (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "head" ) )) # Ptr |-> (retval))
  ** ((( &( "to" ) )) # Ptr |-> (to_before))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_before))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_before))
|--
  “ ((0 : Int) <= nv) ” &&
  “ (nn = nv) ” &&
  “ (sizeof(INT) = sizeof(INT)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (((@Zlength (Int × Int)) (edges)) = (nv - 1)) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> ((((1 <= ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i edges __default))) <= nv)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i edges __default))) <= nv))) ” &&
  “ (Pre nv k edges) ” &&
  “ (nn = nv) ” &&
  “ (((@Zlength Int) (eu_data)) = ((@Zlength (Int × Int)) (edges))) ” &&
  “ (((@Zlength Int) (ev_data)) = ((@Zlength (Int × Int)) (edges))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth i edges __default))) - 1)) ∧ ((Znth i ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth i edges __default))) - 1)))) ”
  &&  (intArray.undef_full retval nv)
  ** (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "head" ) )) # Ptr |-> (retval))
  ** ((( &( "to" ) )) # Ptr |-> (to_before))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_before))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_before))

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (to_before : Int) (next_before : Int) (nn : Int) (k : Int) (eu : Int) (ev : Int) (retval : Int) (retval_2 : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength (Int × Int)) (edges)) = (nv - 1))) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> ((((1 <= ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i edges __default))) <= nv)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i edges __default))) <= nv)))) (PreH9 : (Pre nv k edges)) (PreH10 : (nn = nv)) (PreH11 : (((@Zlength Int) (eu_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH12 : (((@Zlength Int) (ev_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth i edges __default))) - 1)) ∧ ((Znth i ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth i edges __default))) - 1))))) ,
  (intArray.full retval_2 nv ((@repeat_Z Int) ((0 : Int)) (nv)))
  ** (intArray.undef_full retval nv)
  ** (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "head" ) )) # Ptr |-> (retval))
  ** ((( &( "to" ) )) # Ptr |-> (to_before))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_before))
  ** ((( &( "deg" ) )) # Ptr |-> (retval_2))
|--
  “ ((0 : Int) <= ((2 * nv) - 2)) ” &&
  “ ((((2 * nn) - 2) * sizeof(INT)) = (((2 * nv) - 2) * sizeof(INT))) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (((@Zlength (Int × Int)) (edges)) = (nv - 1)) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> ((((1 <= ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i edges __default))) <= nv)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i edges __default))) <= nv))) ” &&
  “ (Pre nv k edges) ” &&
  “ (nn = nv) ” &&
  “ (((@Zlength Int) (eu_data)) = ((@Zlength (Int × Int)) (edges))) ” &&
  “ (((@Zlength Int) (ev_data)) = ((@Zlength (Int × Int)) (edges))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth i edges __default))) - 1)) ∧ ((Znth i ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth i edges __default))) - 1)))) ”
  &&  (intArray.full retval_2 nv ((@repeat_Z Int) ((0 : Int)) (nv)))
  ** (intArray.undef_full retval nv)
  ** (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "head" ) )) # Ptr |-> (retval))
  ** ((( &( "to" ) )) # Ptr |-> (to_before))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_before))
  ** ((( &( "deg" ) )) # Ptr |-> (retval_2))

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (next_before : Int) (nn : Int) (k : Int) (eu : Int) (ev : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : (retval ≠ (0 : Int))) (PreH4 : (1 <= nv)) (PreH5 : (nv <= 100000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 1000000000)) (PreH8 : (((@Zlength (Int × Int)) (edges)) = (nv - 1))) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> ((((1 <= ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i edges __default))) <= nv)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i edges __default))) <= nv)))) (PreH10 : (Pre nv k edges)) (PreH11 : (nn = nv)) (PreH12 : (((@Zlength Int) (eu_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH13 : (((@Zlength Int) (ev_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH14 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth i edges __default))) - 1)) ∧ ((Znth i ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth i edges __default))) - 1))))) ,
  (intArray.undef_full retval_3 ((2 * nv) - 2))
  ** (intArray.full retval_2 nv ((@repeat_Z Int) ((0 : Int)) (nv)))
  ** (intArray.undef_full retval nv)
  ** (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "head" ) )) # Ptr |-> (retval))
  ** ((( &( "to" ) )) # Ptr |-> (retval_3))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_before))
  ** ((( &( "deg" ) )) # Ptr |-> (retval_2))
|--
  “ ((0 : Int) <= ((2 * nv) - 2)) ” &&
  “ ((((2 * nn) - 2) * sizeof(INT)) = (((2 * nv) - 2) * sizeof(INT))) ” &&
  “ (retval_3 ≠ (0 : Int)) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (((@Zlength (Int × Int)) (edges)) = (nv - 1)) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> ((((1 <= ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i edges __default))) <= nv)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i edges __default))) <= nv))) ” &&
  “ (Pre nv k edges) ” &&
  “ (nn = nv) ” &&
  “ (((@Zlength Int) (eu_data)) = ((@Zlength (Int × Int)) (edges))) ” &&
  “ (((@Zlength Int) (ev_data)) = ((@Zlength (Int × Int)) (edges))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth i edges __default))) - 1)) ∧ ((Znth i ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth i edges __default))) - 1)))) ”
  &&  (intArray.undef_full retval_3 ((2 * nv) - 2))
  ** (intArray.full retval_2 nv ((@repeat_Z Int) ((0 : Int)) (nv)))
  ** (intArray.undef_full retval nv)
  ** (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "head" ) )) # Ptr |-> (retval))
  ** ((( &( "to" ) )) # Ptr |-> (retval_3))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_before))
  ** ((( &( "deg" ) )) # Ptr |-> (retval_2))

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_init : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : (GraphPre nv edges)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= nv)) (PreH10 : (((@Zlength Int) (head_init)) = i)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < i)) -> ((Znth q head_init (0 : Int)) = (-1)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.seg head_p (0 : Int) i head_init)
  ** (intArray.undef_seg head_p i nv)
  ** (intArray.undef_full to_p ((2 * nv) - 2))
  ** (intArray.undef_full next_p ((2 * nv) - 2))
  ** (intArray.full deg_p nv ((@repeat_Z Int) ((0 : Int)) (nv)))
|--
  “ (i < nv) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre nv k edges) ” &&
  “ (GraphPre nv edges) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= nv) ” &&
  “ (((@Zlength Int) (head_init)) = i) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < i)) -> ((Znth q head_init (0 : Int)) = (-1))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1)))) ”
  &&  (((head_p + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg head_p (i + 1) nv)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.seg head_p (0 : Int) i head_init)
  ** (intArray.undef_full to_p ((2 * nv) - 2))
  ** (intArray.undef_full next_p ((2 * nv) - 2))
  ** (intArray.full deg_p nv ((@repeat_Z Int) ((0 : Int)) (nv)))

noncomputable def solver_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (degree_data : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (nv - 1))) (PreH9 : (ec = (2 * i))) (PreH10 : (((@Zlength Int) (head_data)) = nv)) (PreH11 : (((@Zlength Int) (to_done)) = ec)) (PreH12 : (((@Zlength Int) (next_done)) = ec)) (PreH13 : (((@Zlength Int) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH15 : (DegreePrefix nv edges i degree_data)) (PreH16 : forall (index : Int), (CurrentEdgeFresh edges index)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.seg to_p (0 : Int) ec to_done)
  ** (intArray.undef_seg to_p ec ((2 * nv) - 2))
  ** (intArray.seg next_p (0 : Int) ec next_done)
  ** (intArray.undef_seg next_p ec ((2 * nv) - 2))
  ** (intArray.full deg_p nv degree_data)
|--
  “ ((i + 1) < nv) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre nv k edges) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (nv - 1)) ” &&
  “ (ec = (2 * i)) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ (((@Zlength Int) (to_done)) = ec) ” &&
  “ (((@Zlength Int) (next_done)) = ec) ” &&
  “ (((@Zlength Int) (degree_data)) = nv) ” &&
  “ (AdjacencyBuildState nv edges i head_data to_done next_done) ” &&
  “ (DegreePrefix nv edges i degree_data) ” &&
  “ forall (index : Int), (CurrentEdgeFresh edges index) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1)))) ”
  &&  (((ev + (i * sizeof(INT)))) # Int |-> ((Znth i ev_data (0 : Int))))
  ** (intArray.missing_i ev i (0 : Int) (nv - 1) ev_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.seg to_p (0 : Int) ec to_done)
  ** (intArray.undef_seg to_p ec ((2 * nv) - 2))
  ** (intArray.seg next_p (0 : Int) ec next_done)
  ** (intArray.undef_seg next_p ec ((2 * nv) - 2))
  ** (intArray.full deg_p nv degree_data)

noncomputable def solver_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (degree_data : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (nv - 1))) (PreH9 : (ec = (2 * i))) (PreH10 : (((@Zlength Int) (head_data)) = nv)) (PreH11 : (((@Zlength Int) (to_done)) = ec)) (PreH12 : (((@Zlength Int) (next_done)) = ec)) (PreH13 : (((@Zlength Int) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH15 : (DegreePrefix nv edges i degree_data)) (PreH16 : forall (index : Int), (CurrentEdgeFresh edges index)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.seg to_p (0 : Int) ec to_done)
  ** (intArray.undef_seg to_p ec ((2 * nv) - 2))
  ** (intArray.seg next_p (0 : Int) ec next_done)
  ** (intArray.undef_seg next_p ec ((2 * nv) - 2))
  ** (intArray.full deg_p nv degree_data)
|--
  “ ((i + 1) < nv) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre nv k edges) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (nv - 1)) ” &&
  “ (ec = (2 * i)) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ (((@Zlength Int) (to_done)) = ec) ” &&
  “ (((@Zlength Int) (next_done)) = ec) ” &&
  “ (((@Zlength Int) (degree_data)) = nv) ” &&
  “ (AdjacencyBuildState nv edges i head_data to_done next_done) ” &&
  “ (DegreePrefix nv edges i degree_data) ” &&
  “ forall (index : Int), (CurrentEdgeFresh edges index) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1)))) ”
  &&  (((eu + (i * sizeof(INT)))) # Int |-> ((Znth i eu_data (0 : Int))))
  ** (intArray.missing_i eu i (0 : Int) (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.seg to_p (0 : Int) ec to_done)
  ** (intArray.undef_seg to_p ec ((2 * nv) - 2))
  ** (intArray.seg next_p (0 : Int) ec next_done)
  ** (intArray.undef_seg next_p ec ((2 * nv) - 2))
  ** (intArray.full deg_p nv degree_data)

noncomputable def solver_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (degree_data : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (nv - 1))) (PreH9 : (ec = (2 * i))) (PreH10 : (((@Zlength Int) (head_data)) = nv)) (PreH11 : (((@Zlength Int) (to_done)) = ec)) (PreH12 : (((@Zlength Int) (next_done)) = ec)) (PreH13 : (((@Zlength Int) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH15 : (DegreePrefix nv edges i degree_data)) (PreH16 : forall (index : Int), (CurrentEdgeFresh edges index)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.full ev (nv - 1) ev_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.seg to_p (0 : Int) ec to_done)
  ** (intArray.undef_seg to_p ec ((2 * nv) - 2))
  ** (intArray.seg next_p (0 : Int) ec next_done)
  ** (intArray.undef_seg next_p ec ((2 * nv) - 2))
  ** (intArray.full deg_p nv degree_data)
|--
  “ ((i + 1) < nv) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre nv k edges) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (nv - 1)) ” &&
  “ (ec = (2 * i)) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ (((@Zlength Int) (to_done)) = ec) ” &&
  “ (((@Zlength Int) (next_done)) = ec) ” &&
  “ (((@Zlength Int) (degree_data)) = nv) ” &&
  “ (AdjacencyBuildState nv edges i head_data to_done next_done) ” &&
  “ (DegreePrefix nv edges i degree_data) ” &&
  “ forall (index : Int), (CurrentEdgeFresh edges index) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1)))) ”
  &&  (((to_p + (ec * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg to_p (ec + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.seg to_p (0 : Int) ec to_done)
  ** (intArray.seg next_p (0 : Int) ec next_done)
  ** (intArray.undef_seg next_p ec ((2 * nv) - 2))
  ** (intArray.full deg_p nv degree_data)

noncomputable def solver_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (degree_data : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (nv - 1))) (PreH9 : (ec = (2 * i))) (PreH10 : (((@Zlength Int) (head_data)) = nv)) (PreH11 : (((@Zlength Int) (to_done)) = ec)) (PreH12 : (((@Zlength Int) (next_done)) = ec)) (PreH13 : (((@Zlength Int) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH15 : (DegreePrefix nv edges i degree_data)) (PreH16 : forall (index : Int), (CurrentEdgeFresh edges index)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.seg to_p (0 : Int) (ec + 1) (to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p (ec + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.seg next_p (0 : Int) ec next_done)
  ** (intArray.undef_seg next_p ec ((2 * nv) - 2))
  ** (intArray.full deg_p nv degree_data)
|--
  “ ((i + 1) < nv) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre nv k edges) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (nv - 1)) ” &&
  “ (ec = (2 * i)) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ (((@Zlength Int) (to_done)) = ec) ” &&
  “ (((@Zlength Int) (next_done)) = ec) ” &&
  “ (((@Zlength Int) (degree_data)) = nv) ” &&
  “ (AdjacencyBuildState nv edges i head_data to_done next_done) ” &&
  “ (DegreePrefix nv edges i degree_data) ” &&
  “ forall (index : Int), (CurrentEdgeFresh edges index) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1)))) ”
  &&  (((head_p + ((Znth i eu_data (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int))))
  ** (intArray.missing_i head_p (Znth i eu_data (0 : Int)) (0 : Int) nv head_data)
  ** (intArray.seg to_p (0 : Int) (ec + 1) (to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p (ec + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.seg next_p (0 : Int) ec next_done)
  ** (intArray.undef_seg next_p ec ((2 * nv) - 2))
  ** (intArray.full deg_p nv degree_data)

noncomputable def solver_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (degree_data : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (nv - 1))) (PreH9 : (ec = (2 * i))) (PreH10 : (((@Zlength Int) (head_data)) = nv)) (PreH11 : (((@Zlength Int) (to_done)) = ec)) (PreH12 : (((@Zlength Int) (next_done)) = ec)) (PreH13 : (((@Zlength Int) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH15 : (DegreePrefix nv edges i degree_data)) (PreH16 : forall (index : Int), (CurrentEdgeFresh edges index)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.full head_p nv head_data)
  ** (intArray.seg to_p (0 : Int) (ec + 1) (to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p (ec + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.seg next_p (0 : Int) ec next_done)
  ** (intArray.undef_seg next_p ec ((2 * nv) - 2))
  ** (intArray.full deg_p nv degree_data)
|--
  “ ((i + 1) < nv) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre nv k edges) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (nv - 1)) ” &&
  “ (ec = (2 * i)) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ (((@Zlength Int) (to_done)) = ec) ” &&
  “ (((@Zlength Int) (next_done)) = ec) ” &&
  “ (((@Zlength Int) (degree_data)) = nv) ” &&
  “ (AdjacencyBuildState nv edges i head_data to_done next_done) ” &&
  “ (DegreePrefix nv edges i degree_data) ” &&
  “ forall (index : Int), (CurrentEdgeFresh edges index) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1)))) ”
  &&  (((next_p + (ec * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg next_p (ec + 1) ((2 * nv) - 2))
  ** (intArray.full head_p nv head_data)
  ** (intArray.seg to_p (0 : Int) (ec + 1) (to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p (ec + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.seg next_p (0 : Int) ec next_done)
  ** (intArray.full deg_p nv degree_data)

noncomputable def solver_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (degree_data : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (nv - 1))) (PreH9 : (ec = (2 * i))) (PreH10 : (((@Zlength Int) (head_data)) = nv)) (PreH11 : (((@Zlength Int) (to_done)) = ec)) (PreH12 : (((@Zlength Int) (next_done)) = ec)) (PreH13 : (((@Zlength Int) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH15 : (DegreePrefix nv edges i degree_data)) (PreH16 : forall (index : Int), (CurrentEdgeFresh edges index)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.seg next_p (0 : Int) (ec + 1) (next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg next_p (ec + 1) ((2 * nv) - 2))
  ** (intArray.full head_p nv head_data)
  ** (intArray.seg to_p (0 : Int) (ec + 1) (to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p (ec + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full deg_p nv degree_data)
|--
  “ ((i + 1) < nv) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre nv k edges) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (nv - 1)) ” &&
  “ (ec = (2 * i)) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ (((@Zlength Int) (to_done)) = ec) ” &&
  “ (((@Zlength Int) (next_done)) = ec) ” &&
  “ (((@Zlength Int) (degree_data)) = nv) ” &&
  “ (AdjacencyBuildState nv edges i head_data to_done next_done) ” &&
  “ (DegreePrefix nv edges i degree_data) ” &&
  “ forall (index : Int), (CurrentEdgeFresh edges index) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1)))) ”
  &&  (((head_p + ((Znth i eu_data (0 : Int)) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i head_p (Znth i eu_data (0 : Int)) (0 : Int) nv head_data)
  ** (intArray.seg next_p (0 : Int) (ec + 1) (next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg next_p (ec + 1) ((2 * nv) - 2))
  ** (intArray.seg to_p (0 : Int) (ec + 1) (to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p (ec + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full deg_p nv degree_data)

noncomputable def solver_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (degree_data : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (nv - 1))) (PreH9 : (ec = (2 * i))) (PreH10 : (((@Zlength Int) (head_data)) = nv)) (PreH11 : (((@Zlength Int) (to_done)) = ec)) (PreH12 : (((@Zlength Int) (next_done)) = ec)) (PreH13 : (((@Zlength Int) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH15 : (DegreePrefix nv edges i degree_data)) (PreH16 : forall (index : Int), (CurrentEdgeFresh edges index)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.full head_p nv ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)))
  ** (intArray.seg next_p (0 : Int) (ec + 1) (next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg next_p (ec + 1) ((2 * nv) - 2))
  ** (intArray.seg to_p (0 : Int) (ec + 1) (to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p (ec + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full deg_p nv degree_data)
|--
  “ ((i + 1) < nv) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre nv k edges) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (nv - 1)) ” &&
  “ (ec = (2 * i)) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ (((@Zlength Int) (to_done)) = ec) ” &&
  “ (((@Zlength Int) (next_done)) = ec) ” &&
  “ (((@Zlength Int) (degree_data)) = nv) ” &&
  “ (AdjacencyBuildState nv edges i head_data to_done next_done) ” &&
  “ (DegreePrefix nv edges i degree_data) ” &&
  “ forall (index : Int), (CurrentEdgeFresh edges index) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1)))) ”
  &&  (((to_p + ((ec + 1) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg to_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.full head_p nv ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)))
  ** (intArray.seg next_p (0 : Int) (ec + 1) (next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg next_p (ec + 1) ((2 * nv) - 2))
  ** (intArray.seg to_p (0 : Int) (ec + 1) (to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.full ev (nv - 1) ev_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full deg_p nv degree_data)

noncomputable def solver_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (degree_data : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (nv - 1))) (PreH9 : (ec = (2 * i))) (PreH10 : (((@Zlength Int) (head_data)) = nv)) (PreH11 : (((@Zlength Int) (to_done)) = ec)) (PreH12 : (((@Zlength Int) (next_done)) = ec)) (PreH13 : (((@Zlength Int) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH15 : (DegreePrefix nv edges i degree_data)) (PreH16 : forall (index : Int), (CurrentEdgeFresh edges index)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.seg to_p (0 : Int) ((ec + 1) + 1) ((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.full head_p nv ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)))
  ** (intArray.seg next_p (0 : Int) (ec + 1) (next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg next_p (ec + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full deg_p nv degree_data)
|--
  “ ((i + 1) < nv) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre nv k edges) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (nv - 1)) ” &&
  “ (ec = (2 * i)) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ (((@Zlength Int) (to_done)) = ec) ” &&
  “ (((@Zlength Int) (next_done)) = ec) ” &&
  “ (((@Zlength Int) (degree_data)) = nv) ” &&
  “ (AdjacencyBuildState nv edges i head_data to_done next_done) ” &&
  “ (DegreePrefix nv edges i degree_data) ” &&
  “ forall (index : Int), (CurrentEdgeFresh edges index) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1)))) ”
  &&  (((head_p + ((Znth i ev_data (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)) (0 : Int))))
  ** (intArray.missing_i head_p (Znth i ev_data (0 : Int)) (0 : Int) nv ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)))
  ** (intArray.seg to_p (0 : Int) ((ec + 1) + 1) ((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.seg next_p (0 : Int) (ec + 1) (next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg next_p (ec + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full deg_p nv degree_data)

noncomputable def solver_partial_solve_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (degree_data : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (nv - 1))) (PreH9 : (ec = (2 * i))) (PreH10 : (((@Zlength Int) (head_data)) = nv)) (PreH11 : (((@Zlength Int) (to_done)) = ec)) (PreH12 : (((@Zlength Int) (next_done)) = ec)) (PreH13 : (((@Zlength Int) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH15 : (DegreePrefix nv edges i degree_data)) (PreH16 : forall (index : Int), (CurrentEdgeFresh edges index)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.full head_p nv ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)))
  ** (intArray.seg to_p (0 : Int) ((ec + 1) + 1) ((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.seg next_p (0 : Int) (ec + 1) (next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg next_p (ec + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full deg_p nv degree_data)
|--
  “ ((i + 1) < nv) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre nv k edges) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (nv - 1)) ” &&
  “ (ec = (2 * i)) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ (((@Zlength Int) (to_done)) = ec) ” &&
  “ (((@Zlength Int) (next_done)) = ec) ” &&
  “ (((@Zlength Int) (degree_data)) = nv) ” &&
  “ (AdjacencyBuildState nv edges i head_data to_done next_done) ” &&
  “ (DegreePrefix nv edges i degree_data) ” &&
  “ forall (index : Int), (CurrentEdgeFresh edges index) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1)))) ”
  &&  (((next_p + ((ec + 1) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg next_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.full head_p nv ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)))
  ** (intArray.seg to_p (0 : Int) ((ec + 1) + 1) ((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.seg next_p (0 : Int) (ec + 1) (next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.full ev (nv - 1) ev_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full deg_p nv degree_data)

noncomputable def solver_partial_solve_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (degree_data : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (nv - 1))) (PreH9 : (ec = (2 * i))) (PreH10 : (((@Zlength Int) (head_data)) = nv)) (PreH11 : (((@Zlength Int) (to_done)) = ec)) (PreH12 : (((@Zlength Int) (next_done)) = ec)) (PreH13 : (((@Zlength Int) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH15 : (DegreePrefix nv edges i degree_data)) (PreH16 : forall (index : Int), (CurrentEdgeFresh edges index)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.seg next_p (0 : Int) ((ec + 1) + 1) ((next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)) (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg next_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.full head_p nv ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)))
  ** (intArray.seg to_p (0 : Int) ((ec + 1) + 1) ((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full deg_p nv degree_data)
|--
  “ ((i + 1) < nv) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre nv k edges) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (nv - 1)) ” &&
  “ (ec = (2 * i)) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ (((@Zlength Int) (to_done)) = ec) ” &&
  “ (((@Zlength Int) (next_done)) = ec) ” &&
  “ (((@Zlength Int) (degree_data)) = nv) ” &&
  “ (AdjacencyBuildState nv edges i head_data to_done next_done) ” &&
  “ (DegreePrefix nv edges i degree_data) ” &&
  “ forall (index : Int), (CurrentEdgeFresh edges index) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1)))) ”
  &&  (((head_p + ((Znth i ev_data (0 : Int)) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i head_p (Znth i ev_data (0 : Int)) (0 : Int) nv ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)))
  ** (intArray.seg next_p (0 : Int) ((ec + 1) + 1) ((next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)) (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg next_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.seg to_p (0 : Int) ((ec + 1) + 1) ((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full deg_p nv degree_data)

noncomputable def solver_partial_solve_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (degree_data : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (nv - 1))) (PreH9 : (ec = (2 * i))) (PreH10 : (((@Zlength Int) (head_data)) = nv)) (PreH11 : (((@Zlength Int) (to_done)) = ec)) (PreH12 : (((@Zlength Int) (next_done)) = ec)) (PreH13 : (((@Zlength Int) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH15 : (DegreePrefix nv edges i degree_data)) (PreH16 : forall (index : Int), (CurrentEdgeFresh edges index)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.full head_p nv ((@replace_Znth Int) ((Znth i ev_data (0 : Int))) ((ec + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)))))
  ** (intArray.seg next_p (0 : Int) ((ec + 1) + 1) ((next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)) (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg next_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.seg to_p (0 : Int) ((ec + 1) + 1) ((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full deg_p nv degree_data)
|--
  “ ((i + 1) < nv) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre nv k edges) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (nv - 1)) ” &&
  “ (ec = (2 * i)) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ (((@Zlength Int) (to_done)) = ec) ” &&
  “ (((@Zlength Int) (next_done)) = ec) ” &&
  “ (((@Zlength Int) (degree_data)) = nv) ” &&
  “ (AdjacencyBuildState nv edges i head_data to_done next_done) ” &&
  “ (DegreePrefix nv edges i degree_data) ” &&
  “ forall (index : Int), (CurrentEdgeFresh edges index) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1)))) ”
  &&  (((deg_p + ((Znth i eu_data (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int))))
  ** (intArray.missing_i deg_p (Znth i eu_data (0 : Int)) (0 : Int) nv degree_data)
  ** (intArray.full head_p nv ((@replace_Znth Int) ((Znth i ev_data (0 : Int))) ((ec + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)))))
  ** (intArray.seg next_p (0 : Int) ((ec + 1) + 1) ((next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)) (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg next_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.seg to_p (0 : Int) ((ec + 1) + 1) ((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))

noncomputable def solver_partial_solve_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (degree_data : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (nv - 1))) (PreH9 : (ec = (2 * i))) (PreH10 : (((@Zlength Int) (head_data)) = nv)) (PreH11 : (((@Zlength Int) (to_done)) = ec)) (PreH12 : (((@Zlength Int) (next_done)) = ec)) (PreH13 : (((@Zlength Int) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH15 : (DegreePrefix nv edges i degree_data)) (PreH16 : forall (index : Int), (CurrentEdgeFresh edges index)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.full deg_p nv degree_data)
  ** (intArray.full head_p nv ((@replace_Znth Int) ((Znth i ev_data (0 : Int))) ((ec + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)))))
  ** (intArray.seg next_p (0 : Int) ((ec + 1) + 1) ((next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)) (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg next_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.seg to_p (0 : Int) ((ec + 1) + 1) ((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
|--
  “ ((i + 1) < nv) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre nv k edges) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (nv - 1)) ” &&
  “ (ec = (2 * i)) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ (((@Zlength Int) (to_done)) = ec) ” &&
  “ (((@Zlength Int) (next_done)) = ec) ” &&
  “ (((@Zlength Int) (degree_data)) = nv) ” &&
  “ (AdjacencyBuildState nv edges i head_data to_done next_done) ” &&
  “ (DegreePrefix nv edges i degree_data) ” &&
  “ forall (index : Int), (CurrentEdgeFresh edges index) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1)))) ”
  &&  (((deg_p + ((Znth i eu_data (0 : Int)) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i deg_p (Znth i eu_data (0 : Int)) (0 : Int) nv degree_data)
  ** (intArray.full head_p nv ((@replace_Znth Int) ((Znth i ev_data (0 : Int))) ((ec + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)))))
  ** (intArray.seg next_p (0 : Int) ((ec + 1) + 1) ((next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)) (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg next_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.seg to_p (0 : Int) ((ec + 1) + 1) ((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))

noncomputable def solver_partial_solve_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (degree_data : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (nv - 1))) (PreH9 : (ec = (2 * i))) (PreH10 : (((@Zlength Int) (head_data)) = nv)) (PreH11 : (((@Zlength Int) (to_done)) = ec)) (PreH12 : (((@Zlength Int) (next_done)) = ec)) (PreH13 : (((@Zlength Int) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH15 : (DegreePrefix nv edges i degree_data)) (PreH16 : forall (index : Int), (CurrentEdgeFresh edges index)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.full deg_p nv ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1)) (degree_data)))
  ** (intArray.full head_p nv ((@replace_Znth Int) ((Znth i ev_data (0 : Int))) ((ec + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)))))
  ** (intArray.seg next_p (0 : Int) ((ec + 1) + 1) ((next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)) (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg next_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.seg to_p (0 : Int) ((ec + 1) + 1) ((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
|--
  “ ((i + 1) < nv) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre nv k edges) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (nv - 1)) ” &&
  “ (ec = (2 * i)) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ (((@Zlength Int) (to_done)) = ec) ” &&
  “ (((@Zlength Int) (next_done)) = ec) ” &&
  “ (((@Zlength Int) (degree_data)) = nv) ” &&
  “ (AdjacencyBuildState nv edges i head_data to_done next_done) ” &&
  “ (DegreePrefix nv edges i degree_data) ” &&
  “ forall (index : Int), (CurrentEdgeFresh edges index) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1)))) ”
  &&  (((deg_p + ((Znth i ev_data (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1)) (degree_data)) (0 : Int))))
  ** (intArray.missing_i deg_p (Znth i ev_data (0 : Int)) (0 : Int) nv ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1)) (degree_data)))
  ** (intArray.full head_p nv ((@replace_Znth Int) ((Znth i ev_data (0 : Int))) ((ec + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)))))
  ** (intArray.seg next_p (0 : Int) ((ec + 1) + 1) ((next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)) (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg next_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.seg to_p (0 : Int) ((ec + 1) + 1) ((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))

noncomputable def solver_partial_solve_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (degree_data : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (nv - 1))) (PreH9 : (ec = (2 * i))) (PreH10 : (((@Zlength Int) (head_data)) = nv)) (PreH11 : (((@Zlength Int) (to_done)) = ec)) (PreH12 : (((@Zlength Int) (next_done)) = ec)) (PreH13 : (((@Zlength Int) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH15 : (DegreePrefix nv edges i degree_data)) (PreH16 : forall (index : Int), (CurrentEdgeFresh edges index)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (intArray.full deg_p nv ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1)) (degree_data)))
  ** (intArray.full head_p nv ((@replace_Znth Int) ((Znth i ev_data (0 : Int))) ((ec + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)))))
  ** (intArray.seg next_p (0 : Int) ((ec + 1) + 1) ((next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)) (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg next_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.seg to_p (0 : Int) ((ec + 1) + 1) ((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
|--
  “ ((i + 1) < nv) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre nv k edges) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (nv - 1)) ” &&
  “ (ec = (2 * i)) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ (((@Zlength Int) (to_done)) = ec) ” &&
  “ (((@Zlength Int) (next_done)) = ec) ” &&
  “ (((@Zlength Int) (degree_data)) = nv) ” &&
  “ (AdjacencyBuildState nv edges i head_data to_done next_done) ” &&
  “ (DegreePrefix nv edges i degree_data) ” &&
  “ forall (index : Int), (CurrentEdgeFresh edges index) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int)) < nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int)) < nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1)))) ”
  &&  (((deg_p + ((Znth i ev_data (0 : Int)) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i deg_p (Znth i ev_data (0 : Int)) (0 : Int) nv ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1)) (degree_data)))
  ** (intArray.full head_p nv ((@replace_Znth Int) ((Znth i ev_data (0 : Int))) ((ec + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)))))
  ** (intArray.seg next_p (0 : Int) ((ec + 1) + 1) ((next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)) (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg next_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.seg to_p (0 : Int) ((ec + 1) + 1) ((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg to_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (intArray.full ev (nv - 1) ev_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))

noncomputable def solver_partial_solve_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (ec : Int) ,
forall (PreH1 : (ec = ((2 * nv) - 2))) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : (GraphPre nv edges)) (PreH8 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH9 : (DegreePrefix nv edges (nv - 1) degree_data)) ,
  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
|--
  “ ((0 : Int) <= nv) ” &&
  “ ((nv * sizeof(INT)) = (nv * sizeof(INT))) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre nv k edges) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (DegreePrefix nv edges (nv - 1) degree_data) ”
  &&  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)

noncomputable def solver_partial_solve_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (ec : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (ec = ((2 * nv) - 2))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (Pre nv k edges)) (PreH8 : (GraphPre nv edges)) (PreH9 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH10 : (DegreePrefix nv edges (nv - 1) degree_data)) ,
  (intArray.full_shape retval nv)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
|--
  “ ((0 : Int) <= nv) ” &&
  “ ((nv * sizeof(INT)) = (nv * sizeof(INT))) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre nv k edges) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (DegreePrefix nv edges (nv - 1) degree_data) ”
  &&  (intArray.full_shape retval nv)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)

noncomputable def solver_partial_solve_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (ec : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ec = ((2 * nv) - 2))) (PreH4 : (1 <= nv)) (PreH5 : (nv <= 100000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 1000000000)) (PreH8 : (Pre nv k edges)) (PreH9 : (GraphPre nv edges)) (PreH10 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH11 : (DegreePrefix nv edges (nv - 1) degree_data)) ,
  (intArray.full_shape retval_2 nv)
  ** (intArray.full_shape retval nv)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
|--
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < nv) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre nv k edges) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (DegreePrefix nv edges (nv - 1) degree_data) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full_shape retval nv)
  ** (intArray.full_shape retval_2 nv)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full deg_p nv degree_data)

noncomputable def solver_partial_solve_wit_23_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (ok : Int) (ec : Int) (p : Int) (d : Int) ,
forall (PreH1 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH2 : (ok = 1)) (PreH3 : (ec = ((2 * nv) - 2))) (PreH4 : (1 <= nv)) (PreH5 : (nv <= 100000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 1000000000)) (PreH8 : (GraphPre nv edges)) (PreH9 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH10 : (DegreePrefix nv edges (nv - 1) degree_data)) ,
  ((( &( "b" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full_shape p nv)
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** (intArray.full_shape d nv)
|--
  “ (a < nv) ” &&
  “ ((0 : Int) <= a) ”
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (ok : Int) (ec : Int) (p : Int) (d : Int) ,
forall (PreH1 : (k <= 9223372036854775807)) (PreH2 : (k >= (-9223372036854775808))) (PreH3 : (ec <= INT_MAX)) (PreH4 : (ok <= INT_MAX)) (PreH5 : (nv <= INT_MAX)) (PreH6 : (a <= INT_MAX)) (PreH7 : (ec >= INT_MIN)) (PreH8 : (ok >= INT_MIN)) (PreH9 : (nv >= INT_MIN)) (PreH10 : (a >= INT_MIN)) (PreH11 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH12 : (ok = 1)) (PreH13 : (ec = ((2 * nv) - 2))) (PreH14 : (1 <= nv)) (PreH15 : (nv <= 100000)) (PreH16 : (1 <= k)) (PreH17 : (k <= 1000000000)) (PreH18 : (GraphPre nv edges)) (PreH19 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH20 : (DegreePrefix nv edges (nv - 1) degree_data)) ,
  ((( &( "b" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full_shape p nv)
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** (intArray.full_shape d nv)
|--
  “ ((0 : Int) <= a) ” &&
  “ (a < nv) ”
)

noncomputable def solver_partial_solve_wit_23_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (ok : Int) (ec : Int) (p : Int) (d : Int) ,
forall (PreH1 : (k <= 9223372036854775807)) (PreH2 : (k >= (-9223372036854775808))) (PreH3 : (ec <= INT_MAX)) (PreH4 : (ok <= INT_MAX)) (PreH5 : (nv <= INT_MAX)) (PreH6 : (a <= INT_MAX)) (PreH7 : (ec >= INT_MIN)) (PreH8 : (ok >= INT_MIN)) (PreH9 : (nv >= INT_MIN)) (PreH10 : (a >= INT_MIN)) (PreH11 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH12 : (ok = 1)) (PreH13 : (ec = ((2 * nv) - 2))) (PreH14 : (1 <= nv)) (PreH15 : (nv <= 100000)) (PreH16 : (1 <= k)) (PreH17 : (k <= 1000000000)) (PreH18 : (GraphPre nv edges)) (PreH19 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH20 : (DegreePrefix nv edges (nv - 1) degree_data)) ,
  ((( &( "b" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full_shape p nv)
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** (intArray.full_shape d nv)
|--
  “ ((0 : Int) <= a) ”

noncomputable def solver_partial_solve_wit_23_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (ok : Int) (ec : Int) (p : Int) (d : Int) ,
forall (PreH1 : (k <= 9223372036854775807)) (PreH2 : (k >= (-9223372036854775808))) (PreH3 : (ec <= INT_MAX)) (PreH4 : (ok <= INT_MAX)) (PreH5 : (nv <= INT_MAX)) (PreH6 : (a <= INT_MAX)) (PreH7 : (ec >= INT_MIN)) (PreH8 : (ok >= INT_MIN)) (PreH9 : (nv >= INT_MIN)) (PreH10 : (a >= INT_MIN)) (PreH11 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH12 : (ok = 1)) (PreH13 : (ec = ((2 * nv) - 2))) (PreH14 : (1 <= nv)) (PreH15 : (nv <= 100000)) (PreH16 : (1 <= k)) (PreH17 : (k <= 1000000000)) (PreH18 : (GraphPre nv edges)) (PreH19 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH20 : (DegreePrefix nv edges (nv - 1) degree_data)) ,
  ((( &( "b" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full_shape p nv)
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** (intArray.full_shape d nv)
|--
  “ (a < nv) ”

noncomputable def solver_partial_solve_wit_23_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (ok : Int) (ec : Int) (p : Int) (d : Int) ,
forall (PreH1 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH2 : (ok = 1)) (PreH3 : (ec = ((2 * nv) - 2))) (PreH4 : (1 <= nv)) (PreH5 : (nv <= 100000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 1000000000)) (PreH8 : (GraphPre nv edges)) (PreH9 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH10 : (DegreePrefix nv edges (nv - 1) degree_data)) ,
  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** (intArray.full_shape p nv)
  ** (intArray.full_shape d nv)
|--
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (a < nv) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (BFSResult nv edges (0 : Int) first_parent first_dist a) ” &&
  “ (ok = 1) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (DegreePrefix nv edges (nv - 1) degree_data) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full_shape p nv)
  ** (intArray.full_shape d nv)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full deg_p nv degree_data)

noncomputable def solver_partial_solve_wit_23 [programVariables : CEnv] : Prop :=
  solver_partial_solve_wit_23_pure (programVariables := programVariables) -> solver_partial_solve_wit_23_aux (programVariables := programVariables)

noncomputable def solver_partial_solve_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ok : Int) (ec : Int) (p : Int) (d : Int) ,
forall (PreH1 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH2 : (BFSResult nv edges a second_parent second_dist b)) (PreH3 : ((0 : Int) <= a)) (PreH4 : (a < nv)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b < nv)) (PreH7 : (ok = 1)) (PreH8 : (ec = ((2 * nv) - 2))) (PreH9 : (1 <= nv)) (PreH10 : (nv <= 100000)) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (GraphPre nv edges)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (DegreePrefix nv edges (nv - 1) degree_data)) ,
  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** (intArray.full p nv second_parent)
  ** (intArray.full d nv second_dist)
|--
  “ (BFSResult nv edges (0 : Int) first_parent first_dist a) ” &&
  “ (BFSResult nv edges a second_parent second_dist b) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (a < nv) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b < nv) ” &&
  “ (ok = 1) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (DegreePrefix nv edges (nv - 1) degree_data) ”
  &&  (((d + (b * sizeof(INT)))) # Int |-> ((Znth b second_dist (0 : Int))))
  ** (intArray.missing_i d b (0 : Int) nv second_dist)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** (intArray.full p nv second_parent)

noncomputable def solver_partial_solve_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (ok : Int) (i : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (ok ≠ (0 : Int))) (PreH3 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH4 : (BFSResult nv edges a second_parent second_dist b)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH8 : (ec = ((2 * nv) - 2))) (PreH9 : (1 <= nv)) (PreH10 : (nv <= 100000)) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (DiameterDecision k second_dist b ok)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= k)) (PreH16 : ((0 : Int) <= center)) (PreH17 : (center < nv)) (PreH18 : (AncestorAfter second_parent b i center)) ,
  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** (intArray.full p nv second_parent)
  ** (intArray.full d nv second_dist)
|--
  “ (i < k) ” &&
  “ (ok ≠ (0 : Int)) ” &&
  “ (BFSResult nv edges (0 : Int) first_parent first_dist a) ” &&
  “ (BFSResult nv edges a second_parent second_dist b) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (DegreePrefix nv edges (nv - 1) degree_data) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (DiameterDecision k second_dist b ok) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= k) ” &&
  “ ((0 : Int) <= center) ” &&
  “ (center < nv) ” &&
  “ (AncestorAfter second_parent b i center) ”
  &&  (((p + (center * sizeof(INT)))) # Int |-> ((Znth center second_parent (0 : Int))))
  ** (intArray.missing_i p center (0 : Int) nv second_parent)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** (intArray.full d nv second_dist)

noncomputable def solver_partial_solve_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ok : Int) (ec : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH2 : (BFSResult nv edges a second_parent second_dist b)) (PreH3 : (GraphPre nv edges)) (PreH4 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH5 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH6 : (ok = 1)) (PreH7 : (1 <= nv)) (PreH8 : (nv <= 100000)) (PreH9 : (1 <= k)) (PreH10 : (k <= 1000000000)) (PreH11 : (ec = ((2 * nv) - 2))) (PreH12 : ((0 : Int) <= center)) (PreH13 : (center < nv)) (PreH14 : (AncestorAfter second_parent b k center)) (PreH15 : ((Znth b second_dist (0 : Int)) = (2 * k))) ,
  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** (intArray.full_shape p nv)
  ** (intArray.full_shape d nv)
|--
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ ((0 : Int) <= center) ” &&
  “ (center < nv) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (BFSResult nv edges (0 : Int) first_parent first_dist a) ” &&
  “ (BFSResult nv edges a second_parent second_dist b) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (DegreePrefix nv edges (nv - 1) degree_data) ” &&
  “ (ok = 1) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ ((0 : Int) <= center) ” &&
  “ (center < nv) ” &&
  “ (AncestorAfter second_parent b k center) ” &&
  “ ((Znth b second_dist (0 : Int)) = (2 * k)) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full_shape p nv)
  ** (intArray.full_shape d nv)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full deg_p nv degree_data)

noncomputable def solver_partial_solve_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : (v < nv)) (PreH2 : (ok ≠ (0 : Int))) (PreH3 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH4 : (BFSResult nv edges a second_parent second_dist b)) (PreH5 : (GraphPre nv edges)) (PreH6 : (1 <= k)) (PreH7 : (k <= 1000000000)) (PreH8 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH9 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH10 : (ec = ((2 * nv) - 2))) (PreH11 : ((0 : Int) <= v)) (PreH12 : (v <= nv)) (PreH13 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** (intArray.full p nv center_parent)
  ** (intArray.full d nv center_dist)
|--
  “ (v < nv) ” &&
  “ (ok ≠ (0 : Int)) ” &&
  “ (BFSResult nv edges (0 : Int) first_parent first_dist a) ” &&
  “ (BFSResult nv edges a second_parent second_dist b) ” &&
  “ (GraphPre nv edges) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (DegreePrefix nv edges (nv - 1) degree_data) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= nv) ” &&
  “ (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok) ”
  &&  (((d + (v * sizeof(INT)))) # Int |-> ((Znth v center_dist (0 : Int))))
  ** (intArray.missing_i d v (0 : Int) nv center_dist)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** (intArray.full p nv center_parent)

noncomputable def solver_partial_solve_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : ((Znth v center_dist (0 : Int)) <= k)) (PreH2 : (v < nv)) (PreH3 : (ok ≠ (0 : Int))) (PreH4 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH5 : (BFSResult nv edges a second_parent second_dist b)) (PreH6 : (GraphPre nv edges)) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH10 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH11 : (ec = ((2 * nv) - 2))) (PreH12 : ((0 : Int) <= v)) (PreH13 : (v <= nv)) (PreH14 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  (intArray.full d nv center_dist)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** (intArray.full p nv center_parent)
|--
  “ ((Znth v center_dist (0 : Int)) <= k) ” &&
  “ (v < nv) ” &&
  “ (ok ≠ (0 : Int)) ” &&
  “ (BFSResult nv edges (0 : Int) first_parent first_dist a) ” &&
  “ (BFSResult nv edges a second_parent second_dist b) ” &&
  “ (GraphPre nv edges) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (DegreePrefix nv edges (nv - 1) degree_data) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= nv) ” &&
  “ (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok) ”
  &&  (((d + (v * sizeof(INT)))) # Int |-> ((Znth v center_dist (0 : Int))))
  ** (intArray.missing_i d v (0 : Int) nv center_dist)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** (intArray.full p nv center_parent)

noncomputable def solver_partial_solve_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : ((Znth v center_dist (0 : Int)) = k)) (PreH2 : ((Znth v center_dist (0 : Int)) <= k)) (PreH3 : (v < nv)) (PreH4 : (ok ≠ (0 : Int))) (PreH5 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH6 : (BFSResult nv edges a second_parent second_dist b)) (PreH7 : (GraphPre nv edges)) (PreH8 : (1 <= k)) (PreH9 : (k <= 1000000000)) (PreH10 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH11 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH12 : (ec = ((2 * nv) - 2))) (PreH13 : ((0 : Int) <= v)) (PreH14 : (v <= nv)) (PreH15 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  (intArray.full d nv center_dist)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** (intArray.full p nv center_parent)
|--
  “ ((Znth v center_dist (0 : Int)) = k) ” &&
  “ ((Znth v center_dist (0 : Int)) <= k) ” &&
  “ (v < nv) ” &&
  “ (ok ≠ (0 : Int)) ” &&
  “ (BFSResult nv edges (0 : Int) first_parent first_dist a) ” &&
  “ (BFSResult nv edges a second_parent second_dist b) ” &&
  “ (GraphPre nv edges) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (DegreePrefix nv edges (nv - 1) degree_data) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= nv) ” &&
  “ (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok) ”
  &&  (((deg_p + (v * sizeof(INT)))) # Int |-> ((Znth v degree_data (0 : Int))))
  ** (intArray.missing_i deg_p v (0 : Int) nv degree_data)
  ** (intArray.full d nv center_dist)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full p nv center_parent)

noncomputable def solver_partial_solve_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : ((Znth v center_dist (0 : Int)) ≠ k)) (PreH2 : ((Znth v center_dist (0 : Int)) <= k)) (PreH3 : (v < nv)) (PreH4 : (ok ≠ (0 : Int))) (PreH5 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH6 : (BFSResult nv edges a second_parent second_dist b)) (PreH7 : (GraphPre nv edges)) (PreH8 : (1 <= k)) (PreH9 : (k <= 1000000000)) (PreH10 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH11 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH12 : (ec = ((2 * nv) - 2))) (PreH13 : ((0 : Int) <= v)) (PreH14 : (v <= nv)) (PreH15 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  (intArray.full d nv center_dist)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** (intArray.full p nv center_parent)
|--
  “ ((Znth v center_dist (0 : Int)) ≠ k) ” &&
  “ ((Znth v center_dist (0 : Int)) <= k) ” &&
  “ (v < nv) ” &&
  “ (ok ≠ (0 : Int)) ” &&
  “ (BFSResult nv edges (0 : Int) first_parent first_dist a) ” &&
  “ (BFSResult nv edges a second_parent second_dist b) ” &&
  “ (GraphPre nv edges) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (DegreePrefix nv edges (nv - 1) degree_data) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= nv) ” &&
  “ (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok) ”
  &&  (((d + (v * sizeof(INT)))) # Int |-> ((Znth v center_dist (0 : Int))))
  ** (intArray.missing_i d v (0 : Int) nv center_dist)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** (intArray.full p nv center_parent)

noncomputable def solver_partial_solve_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : ((Znth v degree_data (0 : Int)) = 1)) (PreH2 : ((Znth v center_dist (0 : Int)) = k)) (PreH3 : ((Znth v center_dist (0 : Int)) <= k)) (PreH4 : (v < nv)) (PreH5 : (ok ≠ (0 : Int))) (PreH6 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH7 : (BFSResult nv edges a second_parent second_dist b)) (PreH8 : (GraphPre nv edges)) (PreH9 : (1 <= k)) (PreH10 : (k <= 1000000000)) (PreH11 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH12 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH13 : (ec = ((2 * nv) - 2))) (PreH14 : ((0 : Int) <= v)) (PreH15 : (v <= nv)) (PreH16 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  (intArray.full deg_p nv degree_data)
  ** (intArray.full d nv center_dist)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full p nv center_parent)
|--
  “ ((Znth v degree_data (0 : Int)) = 1) ” &&
  “ ((Znth v center_dist (0 : Int)) = k) ” &&
  “ ((Znth v center_dist (0 : Int)) <= k) ” &&
  “ (v < nv) ” &&
  “ (ok ≠ (0 : Int)) ” &&
  “ (BFSResult nv edges (0 : Int) first_parent first_dist a) ” &&
  “ (BFSResult nv edges a second_parent second_dist b) ” &&
  “ (GraphPre nv edges) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (DegreePrefix nv edges (nv - 1) degree_data) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= nv) ” &&
  “ (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok) ”
  &&  (((d + (v * sizeof(INT)))) # Int |-> ((Znth v center_dist (0 : Int))))
  ** (intArray.missing_i d v (0 : Int) nv center_dist)
  ** (intArray.full deg_p nv degree_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full p nv center_parent)

noncomputable def solver_partial_solve_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : (v = center)) (PreH2 : ((Znth v center_dist (0 : Int)) < k)) (PreH3 : ((Znth v center_dist (0 : Int)) ≠ k)) (PreH4 : ((Znth v center_dist (0 : Int)) <= k)) (PreH5 : (v < nv)) (PreH6 : (ok ≠ (0 : Int))) (PreH7 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH8 : (BFSResult nv edges a second_parent second_dist b)) (PreH9 : (GraphPre nv edges)) (PreH10 : (1 <= k)) (PreH11 : (k <= 1000000000)) (PreH12 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH13 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH14 : (ec = ((2 * nv) - 2))) (PreH15 : ((0 : Int) <= v)) (PreH16 : (v <= nv)) (PreH17 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  (intArray.full d nv center_dist)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** (intArray.full p nv center_parent)
|--
  “ (v = center) ” &&
  “ ((Znth v center_dist (0 : Int)) < k) ” &&
  “ ((Znth v center_dist (0 : Int)) ≠ k) ” &&
  “ ((Znth v center_dist (0 : Int)) <= k) ” &&
  “ (v < nv) ” &&
  “ (ok ≠ (0 : Int)) ” &&
  “ (BFSResult nv edges (0 : Int) first_parent first_dist a) ” &&
  “ (BFSResult nv edges a second_parent second_dist b) ” &&
  “ (GraphPre nv edges) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (DegreePrefix nv edges (nv - 1) degree_data) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= nv) ” &&
  “ (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok) ”
  &&  (((deg_p + (v * sizeof(INT)))) # Int |-> ((Znth v degree_data (0 : Int))))
  ** (intArray.missing_i deg_p v (0 : Int) nv degree_data)
  ** (intArray.full d nv center_dist)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full p nv center_parent)

noncomputable def solver_partial_solve_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : (v ≠ center)) (PreH2 : (v ≠ center)) (PreH3 : ((Znth v center_dist (0 : Int)) < k)) (PreH4 : ((Znth v center_dist (0 : Int)) ≠ k)) (PreH5 : ((Znth v center_dist (0 : Int)) <= k)) (PreH6 : (v < nv)) (PreH7 : (ok ≠ (0 : Int))) (PreH8 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH9 : (BFSResult nv edges a second_parent second_dist b)) (PreH10 : (GraphPre nv edges)) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH14 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH15 : (ec = ((2 * nv) - 2))) (PreH16 : ((0 : Int) <= v)) (PreH17 : (v <= nv)) (PreH18 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  (intArray.full d nv center_dist)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** (intArray.full p nv center_parent)
|--
  “ (v ≠ center) ” &&
  “ (v ≠ center) ” &&
  “ ((Znth v center_dist (0 : Int)) < k) ” &&
  “ ((Znth v center_dist (0 : Int)) ≠ k) ” &&
  “ ((Znth v center_dist (0 : Int)) <= k) ” &&
  “ (v < nv) ” &&
  “ (ok ≠ (0 : Int)) ” &&
  “ (BFSResult nv edges (0 : Int) first_parent first_dist a) ” &&
  “ (BFSResult nv edges a second_parent second_dist b) ” &&
  “ (GraphPre nv edges) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (DegreePrefix nv edges (nv - 1) degree_data) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= nv) ” &&
  “ (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok) ”
  &&  (((deg_p + (v * sizeof(INT)))) # Int |-> ((Znth v degree_data (0 : Int))))
  ** (intArray.missing_i deg_p v (0 : Int) nv degree_data)
  ** (intArray.full d nv center_dist)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full p nv center_parent)

noncomputable def solver_partial_solve_wit_34_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (ec : Int) (ok : Int) (center : Int) (b : Int) (a : Int) (p : Int) (d : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (ec = ((2 * nv) - 2))) (PreH4 : (GraphPre nv edges)) (PreH5 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok)) (PreH6 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p nv center_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** (intArray.full d nv center_dist)
|--
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ ((0 : Int) <= nv) ”
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (ec : Int) (ok : Int) (center : Int) (b : Int) (a : Int) (p : Int) (d : Int) ,
forall (PreH1 : (k <= 9223372036854775807)) (PreH2 : (k >= (-9223372036854775808))) (PreH3 : (a <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (center <= INT_MAX)) (PreH6 : (ok <= INT_MAX)) (PreH7 : (ec <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (a >= INT_MIN)) (PreH10 : (b >= INT_MIN)) (PreH11 : (center >= INT_MIN)) (PreH12 : (ok >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (nv >= INT_MIN)) (PreH15 : (1 <= k)) (PreH16 : (k <= 1000000000)) (PreH17 : (ec = ((2 * nv) - 2))) (PreH18 : (GraphPre nv edges)) (PreH19 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok)) (PreH20 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok)) (PreH21 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p nv center_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** (intArray.full d nv center_dist)
|--
  “ ((0 : Int) <= nv) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ”
)

noncomputable def solver_partial_solve_wit_34_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (ec : Int) (ok : Int) (center : Int) (b : Int) (a : Int) (p : Int) (d : Int) ,
forall (PreH1 : (k <= 9223372036854775807)) (PreH2 : (k >= (-9223372036854775808))) (PreH3 : (a <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (center <= INT_MAX)) (PreH6 : (ok <= INT_MAX)) (PreH7 : (ec <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (a >= INT_MIN)) (PreH10 : (b >= INT_MIN)) (PreH11 : (center >= INT_MIN)) (PreH12 : (ok >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (nv >= INT_MIN)) (PreH15 : (1 <= k)) (PreH16 : (k <= 1000000000)) (PreH17 : (ec = ((2 * nv) - 2))) (PreH18 : (GraphPre nv edges)) (PreH19 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok)) (PreH20 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok)) (PreH21 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p nv center_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** (intArray.full d nv center_dist)
|--
  “ ((0 : Int) <= nv) ”

noncomputable def solver_partial_solve_wit_34_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (ec : Int) (ok : Int) (center : Int) (b : Int) (a : Int) (p : Int) (d : Int) ,
forall (PreH1 : (k <= 9223372036854775807)) (PreH2 : (k >= (-9223372036854775808))) (PreH3 : (a <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (center <= INT_MAX)) (PreH6 : (ok <= INT_MAX)) (PreH7 : (ec <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (a >= INT_MIN)) (PreH10 : (b >= INT_MIN)) (PreH11 : (center >= INT_MIN)) (PreH12 : (ok >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (nv >= INT_MIN)) (PreH15 : (1 <= k)) (PreH16 : (k <= 1000000000)) (PreH17 : (ec = ((2 * nv) - 2))) (PreH18 : (GraphPre nv edges)) (PreH19 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok)) (PreH20 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok)) (PreH21 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p nv center_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** (intArray.full d nv center_dist)
|--
  “ (((@Zlength Int) (head_data)) = nv) ”

noncomputable def solver_partial_solve_wit_34_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (ec : Int) (ok : Int) (center : Int) (b : Int) (a : Int) (p : Int) (d : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (ec = ((2 * nv) - 2))) (PreH4 : (GraphPre nv edges)) (PreH5 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok)) (PreH6 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** (intArray.full p nv center_parent)
  ** (intArray.full d nv center_dist)
|--
  “ ((0 : Int) <= nv) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (GraphPre nv edges) ” &&
  “ (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ”
  &&  (intArray.full head_p nv head_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** (intArray.full p nv center_parent)
  ** (intArray.full d nv center_dist)

noncomputable def solver_partial_solve_wit_34 [programVariables : CEnv] : Prop :=
  solver_partial_solve_wit_34_pure (programVariables := programVariables) -> solver_partial_solve_wit_34_aux (programVariables := programVariables)

noncomputable def solver_partial_solve_wit_35_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (ec : Int) (ok : Int) (center : Int) (b : Int) (a : Int) (p : Int) (d : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (ec = ((2 * nv) - 2))) (PreH4 : (GraphPre nv edges)) (PreH5 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok)) (PreH6 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p nv center_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** (intArray.full d nv center_dist)
|--
  “ (((@Zlength Int) (to_data)) = ((2 * nv) - 2)) ” &&
  “ ((0 : Int) <= ((2 * nv) - 2)) ”
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (ec : Int) (ok : Int) (center : Int) (b : Int) (a : Int) (p : Int) (d : Int) ,
forall (PreH1 : (k <= 9223372036854775807)) (PreH2 : (k >= (-9223372036854775808))) (PreH3 : (a <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (center <= INT_MAX)) (PreH6 : (ok <= INT_MAX)) (PreH7 : (ec <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (a >= INT_MIN)) (PreH10 : (b >= INT_MIN)) (PreH11 : (center >= INT_MIN)) (PreH12 : (ok >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (nv >= INT_MIN)) (PreH15 : (1 <= k)) (PreH16 : (k <= 1000000000)) (PreH17 : (ec = ((2 * nv) - 2))) (PreH18 : (GraphPre nv edges)) (PreH19 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok)) (PreH20 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok)) (PreH21 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p nv center_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** (intArray.full d nv center_dist)
|--
  “ ((0 : Int) <= ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (to_data)) = ((2 * nv) - 2)) ”
)

noncomputable def solver_partial_solve_wit_35_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (ec : Int) (ok : Int) (center : Int) (b : Int) (a : Int) (p : Int) (d : Int) ,
forall (PreH1 : (k <= 9223372036854775807)) (PreH2 : (k >= (-9223372036854775808))) (PreH3 : (a <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (center <= INT_MAX)) (PreH6 : (ok <= INT_MAX)) (PreH7 : (ec <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (a >= INT_MIN)) (PreH10 : (b >= INT_MIN)) (PreH11 : (center >= INT_MIN)) (PreH12 : (ok >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (nv >= INT_MIN)) (PreH15 : (1 <= k)) (PreH16 : (k <= 1000000000)) (PreH17 : (ec = ((2 * nv) - 2))) (PreH18 : (GraphPre nv edges)) (PreH19 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok)) (PreH20 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok)) (PreH21 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p nv center_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** (intArray.full d nv center_dist)
|--
  “ ((0 : Int) <= ((2 * nv) - 2)) ”

noncomputable def solver_partial_solve_wit_35_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (ec : Int) (ok : Int) (center : Int) (b : Int) (a : Int) (p : Int) (d : Int) ,
forall (PreH1 : (k <= 9223372036854775807)) (PreH2 : (k >= (-9223372036854775808))) (PreH3 : (a <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (center <= INT_MAX)) (PreH6 : (ok <= INT_MAX)) (PreH7 : (ec <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (a >= INT_MIN)) (PreH10 : (b >= INT_MIN)) (PreH11 : (center >= INT_MIN)) (PreH12 : (ok >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (nv >= INT_MIN)) (PreH15 : (1 <= k)) (PreH16 : (k <= 1000000000)) (PreH17 : (ec = ((2 * nv) - 2))) (PreH18 : (GraphPre nv edges)) (PreH19 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok)) (PreH20 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok)) (PreH21 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p nv center_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** (intArray.full d nv center_dist)
|--
  “ (((@Zlength Int) (to_data)) = ((2 * nv) - 2)) ”

noncomputable def solver_partial_solve_wit_35_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (ec : Int) (ok : Int) (center : Int) (b : Int) (a : Int) (p : Int) (d : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (ec = ((2 * nv) - 2))) (PreH4 : (GraphPre nv edges)) (PreH5 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok)) (PreH6 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** (intArray.full p nv center_parent)
  ** (intArray.full d nv center_dist)
|--
  “ ((0 : Int) <= ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (to_data)) = ((2 * nv) - 2)) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (GraphPre nv edges) ” &&
  “ (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ”
  &&  (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** (intArray.full p nv center_parent)
  ** (intArray.full d nv center_dist)

noncomputable def solver_partial_solve_wit_35 [programVariables : CEnv] : Prop :=
  solver_partial_solve_wit_35_pure (programVariables := programVariables) -> solver_partial_solve_wit_35_aux (programVariables := programVariables)

noncomputable def solver_partial_solve_wit_36_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (ec : Int) (ok : Int) (center : Int) (b : Int) (a : Int) (p : Int) (d : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (ec = ((2 * nv) - 2))) (PreH4 : (GraphPre nv edges)) (PreH5 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok)) (PreH6 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p nv center_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** (intArray.full d nv center_dist)
|--
  “ (((@Zlength Int) (next_data)) = ((2 * nv) - 2)) ” &&
  “ ((0 : Int) <= ((2 * nv) - 2)) ”
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (ec : Int) (ok : Int) (center : Int) (b : Int) (a : Int) (p : Int) (d : Int) ,
forall (PreH1 : (k <= 9223372036854775807)) (PreH2 : (k >= (-9223372036854775808))) (PreH3 : (a <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (center <= INT_MAX)) (PreH6 : (ok <= INT_MAX)) (PreH7 : (ec <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (a >= INT_MIN)) (PreH10 : (b >= INT_MIN)) (PreH11 : (center >= INT_MIN)) (PreH12 : (ok >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (nv >= INT_MIN)) (PreH15 : (1 <= k)) (PreH16 : (k <= 1000000000)) (PreH17 : (ec = ((2 * nv) - 2))) (PreH18 : (GraphPre nv edges)) (PreH19 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok)) (PreH20 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok)) (PreH21 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p nv center_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** (intArray.full d nv center_dist)
|--
  “ ((0 : Int) <= ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (next_data)) = ((2 * nv) - 2)) ”
)

noncomputable def solver_partial_solve_wit_36_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (ec : Int) (ok : Int) (center : Int) (b : Int) (a : Int) (p : Int) (d : Int) ,
forall (PreH1 : (k <= 9223372036854775807)) (PreH2 : (k >= (-9223372036854775808))) (PreH3 : (a <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (center <= INT_MAX)) (PreH6 : (ok <= INT_MAX)) (PreH7 : (ec <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (a >= INT_MIN)) (PreH10 : (b >= INT_MIN)) (PreH11 : (center >= INT_MIN)) (PreH12 : (ok >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (nv >= INT_MIN)) (PreH15 : (1 <= k)) (PreH16 : (k <= 1000000000)) (PreH17 : (ec = ((2 * nv) - 2))) (PreH18 : (GraphPre nv edges)) (PreH19 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok)) (PreH20 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok)) (PreH21 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p nv center_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** (intArray.full d nv center_dist)
|--
  “ ((0 : Int) <= ((2 * nv) - 2)) ”

noncomputable def solver_partial_solve_wit_36_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (ec : Int) (ok : Int) (center : Int) (b : Int) (a : Int) (p : Int) (d : Int) ,
forall (PreH1 : (k <= 9223372036854775807)) (PreH2 : (k >= (-9223372036854775808))) (PreH3 : (a <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (center <= INT_MAX)) (PreH6 : (ok <= INT_MAX)) (PreH7 : (ec <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (a >= INT_MIN)) (PreH10 : (b >= INT_MIN)) (PreH11 : (center >= INT_MIN)) (PreH12 : (ok >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (nv >= INT_MIN)) (PreH15 : (1 <= k)) (PreH16 : (k <= 1000000000)) (PreH17 : (ec = ((2 * nv) - 2))) (PreH18 : (GraphPre nv edges)) (PreH19 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok)) (PreH20 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok)) (PreH21 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p nv center_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** (intArray.full d nv center_dist)
|--
  “ (((@Zlength Int) (next_data)) = ((2 * nv) - 2)) ”

noncomputable def solver_partial_solve_wit_36_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (ec : Int) (ok : Int) (center : Int) (b : Int) (a : Int) (p : Int) (d : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (ec = ((2 * nv) - 2))) (PreH4 : (GraphPre nv edges)) (PreH5 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok)) (PreH6 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full deg_p nv degree_data)
  ** (intArray.full p nv center_parent)
  ** (intArray.full d nv center_dist)
|--
  “ ((0 : Int) <= ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (next_data)) = ((2 * nv) - 2)) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (GraphPre nv edges) ” &&
  “ (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ”
  &&  (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full deg_p nv degree_data)
  ** (intArray.full p nv center_parent)
  ** (intArray.full d nv center_dist)

noncomputable def solver_partial_solve_wit_36 [programVariables : CEnv] : Prop :=
  solver_partial_solve_wit_36_pure (programVariables := programVariables) -> solver_partial_solve_wit_36_aux (programVariables := programVariables)

noncomputable def solver_partial_solve_wit_37_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (ec : Int) (ok : Int) (center : Int) (b : Int) (a : Int) (p : Int) (d : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (ec = ((2 * nv) - 2))) (PreH4 : (GraphPre nv edges)) (PreH5 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok)) (PreH6 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full deg_p nv degree_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p nv center_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** (intArray.full d nv center_dist)
|--
  “ (((@Zlength Int) (degree_data)) = nv) ” &&
  “ ((0 : Int) <= nv) ”
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (ec : Int) (ok : Int) (center : Int) (b : Int) (a : Int) (p : Int) (d : Int) ,
forall (PreH1 : (k <= 9223372036854775807)) (PreH2 : (k >= (-9223372036854775808))) (PreH3 : (a <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (center <= INT_MAX)) (PreH6 : (ok <= INT_MAX)) (PreH7 : (ec <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (a >= INT_MIN)) (PreH10 : (b >= INT_MIN)) (PreH11 : (center >= INT_MIN)) (PreH12 : (ok >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (nv >= INT_MIN)) (PreH15 : (1 <= k)) (PreH16 : (k <= 1000000000)) (PreH17 : (ec = ((2 * nv) - 2))) (PreH18 : (GraphPre nv edges)) (PreH19 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok)) (PreH20 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok)) (PreH21 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full deg_p nv degree_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p nv center_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** (intArray.full d nv center_dist)
|--
  “ ((0 : Int) <= nv) ” &&
  “ (((@Zlength Int) (degree_data)) = nv) ”
)

noncomputable def solver_partial_solve_wit_37_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (ec : Int) (ok : Int) (center : Int) (b : Int) (a : Int) (p : Int) (d : Int) ,
forall (PreH1 : (k <= 9223372036854775807)) (PreH2 : (k >= (-9223372036854775808))) (PreH3 : (a <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (center <= INT_MAX)) (PreH6 : (ok <= INT_MAX)) (PreH7 : (ec <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (a >= INT_MIN)) (PreH10 : (b >= INT_MIN)) (PreH11 : (center >= INT_MIN)) (PreH12 : (ok >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (nv >= INT_MIN)) (PreH15 : (1 <= k)) (PreH16 : (k <= 1000000000)) (PreH17 : (ec = ((2 * nv) - 2))) (PreH18 : (GraphPre nv edges)) (PreH19 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok)) (PreH20 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok)) (PreH21 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full deg_p nv degree_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p nv center_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** (intArray.full d nv center_dist)
|--
  “ ((0 : Int) <= nv) ”

noncomputable def solver_partial_solve_wit_37_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (ec : Int) (ok : Int) (center : Int) (b : Int) (a : Int) (p : Int) (d : Int) ,
forall (PreH1 : (k <= 9223372036854775807)) (PreH2 : (k >= (-9223372036854775808))) (PreH3 : (a <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (center <= INT_MAX)) (PreH6 : (ok <= INT_MAX)) (PreH7 : (ec <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (a >= INT_MIN)) (PreH10 : (b >= INT_MIN)) (PreH11 : (center >= INT_MIN)) (PreH12 : (ok >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (nv >= INT_MIN)) (PreH15 : (1 <= k)) (PreH16 : (k <= 1000000000)) (PreH17 : (ec = ((2 * nv) - 2))) (PreH18 : (GraphPre nv edges)) (PreH19 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok)) (PreH20 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok)) (PreH21 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full deg_p nv degree_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p nv center_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** (intArray.full d nv center_dist)
|--
  “ (((@Zlength Int) (degree_data)) = nv) ”

noncomputable def solver_partial_solve_wit_37_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (ec : Int) (ok : Int) (center : Int) (b : Int) (a : Int) (p : Int) (d : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (ec = ((2 * nv) - 2))) (PreH4 : (GraphPre nv edges)) (PreH5 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok)) (PreH6 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full deg_p nv degree_data)
  ** (intArray.full p nv center_parent)
  ** (intArray.full d nv center_dist)
|--
  “ ((0 : Int) <= nv) ” &&
  “ (((@Zlength Int) (degree_data)) = nv) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (GraphPre nv edges) ” &&
  “ (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ”
  &&  (intArray.full deg_p nv degree_data)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full p nv center_parent)
  ** (intArray.full d nv center_dist)

noncomputable def solver_partial_solve_wit_37 [programVariables : CEnv] : Prop :=
  solver_partial_solve_wit_37_pure (programVariables := programVariables) -> solver_partial_solve_wit_37_aux (programVariables := programVariables)

noncomputable def solver_partial_solve_wit_38_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (ec : Int) (ok : Int) (center : Int) (b : Int) (a : Int) (p : Int) (d : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (ec = ((2 * nv) - 2))) (PreH4 : (GraphPre nv edges)) (PreH5 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok)) (PreH6 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p nv center_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** (intArray.full d nv center_dist)
|--
  “ (((@Zlength Int) (center_parent)) = nv) ” &&
  “ ((0 : Int) <= nv) ”
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (ec : Int) (ok : Int) (center : Int) (b : Int) (a : Int) (p : Int) (d : Int) ,
forall (PreH1 : (k <= 9223372036854775807)) (PreH2 : (k >= (-9223372036854775808))) (PreH3 : (a <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (center <= INT_MAX)) (PreH6 : (ok <= INT_MAX)) (PreH7 : (ec <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (a >= INT_MIN)) (PreH10 : (b >= INT_MIN)) (PreH11 : (center >= INT_MIN)) (PreH12 : (ok >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (nv >= INT_MIN)) (PreH15 : (1 <= k)) (PreH16 : (k <= 1000000000)) (PreH17 : (ec = ((2 * nv) - 2))) (PreH18 : (GraphPre nv edges)) (PreH19 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok)) (PreH20 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok)) (PreH21 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p nv center_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** (intArray.full d nv center_dist)
|--
  “ ((0 : Int) <= nv) ” &&
  “ (((@Zlength Int) (center_parent)) = nv) ”
)

noncomputable def solver_partial_solve_wit_38_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (ec : Int) (ok : Int) (center : Int) (b : Int) (a : Int) (p : Int) (d : Int) ,
forall (PreH1 : (k <= 9223372036854775807)) (PreH2 : (k >= (-9223372036854775808))) (PreH3 : (a <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (center <= INT_MAX)) (PreH6 : (ok <= INT_MAX)) (PreH7 : (ec <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (a >= INT_MIN)) (PreH10 : (b >= INT_MIN)) (PreH11 : (center >= INT_MIN)) (PreH12 : (ok >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (nv >= INT_MIN)) (PreH15 : (1 <= k)) (PreH16 : (k <= 1000000000)) (PreH17 : (ec = ((2 * nv) - 2))) (PreH18 : (GraphPre nv edges)) (PreH19 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok)) (PreH20 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok)) (PreH21 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p nv center_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** (intArray.full d nv center_dist)
|--
  “ ((0 : Int) <= nv) ”

noncomputable def solver_partial_solve_wit_38_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (ec : Int) (ok : Int) (center : Int) (b : Int) (a : Int) (p : Int) (d : Int) ,
forall (PreH1 : (k <= 9223372036854775807)) (PreH2 : (k >= (-9223372036854775808))) (PreH3 : (a <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (center <= INT_MAX)) (PreH6 : (ok <= INT_MAX)) (PreH7 : (ec <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (a >= INT_MIN)) (PreH10 : (b >= INT_MIN)) (PreH11 : (center >= INT_MIN)) (PreH12 : (ok >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (nv >= INT_MIN)) (PreH15 : (1 <= k)) (PreH16 : (k <= 1000000000)) (PreH17 : (ec = ((2 * nv) - 2))) (PreH18 : (GraphPre nv edges)) (PreH19 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok)) (PreH20 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok)) (PreH21 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.full p nv center_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** (intArray.full d nv center_dist)
|--
  “ (((@Zlength Int) (center_parent)) = nv) ”

noncomputable def solver_partial_solve_wit_38_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (ec : Int) (ok : Int) (center : Int) (b : Int) (a : Int) (p : Int) (d : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (ec = ((2 * nv) - 2))) (PreH4 : (GraphPre nv edges)) (PreH5 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok)) (PreH6 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full p nv center_parent)
  ** (intArray.full d nv center_dist)
|--
  “ ((0 : Int) <= nv) ” &&
  “ (((@Zlength Int) (center_parent)) = nv) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (GraphPre nv edges) ” &&
  “ (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ”
  &&  (intArray.full p nv center_parent)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full d nv center_dist)

noncomputable def solver_partial_solve_wit_38 [programVariables : CEnv] : Prop :=
  solver_partial_solve_wit_38_pure (programVariables := programVariables) -> solver_partial_solve_wit_38_aux (programVariables := programVariables)

noncomputable def solver_partial_solve_wit_39_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (ec : Int) (ok : Int) (center : Int) (b : Int) (a : Int) (p : Int) (d : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (ec = ((2 * nv) - 2))) (PreH4 : (GraphPre nv edges)) (PreH5 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok)) (PreH6 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** (intArray.full d nv center_dist)
|--
  “ (((@Zlength Int) (center_dist)) = nv) ” &&
  “ ((0 : Int) <= nv) ”
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (ec : Int) (ok : Int) (center : Int) (b : Int) (a : Int) (p : Int) (d : Int) ,
forall (PreH1 : (k <= 9223372036854775807)) (PreH2 : (k >= (-9223372036854775808))) (PreH3 : (a <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (center <= INT_MAX)) (PreH6 : (ok <= INT_MAX)) (PreH7 : (ec <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (a >= INT_MIN)) (PreH10 : (b >= INT_MIN)) (PreH11 : (center >= INT_MIN)) (PreH12 : (ok >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (nv >= INT_MIN)) (PreH15 : (1 <= k)) (PreH16 : (k <= 1000000000)) (PreH17 : (ec = ((2 * nv) - 2))) (PreH18 : (GraphPre nv edges)) (PreH19 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok)) (PreH20 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok)) (PreH21 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** (intArray.full d nv center_dist)
|--
  “ ((0 : Int) <= nv) ” &&
  “ (((@Zlength Int) (center_dist)) = nv) ”
)

noncomputable def solver_partial_solve_wit_39_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (ec : Int) (ok : Int) (center : Int) (b : Int) (a : Int) (p : Int) (d : Int) ,
forall (PreH1 : (k <= 9223372036854775807)) (PreH2 : (k >= (-9223372036854775808))) (PreH3 : (a <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (center <= INT_MAX)) (PreH6 : (ok <= INT_MAX)) (PreH7 : (ec <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (a >= INT_MIN)) (PreH10 : (b >= INT_MIN)) (PreH11 : (center >= INT_MIN)) (PreH12 : (ok >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (nv >= INT_MIN)) (PreH15 : (1 <= k)) (PreH16 : (k <= 1000000000)) (PreH17 : (ec = ((2 * nv) - 2))) (PreH18 : (GraphPre nv edges)) (PreH19 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok)) (PreH20 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok)) (PreH21 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** (intArray.full d nv center_dist)
|--
  “ ((0 : Int) <= nv) ”

noncomputable def solver_partial_solve_wit_39_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (ec : Int) (ok : Int) (center : Int) (b : Int) (a : Int) (p : Int) (d : Int) ,
forall (PreH1 : (k <= 9223372036854775807)) (PreH2 : (k >= (-9223372036854775808))) (PreH3 : (a <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (center <= INT_MAX)) (PreH6 : (ok <= INT_MAX)) (PreH7 : (ec <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (a >= INT_MIN)) (PreH10 : (b >= INT_MIN)) (PreH11 : (center >= INT_MIN)) (PreH12 : (ok >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (nv >= INT_MIN)) (PreH15 : (1 <= k)) (PreH16 : (k <= 1000000000)) (PreH17 : (ec = ((2 * nv) - 2))) (PreH18 : (GraphPre nv edges)) (PreH19 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok)) (PreH20 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok)) (PreH21 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** (intArray.full d nv center_dist)
|--
  “ (((@Zlength Int) (center_dist)) = nv) ”

noncomputable def solver_partial_solve_wit_39_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (ec : Int) (ok : Int) (center : Int) (b : Int) (a : Int) (d : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (ec = ((2 * nv) - 2))) (PreH4 : (GraphPre nv edges)) (PreH5 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok)) (PreH6 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (intArray.full d nv center_dist)
|--
  “ ((0 : Int) <= nv) ” &&
  “ (((@Zlength Int) (center_dist)) = nv) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (GraphPre nv edges) ” &&
  “ (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ”
  &&  (intArray.full d nv center_dist)
  ** (intArray.full eu (nv - 1) eu_data)
  ** (intArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))

noncomputable def solver_partial_solve_wit_39 [programVariables : CEnv] : Prop :=
  solver_partial_solve_wit_39_pure (programVariables := programVariables) -> solver_partial_solve_wit_39_aux (programVariables := programVariables)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_bfs_safety_wit_1 : bfs_safety_wit_1 (programVariables := programVariables)
  proof_of_bfs_safety_wit_2 : bfs_safety_wit_2 (programVariables := programVariables)
  proof_of_bfs_safety_wit_3 : bfs_safety_wit_3 (programVariables := programVariables)
  proof_of_bfs_safety_wit_4 : bfs_safety_wit_4 (programVariables := programVariables)
  proof_of_bfs_safety_wit_5 : bfs_safety_wit_5 (programVariables := programVariables)
  proof_of_bfs_safety_wit_6 : bfs_safety_wit_6 (programVariables := programVariables)
  proof_of_bfs_safety_wit_7 : bfs_safety_wit_7 (programVariables := programVariables)
  proof_of_bfs_safety_wit_8 : bfs_safety_wit_8 (programVariables := programVariables)
  proof_of_bfs_safety_wit_9 : bfs_safety_wit_9 (programVariables := programVariables)
  proof_of_bfs_safety_wit_10 : bfs_safety_wit_10 (programVariables := programVariables)
  proof_of_bfs_safety_wit_11 : bfs_safety_wit_11 (programVariables := programVariables)
  proof_of_bfs_safety_wit_12 : bfs_safety_wit_12 (programVariables := programVariables)
  proof_of_bfs_safety_wit_13 : bfs_safety_wit_13 (programVariables := programVariables)
  proof_of_bfs_safety_wit_14 : bfs_safety_wit_14 (programVariables := programVariables)
  proof_of_bfs_safety_wit_15 : bfs_safety_wit_15 (programVariables := programVariables)
  proof_of_bfs_safety_wit_16 : bfs_safety_wit_16 (programVariables := programVariables)
  proof_of_bfs_safety_wit_17 : bfs_safety_wit_17 (programVariables := programVariables)
  proof_of_bfs_safety_wit_19 : bfs_safety_wit_19 (programVariables := programVariables)
  proof_of_bfs_safety_wit_20 : bfs_safety_wit_20 (programVariables := programVariables)
  proof_of_bfs_safety_wit_21 : bfs_safety_wit_21 (programVariables := programVariables)
  proof_of_bfs_return_wit_1 : bfs_return_wit_1 (programVariables := programVariables)
  proof_of_bfs_partial_solve_wit_1 : bfs_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_bfs_partial_solve_wit_2 : bfs_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_bfs_partial_solve_wit_3 : bfs_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_bfs_partial_solve_wit_4 : bfs_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_bfs_partial_solve_wit_5 : bfs_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_bfs_partial_solve_wit_6 : bfs_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_bfs_partial_solve_wit_7 : bfs_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_bfs_partial_solve_wit_8 : bfs_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_bfs_partial_solve_wit_9 : bfs_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_bfs_partial_solve_wit_10 : bfs_partial_solve_wit_10 (programVariables := programVariables)
  proof_of_bfs_partial_solve_wit_11 : bfs_partial_solve_wit_11 (programVariables := programVariables)
  proof_of_bfs_partial_solve_wit_12 : bfs_partial_solve_wit_12 (programVariables := programVariables)
  proof_of_bfs_partial_solve_wit_13 : bfs_partial_solve_wit_13 (programVariables := programVariables)
  proof_of_bfs_partial_solve_wit_14 : bfs_partial_solve_wit_14 (programVariables := programVariables)
  proof_of_bfs_partial_solve_wit_15 : bfs_partial_solve_wit_15 (programVariables := programVariables)
  proof_of_bfs_partial_solve_wit_16 : bfs_partial_solve_wit_16 (programVariables := programVariables)
  proof_of_bfs_partial_solve_wit_17 : bfs_partial_solve_wit_17 (programVariables := programVariables)
  proof_of_bfs_partial_solve_wit_18 : bfs_partial_solve_wit_18 (programVariables := programVariables)
  proof_of_bfs_partial_solve_wit_19 : bfs_partial_solve_wit_19 (programVariables := programVariables)
  proof_of_bfs_partial_solve_wit_20 : bfs_partial_solve_wit_20 (programVariables := programVariables)
  proof_of_bfs_partial_solve_wit_21 : bfs_partial_solve_wit_21 (programVariables := programVariables)
  proof_of_bfs_partial_solve_wit_22 : bfs_partial_solve_wit_22 (programVariables := programVariables)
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
  proof_of_solver_safety_wit_23 : solver_safety_wit_23 (programVariables := programVariables)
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
  proof_of_solver_entail_wit_10_1 : solver_entail_wit_10_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_10_2 : solver_entail_wit_10_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_11_1 : solver_entail_wit_11_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_11_2 : solver_entail_wit_11_2 (programVariables := programVariables)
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
  proof_of_solver_partial_solve_wit_34 : solver_partial_solve_wit_34 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_35 : solver_partial_solve_wit_35 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_36 : solver_partial_solve_wit_36 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_37 : solver_partial_solve_wit_37 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_38 : solver_partial_solve_wit_38 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_39 : solver_partial_solve_wit_39 (programVariables := programVariables)
  proof_of_bfs_safety_wit_18 : bfs_safety_wit_18 (programVariables := programVariables)
  proof_of_bfs_entail_wit_1 : bfs_entail_wit_1 (programVariables := programVariables)
  proof_of_bfs_entail_wit_2 : bfs_entail_wit_2 (programVariables := programVariables)
  proof_of_bfs_entail_wit_3 : bfs_entail_wit_3 (programVariables := programVariables)
  proof_of_bfs_entail_wit_4_1 : bfs_entail_wit_4_1 (programVariables := programVariables)
  proof_of_bfs_entail_wit_4_2 : bfs_entail_wit_4_2 (programVariables := programVariables)
  proof_of_bfs_entail_wit_5_1 : bfs_entail_wit_5_1 (programVariables := programVariables)
  proof_of_bfs_entail_wit_5_2 : bfs_entail_wit_5_2 (programVariables := programVariables)
  proof_of_bfs_entail_wit_6 : bfs_entail_wit_6 (programVariables := programVariables)
  proof_of_bfs_entail_wit_7 : bfs_entail_wit_7 (programVariables := programVariables)
  proof_of_solver_safety_wit_22 : solver_safety_wit_22 (programVariables := programVariables)
  proof_of_solver_safety_wit_24 : solver_safety_wit_24 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3 : solver_entail_wit_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_4 : solver_entail_wit_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_5 : solver_entail_wit_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_6 : solver_entail_wit_6 (programVariables := programVariables)
  proof_of_solver_entail_wit_7 : solver_entail_wit_7 (programVariables := programVariables)
  proof_of_solver_entail_wit_8_1 : solver_entail_wit_8_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_8_2 : solver_entail_wit_8_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_9 : solver_entail_wit_9 (programVariables := programVariables)
  proof_of_solver_entail_wit_12 : solver_entail_wit_12 (programVariables := programVariables)
  proof_of_solver_entail_wit_13_1 : solver_entail_wit_13_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_13_2 : solver_entail_wit_13_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_14_1 : solver_entail_wit_14_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_14_2 : solver_entail_wit_14_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_14_3 : solver_entail_wit_14_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_14_4 : solver_entail_wit_14_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_14_5 : solver_entail_wit_14_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_14_6 : solver_entail_wit_14_6 (programVariables := programVariables)
  proof_of_solver_entail_wit_14_7 : solver_entail_wit_14_7 (programVariables := programVariables)
  proof_of_solver_entail_wit_15_1 : solver_entail_wit_15_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_15_2 : solver_entail_wit_15_2 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_23_pure : solver_partial_solve_wit_23_pure (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_34_pure : solver_partial_solve_wit_34_pure (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_35_pure : solver_partial_solve_wit_35_pure (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_36_pure : solver_partial_solve_wit_36_pure (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_37_pure : solver_partial_solve_wit_37_pure (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_38_pure : solver_partial_solve_wit_38_pure (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_39_pure : solver_partial_solve_wit_39_pure (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_goal
