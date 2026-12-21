import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program_spec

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

local instance P057_1067B_multihedgehog_c_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.solver.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I64)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL __default : (Int × Int),
ALL nv : Int,
ALL edges : (List (Int × Int)),
ALL eu_data : (List Int),
ALL ev_data : (List Int),
ALL n_before : Int,
ALL head_before : Int,
ALL to_before : Int,
ALL next_before : Int,
ALL deg_before : Int,
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I64)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic (CT_int Signed I32)))
(fun ((nn, (k, (eu, ev))) : Int × Int × Int × Int) =>
  (“ (1 <= nv) ” &&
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
  ** ((( &( "n" ) )) # Int |-> (n_before))
  ** ((( &( "head" ) )) # Ptr |-> (head_before))
  ** ((( &( "to" ) )) # Ptr |-> (to_before))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_before))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_before))))
(fun ((nn, (k, (eu, ev))) : Int × Int × Int × Int) (retval : Int) =>
  (EX head_after : Int, EX to_after : Int, EX next_after : Int, EX deg_after : Int,
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges retval) ”
  &&  (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_after))
  ** ((( &( "to" ) )) # Ptr |-> (to_after))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_after))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_after)))) F)

noncomputable def FnPtrSpec.solver.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "solver" ) ) (Specs.solver.default (programVariables := programVariables))

noncomputable def Specs.bfs.bfs_run [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL nv : Int,
ALL edges : (List (Int × Int)),
ALL head_p : Int,
ALL to_p : Int,
ALL next_p : Int,
ALL head_data : (List Int),
ALL to_data : (List Int),
ALL next_data : (List Int),
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic (CT_int Signed I32)))
(fun ((src, (parent, dist)) : Int × Int × Int) =>
  (“ (1 <= nv) ” &&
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
  ** (intArray.full_shape dist nv)))
(fun ((src, (parent, dist)) : Int × Int × Int) (retval : Int) =>
  (EX parent_data : (List Int), EX dist_data : (List Int),
  “ (BFSResult nv edges src parent_data dist_data retval) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (intArray.full head_p nv head_data)
  ** (intArray.full to_p ((2 * nv) - 2) to_data)
  ** (intArray.full next_p ((2 * nv) - 2) next_data)
  ** (intArray.full parent nv parent_data)
  ** (intArray.full dist nv dist_data))) F)

noncomputable def FnPtrSpec.bfs.bfs_run [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "bfs" ) ) (Specs.bfs.bfs_run (programVariables := programVariables))

noncomputable def Specs.free.free_int [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic CT_void))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL cap : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void))], (CT_basic CT_void))
(fun (ptr : Int) =>
  (EX values : (List Int),
  “ ((0 : Int) <= cap) ” &&
  “ (((@Zlength Int) (values)) = cap) ”
  &&  (intArray.full ptr cap values)))
(fun (ptr : Int) (_ : Unit) =>
  (TT && emp )) F)

noncomputable def FnPtrSpec.free.free_int [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "free" ) ) (Specs.free.free_int (programVariables := programVariables))

noncomputable def Specs.calloc.calloc_int [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Unsigned I32)), (CT_basic (CT_int Unsigned I32))], (CT_pointer (CT_basic CT_void))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL cap : Int,
naive_C_Rules.HoareFun ([(CT_basic (CT_int Unsigned I32)), (CT_basic (CT_int Unsigned I32))], (CT_pointer (CT_basic CT_void)))
(fun ((nmemb, size) : Int × Int) =>
  (“ ((0 : Int) <= cap) ” &&
  “ (nmemb = cap) ” &&
  “ (size = sizeof(INT)) ”
  &&  emp))
(fun ((nmemb, size) : Int × Int) (retval : Int) =>
  (“ (retval ≠ (0 : Int)) ”
  &&  (intArray.full retval cap ((@repeat_Z Int) ((0 : Int)) (cap))))) F)

noncomputable def FnPtrSpec.calloc.calloc_int [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "calloc" ) ) (Specs.calloc.calloc_int (programVariables := programVariables))

noncomputable def Specs.malloc.malloc_int [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Unsigned I32))], (CT_pointer (CT_basic CT_void))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL cap : Int,
naive_C_Rules.HoareFun ([(CT_basic (CT_int Unsigned I32))], (CT_pointer (CT_basic CT_void)))
(fun (size : Int) =>
  (“ ((0 : Int) <= cap) ” &&
  “ (size = (cap * sizeof(INT))) ”
  &&  emp))
(fun (size : Int) (retval : Int) =>
  (“ (retval ≠ (0 : Int)) ”
  &&  (intArray.undef_full retval cap))) F)

noncomputable def FnPtrSpec.malloc.malloc_int [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "malloc" ) ) (Specs.malloc.malloc_int (programVariables := programVariables))

noncomputable def Specs.malloc.malloc_shape [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Unsigned I32))], (CT_pointer (CT_basic CT_void))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL cap : Int,
naive_C_Rules.HoareFun ([(CT_basic (CT_int Unsigned I32))], (CT_pointer (CT_basic CT_void)))
(fun (size : Int) =>
  (“ ((0 : Int) <= cap) ” &&
  “ (size = (cap * sizeof(INT))) ”
  &&  emp))
(fun (size : Int) (retval : Int) =>
  (“ (retval ≠ (0 : Int)) ”
  &&  (intArray.full_shape retval cap))) F)

noncomputable def FnPtrSpec.malloc.malloc_shape [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "malloc" ) ) (Specs.malloc.malloc_shape (programVariables := programVariables))

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program_spec
