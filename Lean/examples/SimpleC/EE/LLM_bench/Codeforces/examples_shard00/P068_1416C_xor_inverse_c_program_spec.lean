import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P068_1416C_xor_inverse_c_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.solver.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I64))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL input_values : (List Int),
ALL a_before : Int,
ALL tmp_before : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I64))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void))
(fun ((input, (n, (out_inv, out_x))) : Int × Int × Int × Int) =>
  (“ (1 <= ((@Zlength Int) (input_values))) ” &&
  “ (((@Zlength Int) (input_values)) <= 300000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input_values)))) -> (((0 : Int) <= (Znth i input_values (0 : Int))) ∧ ((Znth i input_values (0 : Int)) <= 1000000000))) ” &&
  “ (n = ((@Zlength Int) (input_values))) ”
  &&  (intArray.full input n input_values)
  ** (int64Array2.undef_full ( &( "cost" ) ) 30 2)
  ** ((( &( "a" ) )) # Ptr |-> (a_before))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_before))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)))
(fun ((input, (n, (out_inv, out_x))) : Int × Int × Int × Int) (_ : Unit) =>
  (EX inv : Int, EX x : Int, EX cost_post : (List (List Int)),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_lib.Spec  input_values ((@Prod.mk Int Int) (inv) (x))) ”
  &&  (intArray.full input n input_values)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 cost_post)
  ** ((( &( "a" ) )) # Ptr |-> ((0 : Int)))
  ** ((( &( "tmp" ) )) # Ptr |-> ((0 : Int)))
  ** ((out_inv) # Int64 |-> (inv))
  ** ((out_x) # Int |-> (x)))) F)

noncomputable def FnPtrSpec.solver.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "solver" ) ) (Specs.solver.default (programVariables := programVariables))

noncomputable def Specs.free.free_int [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic CT_void))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL cap : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void))], (CT_basic CT_void))
(fun (ptr : Int) =>
  (“ ((0 : Int) <= cap) ”
  &&  (intArray.undef_full ptr cap)))
(fun (ptr : Int) (_ : Unit) =>
  (TT && emp )) F)

noncomputable def FnPtrSpec.free.free_int [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "free" ) ) (Specs.free.free_int (programVariables := programVariables))

noncomputable def Specs.malloc.malloc_int [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Unsigned I32))], (CT_pointer (CT_basic CT_void))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL cap : Int,
naive_C_Rules.HoareFun ([(CT_basic (CT_int Unsigned I32))], (CT_pointer (CT_basic CT_void)))
(fun (size : Int) =>
  (“ ((0 : Int) <= cap) ” &&
  “ (size = (cap * sizeof(INT))) ”
  &&  emp))
(fun (size : Int) (retval : Int) =>
  (EX cells : (List (Option Int)),
  “ (retval ≠ (0 : Int)) ” &&
  “ (((@Zlength (Option Int)) (cells)) = cap) ”
  &&  (intArray.mixed_full retval cap cells))) F)

noncomputable def FnPtrSpec.malloc.malloc_int [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "malloc" ) ) (Specs.malloc.malloc_int (programVariables := programVariables))

noncomputable def Specs.solve.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL __default : (List Int),
ALL n_total : Int,
ALL a_p : Int,
ALL tmp_p : Int,
ALL capacity : Int,
ALL before : (List Int),
ALL scratch : (List (Option Int)),
ALL cost_before : (List (List Int)),
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void))
(fun ((l, (r, bit)) : Int × Int × Int) =>
  (“ ((0 : Int) <= l) ” &&
  “ (l <= r) ” &&
  “ (r <= n_total) ” &&
  “ (n_total <= 300000) ” &&
  “ ((-1) <= bit) ” &&
  “ (bit < 30) ” &&
  “ (((@Zlength Int) (before)) = n_total) ” &&
  “ (((@Zlength (Option Int)) (scratch)) = n_total) ” &&
  “ (((@Zlength (List Int)) (cost_before)) = 30) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) ” &&
  “ (CostBound cost_before capacity) ” &&
  “ forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b cost_before __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b cost_before __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b cost_before __default) (0 : Int))))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n_total)) -> (((0 : Int) <= (Znth i before (0 : Int))) ∧ ((Znth i before (0 : Int)) <= 1000000000))) ”
  &&  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p n_total before)
  ** (intArray.mixed_full tmp_p n_total scratch)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 cost_before)))
(fun ((l, (r, bit)) : Int × Int × Int) (_ : Unit) =>
  (EX after : (List Int), EX scratch_after : (List (Option Int)), EX cost_after : (List (List Int)),
  “ (SolveEffect before after cost_before cost_after l r bit) ” &&
  “ (CostBound cost_after (capacity + (((bit + 1) * (r - l)) * (r - l)))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n_total)) -> (((0 : Int) <= (Znth i after (0 : Int))) ∧ ((Znth i after (0 : Int)) <= 1000000000))) ”
  &&  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p n_total after)
  ** (intArray.mixed_full tmp_p n_total scratch_after)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 cost_after))) F)

noncomputable def FnPtrSpec.solve.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "solve" ) ) (Specs.solve.default (programVariables := programVariables))

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program_spec
