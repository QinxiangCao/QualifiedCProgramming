import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_c_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P073_400E_inna_and_binary_logic_c_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.solver.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I64)))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL __default : (Int × Int),
ALL initial_a : (List Int),
ALL updates : (List (Int × Int)),
ALL positions_data : (List Int),
ALL values_data : (List Int),
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I64)))], (CT_basic CT_void))
(fun ((size, (input, (m, (positions, (values, out))))) : Int × Int × Int × Int × Int × Int) =>
  (“ (1 <= ((@Zlength Int) (initial_a))) ” &&
  “ (((@Zlength Int) (initial_a)) <= 100000) ” &&
  “ (1 <= ((@Zlength (Int × Int)) (updates))) ” &&
  “ (((@Zlength (Int × Int)) (updates)) <= 100000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (initial_a)))) -> (((0 : Int) <= (Znth i initial_a (0 : Int))) ∧ ((Znth i initial_a (0 : Int)) <= 100000))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (updates)))) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth i updates __default)))) ∧ (((@Prod.fst Int Int) ((Znth i updates __default))) < ((@Zlength Int) (initial_a)))) ∧ (((0 : Int) <= ((@Prod.snd Int Int) ((Znth i updates __default)))) ∧ (((@Prod.snd Int Int) ((Znth i updates __default))) <= 100000)))) ” &&
  “ (size = ((@Zlength Int) (initial_a))) ” &&
  “ (m = ((@Zlength (Int × Int)) (updates))) ” &&
  “ (((@Zlength Int) (positions_data)) = m) ” &&
  “ (((@Zlength Int) (values_data)) = m) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> ((((@Prod.fst Int Int) ((Znth i updates __default))) = (Znth i positions_data (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth i updates __default))) = (Znth i values_data (0 : Int))))) ”
  &&  (intArray.full input size initial_a)
  ** (intArray.full positions m positions_data)
  ** (intArray.full values m values_data)
  ** (int64Array.undef_full out m)
  ** ((( &( "n" ) )) # Int |->_)
  ** ((( &( "pref" ) )) # Ptr |->_)
  ** ((( &( "suff" ) )) # Ptr |->_)
  ** ((( &( "cnt" ) )) # Ptr |->_)
  ** ((( &( "len" ) )) # Ptr |->_)))
(fun ((size, (input, (m, (positions, (values, out))))) : Int × Int × Int × Int × Int × Int) (_ : Unit) =>
  (EX result : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_lib.Spec  initial_a updates result) ”
  &&  (intArray.full input size initial_a)
  ** (intArray.full positions m positions_data)
  ** (intArray.full values m values_data)
  ** (int64Array.full out m result)
  ** ((( &( "n" ) )) # Int |-> (size))
  ** ((( &( "pref" ) )) # Ptr |-> ((0 : Int)))
  ** ((( &( "suff" ) )) # Ptr |-> ((0 : Int)))
  ** ((( &( "cnt" ) )) # Ptr |-> ((0 : Int)))
  ** ((( &( "len" ) )) # Ptr |-> ((0 : Int))))) F)

noncomputable def FnPtrSpec.solver.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "solver" ) ) (Specs.solver.default (programVariables := programVariables))

noncomputable def Specs.update.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL N : Int,
ALL PP : Int,
ALL SP : Int,
ALL CP : Int,
ALL LP : Int,
ALL xs : (List Int),
ALL pr : (List Int),
ALL su : (List Int),
ALL ct : (List Int),
ALL ln : (List Int),
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void))
(fun ((v, (l, (r, (p, x)))) : Int × Int × Int × Int × Int) =>
  (“ (1 <= N) ” &&
  “ (N <= 100000) ” &&
  “ (1 <= v) ” &&
  “ (v < (4 * N)) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l <= p) ” &&
  “ (p < r) ” &&
  “ (r <= N) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x <= 100000) ” &&
  “ (((@Zlength Int) (xs)) = N) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < N)) -> (((0 : Int) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 100000))) ” &&
  “ (P073Layout N v l r) ” &&
  “ (P073Tree N v l r xs pr su ct ln) ” &&
  “ (P073BufferBounds N pr su ct ln) ”
  &&  ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
  ** (intArray.full PP (68 * N) pr)
  ** (intArray.full SP (68 * N) su)
  ** (int64Array.full CP (68 * N) ct)
  ** (intArray.full LP (4 * N) ln)))
(fun ((v, (l, (r, (p, x)))) : Int × Int × Int × Int × Int) (_ : Unit) =>
  (EX pr1 : (List Int), EX su1 : (List Int), EX ct1 : (List Int),
  “ (P073Tree N v l r ((@replace_Znth Int) (p) (x) (xs)) pr1 su1 ct1 ln) ” &&
  “ (P073OutsideTree N v l r pr su ct ln pr1 su1 ct1 ln) ” &&
  “ (P073BufferBounds N pr1 su1 ct1 ln) ”
  &&  ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
  ** (intArray.full PP (68 * N) pr1)
  ** (intArray.full SP (68 * N) su1)
  ** (int64Array.full CP (68 * N) ct1)
  ** (intArray.full LP (4 * N) ln))) F)

noncomputable def FnPtrSpec.update.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "update" ) ) (Specs.update.default (programVariables := programVariables))

noncomputable def Specs.build.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL N : Int,
ALL PP : Int,
ALL SP : Int,
ALL CP : Int,
ALL LP : Int,
ALL xs : (List Int),
ALL pr : (List Int),
ALL su : (List Int),
ALL ct : (List Int),
ALL ln : (List Int),
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void))
(fun ((v, (l, (r, a))) : Int × Int × Int × Int) =>
  (“ (1 <= N) ” &&
  “ (N <= 100000) ” &&
  “ (1 <= v) ” &&
  “ (v < (4 * N)) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l < r) ” &&
  “ (r <= N) ” &&
  “ (((@Zlength Int) (xs)) = N) ” &&
  “ (((@Zlength Int) (ln)) = (4 * N)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < N)) -> (((0 : Int) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 100000))) ” &&
  “ (P073Layout N v l r) ” &&
  “ (P073ZeroTree N v l r pr su ct ln) ” &&
  “ (P073BufferBounds N pr su ct ln) ”
  &&  ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
  ** (intArray.full a N xs)
  ** (intArray.full PP (68 * N) pr)
  ** (intArray.full SP (68 * N) su)
  ** (int64Array.full CP (68 * N) ct)
  ** (intArray.full LP (4 * N) ln)))
(fun ((v, (l, (r, a))) : Int × Int × Int × Int) (_ : Unit) =>
  (EX pr1 : (List Int), EX su1 : (List Int), EX ct1 : (List Int), EX ln1 : (List Int),
  “ (P073Tree N v l r xs pr1 su1 ct1 ln1) ” &&
  “ (P073OutsideTree N v l r pr su ct ln pr1 su1 ct1 ln1) ” &&
  “ (P073BufferBounds N pr1 su1 ct1 ln1) ”
  &&  ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
  ** (intArray.full a N xs)
  ** (intArray.full PP (68 * N) pr1)
  ** (intArray.full SP (68 * N) su1)
  ** (int64Array.full CP (68 * N) ct1)
  ** (intArray.full LP (4 * N) ln1))) F)

noncomputable def FnPtrSpec.build.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "build" ) ) (Specs.build.default (programVariables := programVariables))

noncomputable def Specs.pull.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL N : Int,
ALL PP : Int,
ALL SP : Int,
ALL CP : Int,
ALL LP : Int,
ALL pr : (List Int),
ALL su : (List Int),
ALL ct : (List Int),
ALL ln : (List Int),
ALL xs : (List Int),
ALL ys : (List Int),
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32))], (CT_basic CT_void))
(fun (v : Int) =>
  (“ (1 <= N) ” &&
  “ (N <= 100000) ” &&
  “ (1 <= v) ” &&
  “ (((2 * v) + 1) < (4 * N)) ” &&
  “ ((0 : Int) < ((@Zlength Int) (xs))) ” &&
  “ ((0 : Int) < ((@Zlength Int) (ys))) ” &&
  “ ((((@Zlength Int) (xs)) + ((@Zlength Int) (ys))) <= N) ” &&
  “ (((@Znth Int) (v) (ln) ((0 : Int))) = (((@Zlength Int) (xs)) + ((@Zlength Int) (ys)))) ” &&
  “ (((@Znth Int) ((2 * v)) (ln) ((0 : Int))) = ((@Zlength Int) (xs))) ” &&
  “ (((@Znth Int) (((2 * v) + 1)) (ln) ((0 : Int))) = ((@Zlength Int) (ys))) ” &&
  “ (P073NodePrefix N (2 * v) 17 xs pr su ct) ” &&
  “ (P073NodePrefix N ((2 * v) + 1) 17 ys pr su ct) ” &&
  “ (P073BufferBounds N pr su ct ln) ”
  &&  ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
  ** (intArray.full PP (68 * N) pr)
  ** (intArray.full SP (68 * N) su)
  ** (int64Array.full CP (68 * N) ct)
  ** (intArray.full LP (4 * N) ln)))
(fun (v : Int) (_ : Unit) =>
  (EX pr1 : (List Int), EX su1 : (List Int), EX ct1 : (List Int),
  “ (P073NodePrefix N v 17 (xs ++ ys) pr1 su1 ct1) ” &&
  “ (P073NodeFrame N v 17 pr su ct pr1 su1 ct1) ” &&
  “ (P073BufferBounds N pr1 su1 ct1 ln) ”
  &&  ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
  ** (intArray.full PP (68 * N) pr1)
  ** (intArray.full SP (68 * N) su1)
  ** (int64Array.full CP (68 * N) ct1)
  ** (intArray.full LP (4 * N) ln))) F)

noncomputable def FnPtrSpec.pull.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "pull" ) ) (Specs.pull.default (programVariables := programVariables))

noncomputable def Specs.free.free_int [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic CT_void))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL cap : Int,
ALL contents : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void))], (CT_basic CT_void))
(fun (ptr : Int) =>
  ((intArray.full ptr cap contents)))
(fun (ptr : Int) (_ : Unit) =>
  (TT && emp )) F)

noncomputable def FnPtrSpec.free.free_int [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "free" ) ) (Specs.free.free_int (programVariables := programVariables))

noncomputable def Specs.free.free_int64 [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic CT_void))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL cap : Int,
ALL contents : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void))], (CT_basic CT_void))
(fun (ptr : Int) =>
  ((int64Array.full ptr cap contents)))
(fun (ptr : Int) (_ : Unit) =>
  (TT && emp )) F)

noncomputable def FnPtrSpec.free.free_int64 [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "free" ) ) (Specs.free.free_int64 (programVariables := programVariables))

noncomputable def Specs.calloc.calloc_int [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Unsigned I32)), (CT_basic (CT_int Unsigned I32))], (CT_pointer (CT_basic CT_void))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_basic (CT_int Unsigned I32)), (CT_basic (CT_int Unsigned I32))], (CT_pointer (CT_basic CT_void)))
(fun ((count, size) : Int × Int) =>
  (“ ((0 : Int) < count) ” &&
  “ ((count * size) <= INT_MAX) ” &&
  “ (size = sizeof(INT)) ”
  &&  emp))
(fun ((count, size) : Int × Int) (retval : Int) =>
  (“ (retval ≠ (0 : Int)) ”
  &&  (intArray.full retval count ((@repeat_Z Int) ((0 : Int)) (count))))) F)

noncomputable def FnPtrSpec.calloc.calloc_int [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "calloc" ) ) (Specs.calloc.calloc_int (programVariables := programVariables))

noncomputable def Specs.calloc.calloc_int64 [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Unsigned I32)), (CT_basic (CT_int Unsigned I32))], (CT_pointer (CT_basic CT_void))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_basic (CT_int Unsigned I32)), (CT_basic (CT_int Unsigned I32))], (CT_pointer (CT_basic CT_void)))
(fun ((count, size) : Int × Int) =>
  (“ ((0 : Int) < count) ” &&
  “ ((count * size) <= INT_MAX) ” &&
  “ (size = sizeof(INT64)) ”
  &&  emp))
(fun ((count, size) : Int × Int) (retval : Int) =>
  (“ (retval ≠ (0 : Int)) ”
  &&  (int64Array.full retval count ((@repeat_Z Int) ((0 : Int)) (count))))) F)

noncomputable def FnPtrSpec.calloc.calloc_int64 [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "calloc" ) ) (Specs.calloc.calloc_int64 (programVariables := programVariables))

noncomputable def Specs.malloc.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Unsigned I32))], (CT_pointer (CT_basic CT_void))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL cap : Int,
naive_C_Rules.HoareFun ([(CT_basic (CT_int Unsigned I32))], (CT_pointer (CT_basic CT_void)))
(fun (size : Int) =>
  (“ ((0 : Int) < cap) ” &&
  “ (size = (cap * sizeof(INT))) ” &&
  “ (size <= INT_MAX) ”
  &&  emp))
(fun (size : Int) (retval : Int) =>
  (“ (retval ≠ (0 : Int)) ”
  &&  (intArray.undef_full retval cap))) F)

noncomputable def FnPtrSpec.malloc.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "malloc" ) ) (Specs.malloc.default (programVariables := programVariables))

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_c_program_spec
