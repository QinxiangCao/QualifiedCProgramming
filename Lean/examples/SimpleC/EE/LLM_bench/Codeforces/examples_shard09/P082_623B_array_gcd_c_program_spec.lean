import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program
open CF09P082
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P082_623B_array_gcd_c_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.solver.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I64)), (CT_basic (CT_int Signed I64)), (CT_pointer (CT_basic (CT_int Signed I64)))], (CT_basic (CT_int Signed I64))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL values : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I64)), (CT_basic (CT_int Signed I64)), (CT_pointer (CT_basic (CT_int Signed I64)))], (CT_basic (CT_int Signed I64)))
(fun ((arr, (n, (a, (b, primes)))) : Int × Int × Int × Int × Int) =>
  (“ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((2 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ”
  &&  (intArray.full arr n values)
  ** (int64Array.full_shape primes 256)))
(fun ((arr, (n, (a, (b, primes)))) : Int × Int × Int × Int × Int) (retval : Int) =>
  (“ (Spec a b values retval) ”
  &&  (intArray.full arr n values)
  ** (int64Array.full_shape primes 256))) F)

noncomputable def FnPtrSpec.solver.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "solver" ) ) (Specs.solver.default (programVariables := programVariables))

noncomputable def Specs.cost_for_prime.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I64)), (CT_basic (CT_int Signed I64)), (CT_basic (CT_int Signed I64))], (CT_basic (CT_int Signed I64))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL values : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I64)), (CT_basic (CT_int Signed I64)), (CT_basic (CT_int Signed I64))], (CT_basic (CT_int Signed I64)))
(fun ((arr, (n, (a, (b, p)))) : Int × Int × Int × Int × Int) =>
  (“ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((2 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000))) ” &&
  “ (2 <= p) ”
  &&  (intArray.full arr n values)))
(fun ((arr, (n, (a, (b, p)))) : Int × Int × Int × Int × Int) (retval : Int) =>
  ((“ (CostForPrime values a b p retval) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval <= 2000000000000000) ”
  &&  (intArray.full arr n values))
  ||
  (“ (CostForPrime values a b p retval) ” &&
  “ (retval = 4611686018427387904) ”
  &&  (intArray.full arr n values)))) F)

noncomputable def FnPtrSpec.cost_for_prime.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "cost_for_prime" ) ) (Specs.cost_for_prime.default (programVariables := programVariables))

noncomputable def Specs.add_factors.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I64)), (CT_pointer (CT_basic (CT_int Signed I64))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL v0 : Int,
ALL k0 : Int,
ALL pre : (List Int),
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I64)), (CT_pointer (CT_basic (CT_int Signed I64))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void))
(fun ((v, (primes, nprime)) : Int × Int × Int) =>
  (“ (v = v0) ” &&
  “ (1 <= v0) ” &&
  “ (v0 <= 1000000001) ” &&
  “ ((0 : Int) <= k0) ” &&
  “ (k0 <= 200) ” &&
  “ (((@Zlength Int) (pre)) = k0) ”
  &&  ((nprime) # Int |-> (k0))
  ** (int64Array.seg primes (0 : Int) k0 pre)
  ** (int64Array.seg_shape primes k0 256)))
(fun ((v, (primes, nprime)) : Int × Int × Int) (_ : Unit) =>
  (EX fs : (List Int),
  “ (AddFactorsResult v0 fs) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (fs))) ” &&
  “ (((@Zlength Int) (fs)) <= 30) ”
  &&  ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs)))))
  ** (int64Array.seg primes (0 : Int) (k0 + ((@Zlength Int) (fs))) (pre ++ fs))
  ** (int64Array.seg_shape primes (k0 + ((@Zlength Int) (fs))) 256))) F)

noncomputable def FnPtrSpec.add_factors.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "add_factors" ) ) (Specs.add_factors.default (programVariables := programVariables))

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program_spec
