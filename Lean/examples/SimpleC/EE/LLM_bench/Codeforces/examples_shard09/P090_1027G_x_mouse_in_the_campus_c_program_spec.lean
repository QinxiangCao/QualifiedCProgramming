import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P090_1027G_x_mouse_in_the_campus_c_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.solver.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Unsigned I64)), (CT_basic (CT_int Unsigned I64))], (CT_basic (CT_int Unsigned I64))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_basic (CT_int Unsigned I64)), (CT_basic (CT_int Unsigned I64))], (CT_basic (CT_int Unsigned I64)))
(fun ((m, x) : Int × Int) =>
  (“ (2 <= m) ” &&
  “ (m <= 100000000000000) ” &&
  “ (1 <= x) ” &&
  “ (x < m) ” &&
  “ (Pre m x) ”
  &&  (uint64Array.undef_full ( &( "pr" ) ) 64)
  ** (uint64Array.undef_full ( &( "pe" ) ) 64)
  ** ((( &( "nf" ) )) # Int |->_)
  ** ((( &( "x_" ) )) # UInt64 |->_)
  ** ((( &( "total_" ) )) # UInt64 |->_)))
(fun ((m, x) : Int × Int) (retval : Int) =>
  (EX factor_count : Int, EX base : Int, EX accumulator : Int,
  “ (Spec m x retval) ” &&
  “ ((0 : Int) <= factor_count) ” &&
  “ (factor_count <= 64) ”
  &&  (uint64Array.seg_shape ( &( "pr" ) ) (0 : Int) factor_count)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg_shape ( &( "pe" ) ) (0 : Int) factor_count)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (base))
  ** ((( &( "total_" ) )) # UInt64 |-> (accumulator)))) F)

noncomputable def FnPtrSpec.solver.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "solver" ) ) (Specs.solver.default (programVariables := programVariables))

noncomputable def Specs.walk.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Unsigned I64)), (CT_basic (CT_int Unsigned I64)), (CT_basic (CT_int Unsigned I64))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL m : Int,
ALL x_value : Int,
ALL factor_count : Int,
ALL before : Int,
ALL pr_values : (List Int),
ALL pe_values : (List Int),
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Unsigned I64)), (CT_basic (CT_int Unsigned I64)), (CT_basic (CT_int Unsigned I64))], (CT_basic CT_void))
(fun ((i, (d, (phi, ord))) : Int × Int × Int × Int) =>
  (“ (((@Zlength Int) (pr_values)) = factor_count) ” &&
  “ (((@Zlength Int) (pe_values)) = factor_count) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= factor_count) ” &&
  “ (WalkGlobalBounds m x_value) ” &&
  “ (WalkMachineBounds m d phi ord) ” &&
  “ ((0 : Int) < ord) ” &&
  “ (ValidFactorTable m pr_values pe_values) ” &&
  “ (PrefixChoice pr_values pe_values x_value i d phi ord) ” &&
  “ (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d))) ”
  &&  (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> (before))))
(fun ((i, (d, (phi, ord))) : Int × Int × Int × Int) (_ : Unit) =>
  ((uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> ((before + (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d))))))) F)

noncomputable def FnPtrSpec.walk.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "walk" ) ) (Specs.walk.default (programVariables := programVariables))

noncomputable def Specs.order.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Unsigned I64)), (CT_basic (CT_int Unsigned I64)), (CT_basic (CT_int Unsigned I64))], (CT_basic (CT_int Unsigned I64))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL x0 : Int,
ALL modulus0 : Int,
ALL phi0 : Int,
naive_C_Rules.HoareFun ([(CT_basic (CT_int Unsigned I64)), (CT_basic (CT_int Unsigned I64)), (CT_basic (CT_int Unsigned I64))], (CT_basic (CT_int Unsigned I64)))
(fun ((x, (modulus, phi)) : Int × Int × Int) =>
  (“ (x = x0) ” &&
  “ (modulus = modulus0) ” &&
  “ (phi = phi0) ” &&
  “ (modulus0 <= 100000000000000) ” &&
  “ (OrderInput x0 modulus0 phi0) ”
  &&  emp))
(fun ((x, (modulus, phi)) : Int × Int × Int) (retval : Int) =>
  (“ (OrderResult x0 modulus0 retval) ”
  &&  emp)) F)

noncomputable def FnPtrSpec.order.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "order" ) ) (Specs.order.default (programVariables := programVariables))

noncomputable def Specs.gcd_.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Unsigned I64)), (CT_basic (CT_int Unsigned I64))], (CT_basic (CT_int Unsigned I64))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL a0 : Int,
ALL b0 : Int,
naive_C_Rules.HoareFun ([(CT_basic (CT_int Unsigned I64)), (CT_basic (CT_int Unsigned I64))], (CT_basic (CT_int Unsigned I64)))
(fun ((a, b) : Int × Int) =>
  (“ (a = a0) ” &&
  “ (b = b0) ” &&
  “ ((0 : Int) <= a0) ” &&
  “ (a0 <= 100000000000000) ” &&
  “ ((0 : Int) <= b0) ” &&
  “ (b0 <= 100000000000000) ”
  &&  emp))
(fun ((a, b) : Int × Int) (retval : Int) =>
  (“ (retval = (Zgcd (a0) (b0))) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval <= (a0 + b0)) ”
  &&  emp)) F)

noncomputable def FnPtrSpec.gcd_.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "gcd_" ) ) (Specs.gcd_.default (programVariables := programVariables))

noncomputable def Specs.powmod.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Unsigned I64)), (CT_basic (CT_int Unsigned I64)), (CT_basic (CT_int Unsigned I64))], (CT_basic (CT_int Unsigned I64))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL base : Int,
ALL exponent : Int,
ALL modulus0 : Int,
naive_C_Rules.HoareFun ([(CT_basic (CT_int Unsigned I64)), (CT_basic (CT_int Unsigned I64)), (CT_basic (CT_int Unsigned I64))], (CT_basic (CT_int Unsigned I64)))
(fun ((b, (e, modulus)) : Int × Int × Int) =>
  (“ (b = base) ” &&
  “ (e = exponent) ” &&
  “ (modulus = modulus0) ” &&
  “ (1 <= modulus0) ” &&
  “ (modulus0 <= 100000000000000) ” &&
  “ ((0 : Int) <= base) ” &&
  “ (base <= 18446744073709551615) ” &&
  “ ((0 : Int) <= exponent) ” &&
  “ (exponent <= 100000000000000) ”
  &&  emp))
(fun ((b, (e, modulus)) : Int × Int × Int) (retval : Int) =>
  (“ (retval = (Z.rem (Z.pow (base) (exponent)) modulus0)) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < modulus0) ”
  &&  emp)) F)

noncomputable def FnPtrSpec.powmod.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "powmod" ) ) (Specs.powmod.default (programVariables := programVariables))

noncomputable def Specs.mulmod.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Unsigned I64)), (CT_basic (CT_int Unsigned I64)), (CT_basic (CT_int Unsigned I64))], (CT_basic (CT_int Unsigned I64))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL a0 : Int,
ALL b0 : Int,
ALL modulus0 : Int,
naive_C_Rules.HoareFun ([(CT_basic (CT_int Unsigned I64)), (CT_basic (CT_int Unsigned I64)), (CT_basic (CT_int Unsigned I64))], (CT_basic (CT_int Unsigned I64)))
(fun ((a, (b, modulus)) : Int × Int × Int) =>
  (“ (a = a0) ” &&
  “ (b = b0) ” &&
  “ (modulus = modulus0) ” &&
  “ (1 <= modulus0) ” &&
  “ (modulus0 <= 100000000000000) ” &&
  “ ((0 : Int) <= a0) ” &&
  “ (a0 <= 18446744073709551615) ” &&
  “ ((0 : Int) <= b0) ” &&
  “ (b0 <= 18446744073709551615) ”
  &&  emp))
(fun ((a, (b, modulus)) : Int × Int × Int) (retval : Int) =>
  (“ (retval = (Z.rem (a0 * b0) modulus0)) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < modulus0) ”
  &&  emp)) F)

noncomputable def FnPtrSpec.mulmod.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "mulmod" ) ) (Specs.mulmod.default (programVariables := programVariables))

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program_spec
