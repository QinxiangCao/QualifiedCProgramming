import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P091_1063D_candies_for_children_c_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.solver.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I64)), (CT_basic (CT_int Signed I64)), (CT_basic (CT_int Signed I64)), (CT_basic (CT_int Signed I64))], (CT_basic (CT_int Signed I64))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I64)), (CT_basic (CT_int Signed I64)), (CT_basic (CT_int Signed I64)), (CT_basic (CT_int Signed I64))], (CT_basic (CT_int Signed I64)))
(fun ((n, (l, (r, k))) : Int × Int × Int × Int) =>
  (“ (1 <= n) ” &&
  “ (n <= 100000000000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 100000000000) ” &&
  “ (1 <= l) ” &&
  “ (l <= n) ” &&
  “ (1 <= r) ” &&
  “ (r <= n) ”
  &&  emp))
(fun ((n, (l, (r, k))) : Int × Int × Int × Int) (retval : Int) =>
  (“ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_lib.Spec  n l r k retval) ”
  &&  emp)) F)

noncomputable def FnPtrSpec.solver.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "solver" ) ) (Specs.solver.default (programVariables := programVariables))

noncomputable def Specs.check.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I64)), (CT_basic (CT_int Signed I64)), (CT_basic (CT_int Signed I64)), (CT_basic (CT_int Signed I64)), (CT_basic (CT_int Signed I64)), (CT_basic (CT_int Signed I64)), (CT_basic (CT_int Signed I64)), (CT_pointer (CT_basic (CT_int Signed I64)))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL old_best : Int,
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I64)), (CT_basic (CT_int Signed I64)), (CT_basic (CT_int Signed I64)), (CT_basic (CT_int Signed I64)), (CT_basic (CT_int Signed I64)), (CT_basic (CT_int Signed I64)), (CT_basic (CT_int Signed I64)), (CT_pointer (CT_basic (CT_int Signed I64)))], (CT_basic CT_void))
(fun ((L, (R_2, (q, (n, (x, (k, (add, best))))))) : Int × Int × Int × Int × Int × Int × Int × Int) =>
  (“ (1 <= n) ” &&
  “ (n <= 100000000000) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 100000000000) ” &&
  “ (n <= L) ” &&
  “ (L <= R_2) ” &&
  “ (R_2 <= (2 * n)) ” &&
  “ ((0 : Int) <= q) ” &&
  “ (q <= (k - 1)) ” &&
  “ (QuotientBlock k L R_2 q) ” &&
  “ ((-1) <= old_best) ” &&
  “ (old_best <= n) ” &&
  “ ((0 : Int) <= add) ” &&
  “ (add <= 1) ” &&
  “ (CandySearchBlock n x k L R_2 add old_best) ”
  &&  ((best) # Int64 |-> (old_best))))
(fun ((L, (R_2, (q, (n, (x, (k, (add, best))))))) : Int × Int × Int × Int × Int × Int × Int × Int) (_ : Unit) =>
  (EX new_best : Int,
  “ ((-1) <= new_best) ” &&
  “ (new_best <= n) ” &&
  “ (CandySearchBlock n x k L R_2 (add + 1) new_best) ”
  &&  ((best) # Int64 |-> (new_best)))) F)

noncomputable def FnPtrSpec.check.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "check" ) ) (Specs.check.default (programVariables := programVariables))

noncomputable def Specs.ceildiv.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I64)), (CT_basic (CT_int Signed I64))], (CT_basic (CT_int Signed I64))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I64)), (CT_basic (CT_int Signed I64))], (CT_basic (CT_int Signed I64)))
(fun ((a, b) : Int × Int) =>
  (“ ((-1000000000000) <= a) ” &&
  “ (a <= 1000000000000) ” &&
  “ (1 <= b) ” &&
  “ (b <= 1000000000000) ”
  &&  emp))
(fun ((a, b) : Int × Int) (retval : Int) =>
  (“ (((retval - 1) * b) < a) ” &&
  “ (a <= (retval * b)) ”
  &&  emp)) F)

noncomputable def FnPtrSpec.ceildiv.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "ceildiv" ) ) (Specs.ceildiv.default (programVariables := programVariables))

noncomputable def Specs.minll.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I64)), (CT_basic (CT_int Signed I64))], (CT_basic (CT_int Signed I64))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I64)), (CT_basic (CT_int Signed I64))], (CT_basic (CT_int Signed I64)))
(fun ((a, b) : Int × Int) =>
  (“ ((-1000000000000) <= a) ” &&
  “ (a <= 1000000000000) ” &&
  “ ((-1000000000000) <= b) ” &&
  “ (b <= 1000000000000) ”
  &&  emp))
(fun ((a, b) : Int × Int) (retval : Int) =>
  (“ (MinResult a b retval) ”
  &&  emp)) F)

noncomputable def FnPtrSpec.minll.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "minll" ) ) (Specs.minll.default (programVariables := programVariables))

noncomputable def Specs.maxll.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I64)), (CT_basic (CT_int Signed I64))], (CT_basic (CT_int Signed I64))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I64)), (CT_basic (CT_int Signed I64))], (CT_basic (CT_int Signed I64)))
(fun ((a, b) : Int × Int) =>
  (“ ((-1000000000000) <= a) ” &&
  “ (a <= 1000000000000) ” &&
  “ ((-1000000000000) <= b) ” &&
  “ (b <= 1000000000000) ”
  &&  emp))
(fun ((a, b) : Int × Int) (retval : Int) =>
  (“ (MaxResult a b retval) ”
  &&  emp)) F)

noncomputable def FnPtrSpec.maxll.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "maxll" ) ) (Specs.maxll.default (programVariables := programVariables))

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program_spec
