import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P040_1983C_have_your_cake_and_eat_it_too_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P040_1983C_have_your_cake_and_eat_it_too_lib

import SimpleC.EE.LLM_bench.Codeforces.array2_ext_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P040_1983C_have_your_cake_and_eat_it_too_c_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P040_1983C_have_your_cake_and_eat_it_too_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P040_1983C_have_your_cake_and_eat_it_too_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P040_1983C_have_your_cake_and_eat_it_too_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P040_1983C_have_your_cake_and_eat_it_too_c_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.solver.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_pointer (CT_basic (CT_int Signed I64)))), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P040_1983C_have_your_cake_and_eat_it_too_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL a : (List Int),
ALL b : (List Int),
ALL c : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_pointer (CT_basic (CT_int Signed I64)))), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic (CT_int Signed I32)))
(fun ((v, (n, out)) : Int × Int × Int) =>
  (“ (3 <= ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (a)) <= 200000) ” &&
  “ (((@Zlength Int) (b)) = ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (c)) = ((@Zlength Int) (a))) ” &&
  “ forall (row : Int), forall (col : Int), ((((((0 : Int) <= row) ∧ (row < 3)) ∧ ((0 : Int) <= col)) ∧ (col < ((@Zlength Int) (a)))) -> ((1 <= ((@Znth Int) (col) (((@Znth (List Int)) (row) ((a :: (b :: (c :: (@List.nil (List Int)))))) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (col) (((@Znth (List Int)) (row) ((a :: (b :: (c :: (@List.nil (List Int)))))) ((@List.nil Int)))) ((0 : Int))) <= 1000000))) ” &&
  “ (Pre a b c) ” &&
  “ (n = ((@Zlength Int) (a))) ”
  &&  (int64PtrArray2.full v 3 (a :: (b :: (c :: (@List.nil (List Int))))))
  ** (intArray.undef_full out 6)))
(fun ((v, (n, out)) : Int × Int × Int) (retval : Int) =>
  ((“ (retval = (0 : Int)) ” &&
  “ (Spec a b c (@Option.none (List Int))) ”
  &&  (int64PtrArray2.full v 3 (a :: (b :: (c :: (@List.nil (List Int))))))
  ** (intArray.undef_full out 6))
  ||
  (EX result : (List Int), EX raw_result : (List Int),
  “ (retval = 1) ” &&
  “ (Spec a b c ((@Option.some (List Int)) (result))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < 6)) -> ((Znth i raw_result (0 : Int)) = ((Znth i result (0 : Int)) + 1))) ”
  &&  (int64PtrArray2.full v 3 (a :: (b :: (c :: (@List.nil (List Int))))))
  ** (intArray.full out 6 raw_result)))) F)

noncomputable def FnPtrSpec.solver.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P040_1983C_have_your_cake_and_eat_it_too_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "solver" ) ) (Specs.solver.default (programVariables := programVariables))

noncomputable def Specs.try_order.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_pointer (CT_basic (CT_int Signed I64)))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I64)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P040_1983C_have_your_cake_and_eat_it_too_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL a : (List Int),
ALL b : (List Int),
ALL c : (List Int),
ALL ord : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_pointer (CT_basic (CT_int Signed I64)))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I64)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic (CT_int Signed I32)))
(fun ((v, (n, (need, (order, out)))) : Int × Int × Int × Int × Int) =>
  (“ (3 <= ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (a)) <= 200000) ” &&
  “ (((@Zlength Int) (b)) = ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (c)) = ((@Zlength Int) (a))) ” &&
  “ forall (row : Int), forall (col : Int), ((((((0 : Int) <= row) ∧ (row < 3)) ∧ ((0 : Int) <= col)) ∧ (col < ((@Zlength Int) (a)))) -> ((1 <= ((@Znth Int) (col) (((@Znth (List Int)) (row) ((a :: (b :: (c :: (@List.nil (List Int)))))) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (col) (((@Znth (List Int)) (row) ((a :: (b :: (c :: (@List.nil (List Int)))))) ((@List.nil Int)))) ((0 : Int))) <= 1000000))) ” &&
  “ (Pre a b c) ” &&
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (need = (Z.quot ((sum (a)) + 2) 3)) ” &&
  “ (CakeOrder ord) ” &&
  “ (((@Zlength Int) (ord)) = 3) ”
  &&  (int64PtrArray2.full v 3 (a :: (b :: (c :: (@List.nil (List Int))))))
  ** (intArray.full order 3 ord)
  ** (intArray.undef_full out 6)))
(fun ((v, (n, (need, (order, out)))) : Int × Int × Int × Int × Int) (retval : Int) =>
  ((“ (retval = (0 : Int)) ” &&
  “ (TryOrderSpec a b c ord (@Option.none (List Int))) ”
  &&  (int64PtrArray2.full v 3 (a :: (b :: (c :: (@List.nil (List Int))))))
  ** (intArray.full order 3 ord)
  ** (intArray.undef_full out 6))
  ||
  (EX result : (List Int), EX raw_result : (List Int),
  “ (retval = 1) ” &&
  “ (TryOrderSpec a b c ord ((@Option.some (List Int)) (result))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < 6)) -> ((Znth i raw_result (0 : Int)) = ((Znth i result (0 : Int)) + 1))) ”
  &&  (int64PtrArray2.full v 3 (a :: (b :: (c :: (@List.nil (List Int))))))
  ** (intArray.full order 3 ord)
  ** (intArray.full out 6 raw_result)))) F)

noncomputable def FnPtrSpec.try_order.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P040_1983C_have_your_cake_and_eat_it_too_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "try_order" ) ) (Specs.try_order.default (programVariables := programVariables))

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P040_1983C_have_your_cake_and_eat_it_too_c_program_spec
