import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program
import SimpleC.EE.QCP_demos_LLM.generated.sll_def_h_program
import SimpleC.EE.QCP_demos_LLM.sll_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program
open SimpleC.EE.QCP_demos_LLM.generated.sll_def_h_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance array_cases_c_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.array_to_list.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32))], (CT_pointer (CT_struct (CTN_named "list") 0))) :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL l : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32))], (CT_pointer (CT_struct (CTN_named "list") 0)))
(fun ((a, n) : Int × Int) =>
  (“ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (intArray.full a n l)))
(fun ((a, n) : Int × Int) (retval : Int) =>
  ((sll retval l)
  ** (intArray.full a n l))) F)

noncomputable def FnPtrSpec.array_to_list.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "array_to_list" ) ) (Specs.array_to_list.default (programVariables := programVariables))

noncomputable def Specs.malloc_list.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32))], (CT_pointer (CT_struct (CTN_named "list") 0))) :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL data0 : Int,
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32))], (CT_pointer (CT_struct (CTN_named "list") 0)))
(fun (data : Int) =>
  (“ (data = data0) ”
  &&  emp))
(fun (data : Int) (retval : Int) =>
  (EX retval_next : Int,
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval_next = (0 : Int)) ”
  &&  ((&(((retval) # struct "list") ->ₛ "data")) # Int |-> (data0))
  ** ((&(((retval) # struct "list") ->ₛ "next")) # Ptr |-> (retval_next)))) F)

noncomputable def FnPtrSpec.malloc_list.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "malloc_list" ) ) (Specs.malloc_list.default (programVariables := programVariables))

noncomputable def Specs.memset.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void))
(fun ((a, (n, value)) : Int × Int × Int) =>
  (“ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (intArray.undef_full a n)))
(fun ((a, (n, value)) : Int × Int × Int) (_ : Unit) =>
  (EX l : (List Int),
  “ (((@Zlength Int) (l)) = n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((Znth i l (0 : Int)) = value)) ”
  &&  (intArray.full a n l))) F)

noncomputable def FnPtrSpec.memset.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "memset" ) ) (Specs.memset.default (programVariables := programVariables))

noncomputable def Specs.array_max.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL l : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32)))
(fun ((a, n) : Int × Int) =>
  (“ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((0 : Int) <= (Znth i l (0 : Int)))) ”
  &&  (intArray.full a n l)))
(fun ((a, n) : Int × Int) (retval : Int) =>
  (“ ((n = (0 : Int)) -> (retval = (-1))) ” &&
  “ (((0 : Int) < n) -> (exists (i : Int), ((((0 : Int) <= i) ∧ (i < n)) ∧ (retval = (Znth i l (0 : Int)))) ∧ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((Znth i l (0 : Int)) <= retval)))) ”
  &&  (intArray.full a n l))) F)

noncomputable def FnPtrSpec.array_max.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "array_max" ) ) (Specs.array_max.default (programVariables := programVariables))

noncomputable def Specs.pointwise_mul.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Unsigned I32))), (CT_pointer (CT_basic (CT_int Unsigned I32))), (CT_pointer (CT_basic (CT_int Unsigned I32))), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL l1 : (List Int),
ALL l2 : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Unsigned I32))), (CT_pointer (CT_basic (CT_int Unsigned I32))), (CT_pointer (CT_basic (CT_int Unsigned I32))), (CT_basic (CT_int Signed I32))], (CT_basic CT_void))
(fun ((a, (b, (c, n))) : Int × Int × Int × Int) =>
  (“ ((0 : Int) <= n) ” &&
  “ (n < 100) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l1 (0 : Int))) ∧ ((Znth i l1 (0 : Int)) < 100))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l2 (0 : Int))) ∧ ((Znth i l2 (0 : Int)) < 100))) ”
  &&  (uintArray.full a n l1)
  ** (uintArray.full b n l2)
  ** (uintArray.undef_full c n)))
(fun ((a, (b, (c, n))) : Int × Int × Int × Int) (_ : Unit) =>
  (EX l3 : (List Int),
  “ (((@Zlength Int) (l3)) = n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((Znth i l3 (0 : Int)) = ((Znth i l1 (0 : Int)) * (Znth i l2 (0 : Int))))) ”
  &&  (uintArray.full a n l1)
  ** (uintArray.full b n l2)
  ** (uintArray.full c n l3))) F)

noncomputable def FnPtrSpec.pointwise_mul.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "pointwise_mul" ) ) (Specs.pointwise_mul.default (programVariables := programVariables))

noncomputable def Specs.array_vector_sum.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Unsigned I32))), (CT_pointer (CT_basic (CT_int Unsigned I32))), (CT_pointer (CT_basic (CT_int Unsigned I32))), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL l1 : (List Int),
ALL l2 : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Unsigned I32))), (CT_pointer (CT_basic (CT_int Unsigned I32))), (CT_pointer (CT_basic (CT_int Unsigned I32))), (CT_basic (CT_int Signed I32))], (CT_basic CT_void))
(fun ((ret@_, (a, (b, n))) : Int × Int × Int × Int) =>
  (“ ((0 : Int) <= n) ” &&
  “ (n < 100) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l1 (0 : Int))) ∧ ((Znth i l1 (0 : Int)) < 100))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l2 (0 : Int))) ∧ ((Znth i l2 (0 : Int)) < 100))) ”
  &&  (uintArray.full a n l1)
  ** (uintArray.full b n l2)
  ** (uintArray.undef_full ret n)))
(fun ((ret@_, (a, (b, n))) : Int × Int × Int × Int) (_ : Unit) =>
  (EX l3 : (List Int),
  “ (((@Zlength Int) (l3)) = n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((Znth i l3 (0 : Int)) = ((Znth i l1 (0 : Int)) + (Znth i l2 (0 : Int))))) ”
  &&  (uintArray.full a n l1)
  ** (uintArray.full b n l2)
  ** (uintArray.full ret n l3))) F)

noncomputable def FnPtrSpec.array_vector_sum.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "array_vector_sum" ) ) (Specs.array_vector_sum.default (programVariables := programVariables))

noncomputable def Specs.array_swap.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL l1 : (List Int),
ALL l2 : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32))], (CT_basic CT_void))
(fun ((a, (b, n)) : Int × Int × Int) =>
  (“ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (((@Zlength Int) (l1)) = n) ” &&
  “ (((@Zlength Int) (l2)) = n) ”
  &&  (intArray.full a n l1)
  ** (intArray.full b n l2)))
(fun ((a, (b, n)) : Int × Int × Int) (_ : Unit) =>
  ((intArray.full a n l2)
  ** (intArray.full b n l1))) F)

noncomputable def FnPtrSpec.array_swap.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "array_swap" ) ) (Specs.array_swap.default (programVariables := programVariables))

noncomputable def Specs.array_concat.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL l1 : (List Int),
ALL l2 : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32))], (CT_basic CT_void))
(fun ((ret@_, (a, (n, (b, m)))) : Int × Int × Int × Int × Int) =>
  (“ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= m) ” &&
  “ ((n + m) < INT_MAX) ”
  &&  (intArray.full a n l1)
  ** (intArray.full b m l2)
  ** (intArray.undef_full ret (n + m))))
(fun ((ret@_, (a, (n, (b, m)))) : Int × Int × Int × Int × Int) (_ : Unit) =>
  ((intArray.full a n l1)
  ** (intArray.full b m l2)
  ** (intArray.full ret (n + m) (l1 ++ l2)))) F)

noncomputable def FnPtrSpec.array_concat.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "array_concat" ) ) (Specs.array_concat.default (programVariables := programVariables))

noncomputable def Specs.array_copy1.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL l : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32))], (CT_basic CT_void))
(fun ((dest, (src, n)) : Int × Int × Int) =>
  (“ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (intArray.undef_full dest n)
  ** (intArray.full src n l)))
(fun ((dest, (src, n)) : Int × Int × Int) (_ : Unit) =>
  ((intArray.full dest n l)
  ** (intArray.full src n l))) F)

noncomputable def FnPtrSpec.array_copy1.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "array_copy1" ) ) (Specs.array_copy1.default (programVariables := programVariables))

noncomputable def Specs.arr_sum.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Unsigned I32)))], (CT_basic (CT_int Unsigned I32))) :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL l : (List Int),
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Unsigned I32)))], (CT_basic (CT_int Unsigned I32)))
(fun ((n, a) : Int × Int) =>
  (“ ((0 : Int) <= n) ” &&
  “ (n < 100) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100))) ”
  &&  (uintArray.full a n l)))
(fun ((n, a) : Int × Int) (retval : Int) =>
  (“ (retval = (sum (l))) ”
  &&  (uintArray.full a n l))) F)

noncomputable def FnPtrSpec.arr_sum.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "arr_sum" ) ) (Specs.arr_sum.default (programVariables := programVariables))

end SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program_spec
