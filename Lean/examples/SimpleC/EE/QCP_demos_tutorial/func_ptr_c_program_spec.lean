import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.QCP_demos_tutorial.func_ptr_c_program

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_tutorial.func_ptr_c_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_tutorial.func_ptr_c_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.QCP_demos_tutorial.func_ptr_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance func_ptr_c_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.add_two_cell_framed.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.func_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL x : Int,
ALL y : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void))
(fun ((p, q) : Int × Int) =>
((  “ (x <= (INT_MAX - 2)) ”
  &&  ((p) # Int |-> (x))
  ** ((q) # Int |-> (y)) &&
(naive_C_Rules.func_ptr_spec ( &( "inc_cell" ) ) (fun F_2 =>
ALL v : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void))
(fun (cell : Int) =>
  (“ (v < INT_MAX) ”
  &&  ((cell) # Int |-> (v))))
(fun (cell : Int) (_ : Unit) =>
  (((cell) # Int |-> ((v + 1))))) F_2)))))
(fun ((p, q) : Int × Int) (_ : Unit) =>
  (((p) # Int |-> ((x + 2)))
  ** ((q) # Int |-> (y)))) F)

noncomputable def FnPtrSpec.add_two_cell_framed.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.func_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "add_two_cell_framed" ) ) (Specs.add_two_cell_framed.default (programVariables := programVariables))

noncomputable def Specs.apply_twice_cell.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_function (CT_basic CT_void) [(CT_pointer (CT_basic (CT_int Signed I32)))]))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.func_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL x : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_function (CT_basic CT_void) [(CT_pointer (CT_basic (CT_int Signed I32)))]))], (CT_basic CT_void))
(fun ((p, step) : Int × Int) =>
((  “ (x <= (INT_MAX - 2)) ”
  &&  ((p) # Int |-> (x)) &&
(naive_C_Rules.func_ptr_spec step (fun F_2 =>
ALL v : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void))
(fun (cell : Int) =>
  (“ (v < INT_MAX) ”
  &&  ((cell) # Int |-> (v))))
(fun (cell : Int) (_ : Unit) =>
  (((cell) # Int |-> ((v + 1))))) F_2)))))
(fun ((p, step) : Int × Int) (_ : Unit) =>
  (((p) # Int |-> ((x + 2))))) F)

noncomputable def FnPtrSpec.apply_twice_cell.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.func_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "apply_twice_cell" ) ) (Specs.apply_twice_cell.default (programVariables := programVariables))

noncomputable def Specs.inc_cell.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.func_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL x : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void))
(fun (p : Int) =>
  (“ (x < INT_MAX) ”
  &&  ((p) # Int |-> (x))))
(fun (p : Int) (_ : Unit) =>
  (((p) # Int |-> ((x + 1))))) F)

noncomputable def FnPtrSpec.inc_cell.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.func_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "inc_cell" ) ) (Specs.inc_cell.default (programVariables := programVariables))

noncomputable def Specs.add_two.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.func_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32)))
(fun (x : Int) =>
((  “ (x <= (INT_MAX - 2)) ”
  &&  emp &&
(naive_C_Rules.func_ptr_spec ( &( "inc" ) ) (fun F_2 =>
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32)))
(fun (v : Int) =>
  (“ (v < INT_MAX) ”
  &&  emp))
(fun (v : Int) (retval_2 : Int) =>
  (“ (retval_2 = (v + 1)) ”
  &&  emp)) F_2)))))
(fun (x : Int) (retval : Int) =>
  (“ (retval = (x + 2)) ”
  &&  emp)) F)

noncomputable def FnPtrSpec.add_two.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.func_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "add_two" ) ) (Specs.add_two.default (programVariables := programVariables))

noncomputable def Specs.apply_twice.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_pointer (CT_function (CT_basic (CT_int Signed I32)) [(CT_basic (CT_int Signed I32))]))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.func_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_pointer (CT_function (CT_basic (CT_int Signed I32)) [(CT_basic (CT_int Signed I32))]))], (CT_basic (CT_int Signed I32)))
(fun ((x, step) : Int × Int) =>
((  “ (x <= (INT_MAX - 2)) ”
  &&  emp &&
(naive_C_Rules.func_ptr_spec step (fun F_2 =>
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32)))
(fun (v : Int) =>
  (“ (v < INT_MAX) ”
  &&  emp))
(fun (v : Int) (retval_2 : Int) =>
  (“ (retval_2 = (v + 1)) ”
  &&  emp)) F_2)))))
(fun ((x, step) : Int × Int) (retval : Int) =>
  (“ (retval = (x + 2)) ”
  &&  emp)) F)

noncomputable def FnPtrSpec.apply_twice.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.func_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "apply_twice" ) ) (Specs.apply_twice.default (programVariables := programVariables))

noncomputable def Specs.inc.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.func_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32)))
(fun (x : Int) =>
  (“ (x < INT_MAX) ”
  &&  emp))
(fun (x : Int) (retval : Int) =>
  (“ (retval = (x + 1)) ”
  &&  emp)) F)

noncomputable def FnPtrSpec.inc.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.func_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "inc" ) ) (Specs.inc.default (programVariables := programVariables))

end SimpleC.EE.QCP_demos_tutorial.func_ptr_c_program_spec
