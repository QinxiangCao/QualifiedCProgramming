import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program
import SimpleC.EE.LLM_bench.Engineering.minisat.vec_h_program
import SimpleC.EE.LLM_bench.Engineering.minisat.vec_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program
open SimpleC.EE.LLM_bench.Engineering.minisat.vec_h_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance vec_c_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.vecp_push.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "vecp_t") 0)), (CT_pointer (CT_basic CT_void))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL xs : (List Int),
ALL buf : Int,
ALL cap : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "vecp_t") 0)), (CT_pointer (CT_basic CT_void))], (CT_basic CT_void))
(fun ((v, e) : Int × Int) =>
  (“ (((@Zlength Int) (xs)) <= cap) ” &&
  “ ((((@Zlength Int) (xs)) = cap) -> (((vec_growth_ok sizeof(PTR) cap) ∧ (cap <= 1073741823)) ∧ ((((2 * cap) + 1) * sizeof(PTR)) <= UINT_MAX))) ”
  &&  (vecp_raw v buf cap xs)))
(fun ((v, e) : Int × Int) (_ : Unit) =>
  (EX buf2 : Int, EX cap2 : Int,
  “ (vec_push_result ((@Zlength Int) (xs)) buf cap buf2 cap2) ”
  &&  (vecp_raw v buf2 cap2 (xs ++ (e :: (@List.nil Int)))))) F)

noncomputable def FnPtrSpec.vecp_push.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "vecp_push" ) ) (Specs.vecp_push.default (programVariables := programVariables))

noncomputable def Specs.vecp_resize.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "vecp_t") 0)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL xs : (List Int),
ALL buf : Int,
ALL cap : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "vecp_t") 0)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void))
(fun ((v, k) : Int × Int) =>
  (“ ((0 : Int) <= k) ” &&
  “ (k <= ((@Zlength Int) (xs))) ”
  &&  (vecp_raw v buf cap xs)))
(fun ((v, k) : Int × Int) (_ : Unit) =>
  ((vecp_raw v buf cap ((@sublist Int) ((0 : Int)) (k) (xs))))) F)

noncomputable def FnPtrSpec.vecp_resize.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "vecp_resize" ) ) (Specs.vecp_resize.default (programVariables := programVariables))

noncomputable def Specs.vecp_size.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "vecp_t") 0))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL xs : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "vecp_t") 0))], (CT_basic (CT_int Signed I32)))
(fun (v : Int) =>
  ((store_vecp v xs)))
(fun (v : Int) (retval : Int) =>
  (“ (retval = ((@Zlength Int) (xs))) ”
  &&  (store_vecp v xs))) F)

noncomputable def FnPtrSpec.vecp_size.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "vecp_size" ) ) (Specs.vecp_size.default (programVariables := programVariables))

noncomputable def Specs.vecp_begin.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "vecp_t") 0))], (CT_pointer (CT_pointer (CT_basic CT_void)))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL xs : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "vecp_t") 0))], (CT_pointer (CT_pointer (CT_basic CT_void))))
(fun (v : Int) =>
  ((store_vecp v xs)))
(fun (v : Int) (retval : Int) =>
  (EX cap : Int,
  (vecp_raw v retval cap xs))) F)

noncomputable def FnPtrSpec.vecp_begin.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "vecp_begin" ) ) (Specs.vecp_begin.default (programVariables := programVariables))

noncomputable def Specs.vecp_delete.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "vecp_t") 0))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL xs : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "vecp_t") 0))], (CT_basic CT_void))
(fun (v : Int) =>
  ((store_vecp v xs)))
(fun (v : Int) (_ : Unit) =>
  ((vecp_shell v))) F)

noncomputable def FnPtrSpec.vecp_delete.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "vecp_delete" ) ) (Specs.vecp_delete.default (programVariables := programVariables))

noncomputable def Specs.vecp_new.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "vecp_t") 0))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "vecp_t") 0))], (CT_basic CT_void))
(fun (v : Int) =>
  ((vecp_shell v)))
(fun (v : Int) (_ : Unit) =>
  (EX buf : Int,
  (vecp_raw v buf 4 (@List.nil Int)))) F)

noncomputable def FnPtrSpec.vecp_new.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "vecp_new" ) ) (Specs.vecp_new.default (programVariables := programVariables))

noncomputable def Specs.veci_push.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "veci_t") 0)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL xs : (List Int),
ALL buf : Int,
ALL cap : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "veci_t") 0)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void))
(fun ((v, e) : Int × Int) =>
  (“ (((@Zlength Int) (xs)) <= cap) ” &&
  “ ((((@Zlength Int) (xs)) = cap) -> (((vec_growth_ok sizeof(INT) cap) ∧ (cap <= 1073741823)) ∧ ((((2 * cap) + 1) * sizeof(INT)) <= UINT_MAX))) ”
  &&  (veci_raw v buf cap xs)))
(fun ((v, e) : Int × Int) (_ : Unit) =>
  (EX buf2 : Int, EX cap2 : Int,
  “ (vec_push_result ((@Zlength Int) (xs)) buf cap buf2 cap2) ”
  &&  (veci_raw v buf2 cap2 (xs ++ (e :: (@List.nil Int)))))) F)

noncomputable def FnPtrSpec.veci_push.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "veci_push" ) ) (Specs.veci_push.default (programVariables := programVariables))

noncomputable def Specs.veci_resize.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "veci_t") 0)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL xs : (List Int),
ALL buf : Int,
ALL cap : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "veci_t") 0)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void))
(fun ((v, k) : Int × Int) =>
  (“ ((0 : Int) <= k) ” &&
  “ (k <= ((@Zlength Int) (xs))) ”
  &&  (veci_raw v buf cap xs)))
(fun ((v, k) : Int × Int) (_ : Unit) =>
  ((veci_raw v buf cap ((@sublist Int) ((0 : Int)) (k) (xs))))) F)

noncomputable def FnPtrSpec.veci_resize.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "veci_resize" ) ) (Specs.veci_resize.default (programVariables := programVariables))

noncomputable def Specs.veci_size.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "veci_t") 0))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL xs : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "veci_t") 0))], (CT_basic (CT_int Signed I32)))
(fun (v : Int) =>
  ((store_veci v xs)))
(fun (v : Int) (retval : Int) =>
  (“ (retval = ((@Zlength Int) (xs))) ”
  &&  (store_veci v xs))) F)

noncomputable def FnPtrSpec.veci_size.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "veci_size" ) ) (Specs.veci_size.default (programVariables := programVariables))

noncomputable def Specs.veci_begin.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "veci_t") 0))], (CT_pointer (CT_basic (CT_int Signed I32)))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL xs : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "veci_t") 0))], (CT_pointer (CT_basic (CT_int Signed I32))))
(fun (v : Int) =>
  ((store_veci v xs)))
(fun (v : Int) (retval : Int) =>
  (EX cap : Int,
  (veci_raw v retval cap xs))) F)

noncomputable def FnPtrSpec.veci_begin.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "veci_begin" ) ) (Specs.veci_begin.default (programVariables := programVariables))

noncomputable def Specs.veci_delete.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "veci_t") 0))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL xs : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "veci_t") 0))], (CT_basic CT_void))
(fun (v : Int) =>
  ((store_veci v xs)))
(fun (v : Int) (_ : Unit) =>
  ((veci_shell v))) F)

noncomputable def FnPtrSpec.veci_delete.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "veci_delete" ) ) (Specs.veci_delete.default (programVariables := programVariables))

noncomputable def Specs.veci_new.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "veci_t") 0))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "veci_t") 0))], (CT_basic CT_void))
(fun (v : Int) =>
  ((veci_shell v)))
(fun (v : Int) (_ : Unit) =>
  (EX buf : Int,
  (veci_raw v buf 4 (@List.nil Int)))) F)

noncomputable def FnPtrSpec.veci_new.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "veci_new" ) ) (Specs.veci_new.default (programVariables := programVariables))

noncomputable def Specs.free.free_int [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic CT_void))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL xs : (List Int),
ALL cap : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void))], (CT_basic CT_void))
(fun (ptr : Int) =>
  (“ ((0 : Int) <= ((@Zlength Int) (xs))) ” &&
  “ (((@Zlength Int) (xs)) <= cap) ”
  &&  (intArray.full ptr ((@Zlength Int) (xs)) xs)
  ** (intArray.undef_seg ptr ((@Zlength Int) (xs)) cap)))
(fun (ptr : Int) (_ : Unit) =>
  (TT && emp )) F)

noncomputable def FnPtrSpec.free.free_int [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "free" ) ) (Specs.free.free_int (programVariables := programVariables))

noncomputable def Specs.free.free_ptr [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic CT_void))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL xs : (List Int),
ALL cap : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void))], (CT_basic CT_void))
(fun (ptr : Int) =>
  (“ ((0 : Int) <= ((@Zlength Int) (xs))) ” &&
  “ (((@Zlength Int) (xs)) <= cap) ”
  &&  (ptrArray.full ptr ((@Zlength Int) (xs)) xs)
  ** (ptrArray.undef_seg ptr ((@Zlength Int) (xs)) cap)))
(fun (ptr : Int) (_ : Unit) =>
  (TT && emp )) F)

noncomputable def FnPtrSpec.free.free_ptr [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "free" ) ) (Specs.free.free_ptr (programVariables := programVariables))

noncomputable def Specs.realloc.realloc_int [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic CT_void)), (CT_basic (CT_int Unsigned I32))], (CT_pointer (CT_basic CT_void))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL xs : (List Int),
ALL oldcap : Int,
ALL newcap : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_basic (CT_int Unsigned I32))], (CT_pointer (CT_basic CT_void)))
(fun ((ptr, size) : Int × Int) =>
  (“ ((0 : Int) <= ((@Zlength Int) (xs))) ” &&
  “ (((@Zlength Int) (xs)) <= oldcap) ” &&
  “ (oldcap <= newcap) ” &&
  “ ((newcap * sizeof(INT)) <= UINT_MAX) ” &&
  “ (size = (newcap * sizeof(INT))) ” &&
  “ (vec_alloc_ok sizeof(INT) newcap) ”
  &&  (intArray.full ptr ((@Zlength Int) (xs)) xs)
  ** (intArray.undef_seg ptr ((@Zlength Int) (xs)) oldcap)))
(fun ((ptr, size) : Int × Int) (retval : Int) =>
  (“ (retval ≠ (0 : Int)) ” &&
  “ (vec_alloc_ok sizeof(INT) newcap) ”
  &&  (intArray.full retval ((@Zlength Int) (xs)) xs)
  ** (intArray.undef_seg retval ((@Zlength Int) (xs)) newcap))) F)

noncomputable def FnPtrSpec.realloc.realloc_int [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "realloc" ) ) (Specs.realloc.realloc_int (programVariables := programVariables))

noncomputable def Specs.realloc.realloc_ptr [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic CT_void)), (CT_basic (CT_int Unsigned I32))], (CT_pointer (CT_basic CT_void))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL xs : (List Int),
ALL oldcap : Int,
ALL newcap : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_basic (CT_int Unsigned I32))], (CT_pointer (CT_basic CT_void)))
(fun ((ptr, size) : Int × Int) =>
  (“ ((0 : Int) <= ((@Zlength Int) (xs))) ” &&
  “ (((@Zlength Int) (xs)) <= oldcap) ” &&
  “ (oldcap <= newcap) ” &&
  “ ((newcap * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (size = (newcap * sizeof(PTR))) ” &&
  “ (vec_alloc_ok sizeof(PTR) newcap) ”
  &&  (ptrArray.full ptr ((@Zlength Int) (xs)) xs)
  ** (ptrArray.undef_seg ptr ((@Zlength Int) (xs)) oldcap)))
(fun ((ptr, size) : Int × Int) (retval : Int) =>
  (“ (retval ≠ (0 : Int)) ” &&
  “ (vec_alloc_ok sizeof(PTR) newcap) ”
  &&  (ptrArray.full retval ((@Zlength Int) (xs)) xs)
  ** (ptrArray.undef_seg retval ((@Zlength Int) (xs)) newcap))) F)

noncomputable def FnPtrSpec.realloc.realloc_ptr [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "realloc" ) ) (Specs.realloc.realloc_ptr (programVariables := programVariables))

noncomputable def Specs.malloc.malloc_int [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Unsigned I32))], (CT_pointer (CT_basic CT_void))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL cap : Int,
naive_C_Rules.HoareFun ([(CT_basic (CT_int Unsigned I32))], (CT_pointer (CT_basic CT_void)))
(fun (size : Int) =>
  (“ ((0 : Int) <= cap) ” &&
  “ ((cap * sizeof(INT)) <= UINT_MAX) ” &&
  “ (size = (cap * sizeof(INT))) ”
  &&  emp))
(fun (size : Int) (retval : Int) =>
  (“ (retval ≠ (0 : Int)) ” &&
  “ (vec_alloc_ok sizeof(INT) cap) ”
  &&  (intArray.undef_full retval cap))) F)

noncomputable def FnPtrSpec.malloc.malloc_int [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "malloc" ) ) (Specs.malloc.malloc_int (programVariables := programVariables))

noncomputable def Specs.malloc.malloc_ptr [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Unsigned I32))], (CT_pointer (CT_basic CT_void))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL cap : Int,
naive_C_Rules.HoareFun ([(CT_basic (CT_int Unsigned I32))], (CT_pointer (CT_basic CT_void)))
(fun (size : Int) =>
  (“ ((0 : Int) <= cap) ” &&
  “ ((cap * sizeof(PTR)) <= UINT_MAX) ” &&
  “ (size = (cap * sizeof(PTR))) ”
  &&  emp))
(fun (size : Int) (retval : Int) =>
  (“ (retval ≠ (0 : Int)) ” &&
  “ (vec_alloc_ok sizeof(PTR) cap) ”
  &&  (ptrArray.undef_full retval cap))) F)

noncomputable def FnPtrSpec.malloc.malloc_ptr [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "malloc" ) ) (Specs.malloc.malloc_ptr (programVariables := programVariables))

end SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program_spec
