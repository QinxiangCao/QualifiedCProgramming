import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.QCP_demos_human.dll_auto_c_program
import SimpleC.EE.QCP_demos_human.dll_auto_c_program_spec
import SimpleC.EE.QCP_demos_human.dll_shape_def_h_program
import SimpleC.EE.QCP_demos_LLM.dll_shape_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_human.dll_auto_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_human.dll_auto_c_program
open SimpleC.EE.QCP_demos_human.dll_shape_def_h_program
open SimpleC.EE.QCP_demos_LLM
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance dll_auto_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def dll_copy_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) ,
  ((( &( "t" ) )) # Ptr |->_)
  ** ((( &( "p" ) )) # Ptr |->_)
  ** ((( &( "y" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** (dlistrep_shape x (0 : Int))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def dll_copy_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) ,
forall (PreH1 : (x = (0 : Int))) ,
  ((( &( "t" ) )) # Ptr |->_)
  ** ((( &( "p" ) )) # Ptr |->_)
  ** ((( &( "y" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** (dlistrep_shape x (0 : Int))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def dll_copy_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (x_2 : Int) (y : Int) (retval : Int) (retval_next : Int) (retval_prev : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval_next = (0 : Int))) (PreH3 : (retval_prev = (0 : Int))) (PreH4 : (x ≠ (0 : Int))) ,
  ((&(((retval) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** ((&(((retval) # struct "list") ->ₛ "next")) # Ptr |-> (retval_next))
  ** ((&(((retval) # struct "list") ->ₛ "prev")) # Ptr |-> (retval_prev))
  ** ((&(((x) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** (dlistrep_shape y x)
  ** ((&(((x) # struct "list") ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&(((x) # struct "list") ->ₛ "next")) # Ptr |-> (y))
|--
  EX p_prev : Int, EX v : Int, EX t_next : Int, EX t_prev : Int,
  “ (retval ≠ (0 : Int)) ” &&
  “ (t_next = (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval_next = (0 : Int)) ” &&
  “ (retval_prev = (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((&(((retval) # struct "list") ->ₛ "next")) # Ptr |-> (t_next))
  ** ((&(((retval) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** (dllseg_shape x (0 : Int) p_prev y)
  ** (dlistrep_shape y p_prev)
  ** ((&(((retval) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape retval (0 : Int) t_prev retval)

noncomputable def dll_copy_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (retval : Int) (retval_next : Int) (retval_prev : Int) (p_prev : Int) (v : Int) (t : Int) (t_next : Int) (p : Int) (t_prev : Int) (y : Int) (x_2 : Int) (y_2 : Int) (retval_2 : Int) (retval_next_2 : Int) (retval_prev_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval_next_2 = (0 : Int))) (PreH3 : (retval_prev_2 = (0 : Int))) (PreH4 : (t ≠ (0 : Int))) (PreH5 : (t_next = (0 : Int))) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : (retval_next = (0 : Int))) (PreH8 : (retval_prev = (0 : Int))) (PreH9 : (x ≠ (0 : Int))) (PreH10 : (p ≠ (0 : Int))) ,
  ((&(((retval_2) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** ((&(((retval_2) # struct "list") ->ₛ "next")) # Ptr |-> (retval_next_2))
  ** ((&(((retval_2) # struct "list") ->ₛ "prev")) # Ptr |-> (t))
  ** ((&(((p) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** (dlistrep_shape y_2 p)
  ** ((&(((p) # struct "list") ->ₛ "prev")) # Ptr |-> (p_prev))
  ** ((&(((p) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (retval_2))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** (dllseg_shape x (0 : Int) p_prev p)
  ** ((&(((t) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape y (0 : Int) t_prev t)
|--
  EX p_prev_2 : Int, EX v_2 : Int, EX t_next_2 : Int, EX t_prev_2 : Int,
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (t_next_2 = (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval_next = (0 : Int)) ” &&
  “ (retval_prev = (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((&(((retval_2) # struct "list") ->ₛ "next")) # Ptr |-> (t_next_2))
  ** ((&(((retval_2) # struct "list") ->ₛ "data")) # Int |-> (v_2))
  ** (dllseg_shape x (0 : Int) p_prev_2 y_2)
  ** (dlistrep_shape y_2 p_prev_2)
  ** ((&(((retval_2) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev_2))
  ** (dllseg_shape y (0 : Int) t_prev_2 retval_2)

noncomputable def dll_copy_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (retval : Int) (retval_next : Int) (retval_prev : Int) (p_prev : Int) (v : Int) (t : Int) (t_next : Int) (p : Int) (t_prev : Int) (y : Int) ,
forall (PreH1 : (t ≠ (0 : Int))) (PreH2 : (t_next = (0 : Int))) (PreH3 : (retval ≠ (0 : Int))) (PreH4 : (retval_next = (0 : Int))) (PreH5 : (retval_prev = (0 : Int))) (PreH6 : (x ≠ (0 : Int))) (PreH7 : (p = (0 : Int))) ,
  ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (t_next))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** (dllseg_shape x (0 : Int) p_prev p)
  ** (dlistrep_shape p p_prev)
  ** ((&(((t) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape y (0 : Int) t_prev t)
|--
  (dlistrep_shape y (0 : Int))
  ** (dlistrep_shape x (0 : Int))

noncomputable def dll_copy_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) ,
forall (PreH1 : (x = (0 : Int))) ,
  (dlistrep_shape x (0 : Int))
|--
  (dlistrep_shape (0 : Int) (0 : Int))
  ** (dlistrep_shape x (0 : Int))

noncomputable def dll_copy_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) ,
forall (PreH1 : (x ≠ (0 : Int))) ,
  (dlistrep_shape x (0 : Int))
|--
  EX x_2 : Int, EX y : Int,
  “ (x ≠ (0 : Int)) ”
  &&  ((&(((x) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** (dlistrep_shape y x)
  ** ((&(((x) # struct "list") ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&(((x) # struct "list") ->ₛ "next")) # Ptr |-> (y))

noncomputable def dll_copy_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (x_2 : Int) (y : Int) ,
forall (PreH1 : (x ≠ (0 : Int))) ,
  ((&(((x) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** (dlistrep_shape y x)
  ** ((&(((x) # struct "list") ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&(((x) # struct "list") ->ₛ "next")) # Ptr |-> (y))
|--
  “ (x_2 = x_2) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((&(((x) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** (dlistrep_shape y x)
  ** ((&(((x) # struct "list") ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&(((x) # struct "list") ->ₛ "next")) # Ptr |-> (y))

noncomputable def dll_copy_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (retval : Int) (retval_next : Int) (retval_prev : Int) (p_prev : Int) (v : Int) (t : Int) (t_next : Int) (p : Int) (t_prev : Int) (y : Int) ,
forall (PreH1 : (t ≠ (0 : Int))) (PreH2 : (t_next = (0 : Int))) (PreH3 : (retval ≠ (0 : Int))) (PreH4 : (retval_next = (0 : Int))) (PreH5 : (retval_prev = (0 : Int))) (PreH6 : (x ≠ (0 : Int))) (PreH7 : (p ≠ (0 : Int))) ,
  ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (t_next))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** (dllseg_shape x (0 : Int) p_prev p)
  ** (dlistrep_shape p p_prev)
  ** ((&(((t) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape y (0 : Int) t_prev t)
|--
  EX x_2 : Int, EX y_2 : Int,
  “ (t ≠ (0 : Int)) ” &&
  “ (t_next = (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval_next = (0 : Int)) ” &&
  “ (retval_prev = (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ”
  &&  ((&(((p) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** (dlistrep_shape y_2 p)
  ** ((&(((p) # struct "list") ->ₛ "prev")) # Ptr |-> (p_prev))
  ** ((&(((p) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (t_next))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** (dllseg_shape x (0 : Int) p_prev p)
  ** ((&(((t) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape y (0 : Int) t_prev t)

noncomputable def dll_copy_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (retval : Int) (retval_next : Int) (retval_prev : Int) (p_prev : Int) (v : Int) (t : Int) (t_next : Int) (p : Int) (t_prev : Int) (y : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (t ≠ (0 : Int))) (PreH2 : (t_next = (0 : Int))) (PreH3 : (retval ≠ (0 : Int))) (PreH4 : (retval_next = (0 : Int))) (PreH5 : (retval_prev = (0 : Int))) (PreH6 : (x ≠ (0 : Int))) (PreH7 : (p ≠ (0 : Int))) ,
  ((&(((p) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** (dlistrep_shape y_2 p)
  ** ((&(((p) # struct "list") ->ₛ "prev")) # Ptr |-> (p_prev))
  ** ((&(((p) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (t_next))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** (dllseg_shape x (0 : Int) p_prev p)
  ** ((&(((t) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape y (0 : Int) t_prev t)
|--
  “ (x_2 = x_2) ” &&
  “ (t ≠ (0 : Int)) ” &&
  “ (t_next = (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval_next = (0 : Int)) ” &&
  “ (retval_prev = (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ”
  &&  ((&(((p) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** (dlistrep_shape y_2 p)
  ** ((&(((p) # struct "list") ->ₛ "prev")) # Ptr |-> (p_prev))
  ** ((&(((p) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (t_next))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** (dllseg_shape x (0 : Int) p_prev p)
  ** ((&(((t) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape y (0 : Int) t_prev t)

noncomputable def dll_free_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) ,
  (dlistrep_shape x (0 : Int))
|--
  EX prev : Int,
  (dlistrep_shape x prev)

noncomputable def dll_free_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) ,
forall (PreH1 : (x ≠ (0 : Int))) ,
  (dlistrep_shape y x)
  ** ((( &( "y" ) )) # Ptr |-> (y))
|--
  EX prev : Int,
  (dlistrep_shape y prev)
  ** ((( &( "y" ) )) # Ptr |->_)

noncomputable def dll_free_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prev : Int) (x : Int) ,
forall (PreH1 : (x = (0 : Int))) ,
  (dlistrep_shape x prev)
|--
  TT && emp 

noncomputable def dll_free_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prev : Int) (x : Int) ,
forall (PreH1 : (x ≠ (0 : Int))) ,
  (dlistrep_shape x prev)
|--
  EX x_2 : Int, EX y : Int,
  “ (x ≠ (0 : Int)) ”
  &&  ((&(((x) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** (dlistrep_shape y x)
  ** ((&(((x) # struct "list") ->ₛ "prev")) # Ptr |-> (prev))
  ** ((&(((x) # struct "list") ->ₛ "data")) # Int |-> (x_2))

noncomputable def dll_free_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (prev : Int) (x : Int) (x_2 : Int) (y : Int) ,
forall (PreH1 : (x ≠ (0 : Int))) ,
  ((&(((x) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** (dlistrep_shape y x)
  ** ((&(((x) # struct "list") ->ₛ "prev")) # Ptr |-> (prev))
  ** ((&(((x) # struct "list") ->ₛ "data")) # Int |-> (x_2))
|--
  “ (x ≠ (0 : Int)) ”
  &&  ((&(((x) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** ((&(((x) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ((&(((x) # struct "list") ->ₛ "prev")) # Ptr |-> (prev))
  ** (dlistrep_shape y x)

noncomputable def reverse_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) ,
  ((( &( "v" ) )) # Ptr |->_)
  ** ((( &( "t" ) )) # Ptr |->_)
  ** ((( &( "w" ) )) # Ptr |->_)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (dlistrep_shape p (0 : Int))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def reverse_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) ,
  (dlistrep_shape p (0 : Int))
|--
  (dlistrep_shape (0 : Int) p)
  ** (dlistrep_shape p (0 : Int))

noncomputable def reverse_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (v : Int) (w : Int) (x : Int) (y : Int) ,
forall (PreH1 : (v ≠ (0 : Int))) ,
  ((&(((v) # struct "list") ->ₛ "next")) # Ptr |-> (w))
  ** (dlistrep_shape y v)
  ** ((&(((v) # struct "list") ->ₛ "prev")) # Ptr |-> (y))
  ** ((&(((v) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** (dlistrep_shape w v)
  ** ((( &( "t" ) )) # Ptr |-> (y))
|--
  (dlistrep_shape v y)
  ** (dlistrep_shape y v)
  ** ((( &( "t" ) )) # Ptr |->_)

noncomputable def reverse_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (v : Int) (w : Int) ,
forall (PreH1 : (v = (0 : Int))) ,
  (dlistrep_shape w v)
  ** (dlistrep_shape v w)
|--
  (dlistrep_shape w (0 : Int))

noncomputable def reverse_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (v : Int) (w : Int) ,
forall (PreH1 : (v ≠ (0 : Int))) ,
  (dlistrep_shape w v)
  ** (dlistrep_shape v w)
|--
  EX x : Int, EX y : Int,
  “ (v ≠ (0 : Int)) ”
  &&  ((&(((v) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** (dlistrep_shape y v)
  ** ((&(((v) # struct "list") ->ₛ "prev")) # Ptr |-> (w))
  ** ((&(((v) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** (dlistrep_shape w v)

noncomputable def append_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) ,
  ((( &( "u" ) )) # Ptr |->_)
  ** ((( &( "t" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** (dlistrep_shape x (0 : Int))
  ** (dlistrep_shape y (0 : Int))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def append_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (x ≠ (0 : Int))) ,
  ((&(((x) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** (dlistrep_shape y_2 x)
  ** ((&(((x) # struct "list") ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&(((x) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** (dlistrep_shape y (0 : Int))
|--
  EX v : Int, EX t_next : Int, EX t_prev : Int,
  “ (y_2 = t_next) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((&(((x) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((x) # struct "list") ->ₛ "next")) # Ptr |-> (t_next))
  ** (dlistrep_shape y_2 x)
  ** ((&(((x) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev x)
  ** (dlistrep_shape y (0 : Int))

noncomputable def append_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (t_prev : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u ≠ (0 : Int))) ,
  ((&(((u) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** (dlistrep_shape y_2 u)
  ** ((&(((u) # struct "list") ->ₛ "prev")) # Ptr |-> (t))
  ** ((&(((u) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (t_next))
  ** ((&(((t) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
  ** (dlistrep_shape y (0 : Int))
|--
  EX v_2 : Int, EX t_next_2 : Int, EX t_prev_2 : Int,
  “ (y_2 = t_next_2) ” &&
  “ (u ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((&(((u) # struct "list") ->ₛ "data")) # Int |-> (v_2))
  ** ((&(((u) # struct "list") ->ₛ "next")) # Ptr |-> (t_next_2))
  ** (dlistrep_shape y_2 u)
  ** ((&(((u) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev_2))
  ** (dllseg_shape x (0 : Int) t_prev_2 u)
  ** (dlistrep_shape y (0 : Int))

noncomputable def append_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (t_prev : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u = (0 : Int))) (PreH5 : (y ≠ (0 : Int))) ,
  ((&(((y) # struct "list") ->ₛ "prev")) # Ptr |-> (t))
  ** (dlistrep_shape y_2 y)
  ** ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ((&(((t) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
|--
  (dlistrep_shape x (0 : Int))

noncomputable def append_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (t_prev : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u = (0 : Int))) (PreH5 : (y = (0 : Int))) ,
  ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** (dlistrep_shape u t)
  ** ((&(((t) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
  ** (dlistrep_shape y (0 : Int))
|--
  (dlistrep_shape x (0 : Int))

noncomputable def append_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) ,
forall (PreH1 : (x = (0 : Int))) ,
  (dlistrep_shape x (0 : Int))
  ** (dlistrep_shape y (0 : Int))
|--
  (dlistrep_shape y (0 : Int))

noncomputable def append_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) ,
forall (PreH1 : (x ≠ (0 : Int))) ,
  (dlistrep_shape x (0 : Int))
  ** (dlistrep_shape y (0 : Int))
|--
  EX x_2 : Int, EX y_2 : Int,
  “ (x ≠ (0 : Int)) ”
  &&  ((&(((x) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** (dlistrep_shape y_2 x)
  ** ((&(((x) # struct "list") ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&(((x) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** (dlistrep_shape y (0 : Int))

noncomputable def append_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (t_prev : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u ≠ (0 : Int))) ,
  ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (t_next))
  ** (dlistrep_shape u t)
  ** ((&(((t) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
  ** (dlistrep_shape y (0 : Int))
|--
  EX x_2 : Int, EX y_2 : Int,
  “ (u = t_next) ” &&
  “ (t ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (u ≠ (0 : Int)) ”
  &&  ((&(((u) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** (dlistrep_shape y_2 u)
  ** ((&(((u) # struct "list") ->ₛ "prev")) # Ptr |-> (t))
  ** ((&(((u) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (t_next))
  ** ((&(((t) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
  ** (dlistrep_shape y (0 : Int))

noncomputable def append_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (t_prev : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u = (0 : Int))) (PreH5 : (y ≠ (0 : Int))) ,
  ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** (dlistrep_shape u t)
  ** ((&(((t) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
  ** (dlistrep_shape y (0 : Int))
|--
  EX x_2 : Int, EX y_2 : Int,
  “ (u = t_next) ” &&
  “ (t ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (u = (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ”
  &&  ((&(((y) # struct "list") ->ₛ "prev")) # Ptr |->_)
  ** (dlistrep_shape y_2 y)
  ** ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ((&(((t) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)

noncomputable def iter_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : Int) ,
  (dlistrep_shape l (0 : Int))
|--
  EX p_prev : Int,
  (dllseg_shape l (0 : Int) p_prev l)
  ** (dlistrep_shape l p_prev)

noncomputable def iter_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : Int) (p_prev : Int) (p : Int) (x : Int) (y : Int) ,
forall (PreH1 : (p ≠ (0 : Int))) ,
  ((&(((p) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** (dlistrep_shape y p)
  ** ((&(((p) # struct "list") ->ₛ "prev")) # Ptr |-> (p_prev))
  ** ((&(((p) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** (dllseg_shape l (0 : Int) p_prev p)
|--
  EX p_prev_2 : Int,
  (dllseg_shape l (0 : Int) p_prev_2 y)
  ** (dlistrep_shape y p_prev_2)

noncomputable def iter_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : Int) (p_prev : Int) (p : Int) ,
forall (PreH1 : (p = (0 : Int))) ,
  (dllseg_shape l (0 : Int) p_prev p)
  ** (dlistrep_shape p p_prev)
|--
  (dlistrep_shape l (0 : Int))

noncomputable def iter_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : Int) (p_prev : Int) (p : Int) ,
forall (PreH1 : (p ≠ (0 : Int))) ,
  (dllseg_shape l (0 : Int) p_prev p)
  ** (dlistrep_shape p p_prev)
|--
  EX x : Int, EX y : Int,
  “ (p ≠ (0 : Int)) ”
  &&  ((&(((p) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** (dlistrep_shape y p)
  ** ((&(((p) # struct "list") ->ₛ "prev")) # Ptr |-> (p_prev))
  ** ((&(((p) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** (dllseg_shape l (0 : Int) p_prev p)

noncomputable def iter_back_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l_prev : Int) (l : Int) (head : Int) ,
forall (PreH1 : (head ≠ (0 : Int))) ,
  ((( &( "p" ) )) # Ptr |->_)
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** (dllseg_shape head (0 : Int) l_prev l)
  ** (dlistrep_shape l l_prev)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def iter_back_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l_prev : Int) (l : Int) (head : Int) ,
forall (PreH1 : (l ≠ (0 : Int))) (PreH2 : (head ≠ (0 : Int))) ,
  (dllseg_shape head (0 : Int) l_prev l)
  ** (dlistrep_shape l l_prev)
|--
  EX v : Int, EX p_prev : Int, EX p_next : Int,
  “ (l ≠ (0 : Int)) ” &&
  “ (l ≠ (0 : Int)) ” &&
  “ (head ≠ (0 : Int)) ”
  &&  ((&(((l) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((l) # struct "list") ->ₛ "prev")) # Ptr |-> (p_prev))
  ** (dllseg_shape head (0 : Int) p_prev l)
  ** ((&(((l) # struct "list") ->ₛ "next")) # Ptr |-> (p_next))
  ** (dlistrep_shape p_next l)

noncomputable def iter_back_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : Int) (head : Int) (v : Int) (p : Int) (p_prev : Int) (p_next : Int) ,
forall (PreH1 : (p ≠ head)) (PreH2 : (p ≠ (0 : Int))) (PreH3 : (l ≠ (0 : Int))) (PreH4 : (head ≠ (0 : Int))) ,
  ((&(((p) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((p) # struct "list") ->ₛ "prev")) # Ptr |-> (p_prev))
  ** (dllseg_shape head (0 : Int) p_prev p)
  ** ((&(((p) # struct "list") ->ₛ "next")) # Ptr |-> (p_next))
  ** (dlistrep_shape p_next p)
|--
  EX v_2 : Int, EX p_prev_2 : Int, EX p_next_2 : Int,
  “ (p_prev ≠ (0 : Int)) ” &&
  “ (l ≠ (0 : Int)) ” &&
  “ (head ≠ (0 : Int)) ”
  &&  ((&(((p_prev) # struct "list") ->ₛ "data")) # Int |-> (v_2))
  ** ((&(((p_prev) # struct "list") ->ₛ "prev")) # Ptr |-> (p_prev_2))
  ** (dllseg_shape head (0 : Int) p_prev_2 p_prev)
  ** ((&(((p_prev) # struct "list") ->ₛ "next")) # Ptr |-> (p_next_2))
  ** (dlistrep_shape p_next_2 p_prev)

noncomputable def iter_back_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : Int) (head : Int) (v : Int) (p : Int) (p_prev : Int) (p_next : Int) ,
forall (PreH1 : (p = head)) (PreH2 : (p ≠ (0 : Int))) (PreH3 : (l ≠ (0 : Int))) (PreH4 : (head ≠ (0 : Int))) ,
  ((&(((p) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((p) # struct "list") ->ₛ "prev")) # Ptr |-> (p_prev))
  ** (dllseg_shape head (0 : Int) p_prev p)
  ** ((&(((p) # struct "list") ->ₛ "next")) # Ptr |-> (p_next))
  ** (dlistrep_shape p_next p)
|--
  (dlistrep_shape p (0 : Int))

noncomputable def iter_back_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l_prev : Int) (l : Int) (head : Int) ,
forall (PreH1 : (l = (0 : Int))) (PreH2 : (head ≠ (0 : Int))) ,
  (dllseg_shape head (0 : Int) l_prev l)
  ** (dlistrep_shape l l_prev)
|--
  (dlistrep_shape head (0 : Int))

noncomputable def iter_back_2_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (head_node : Int) (tail_node : Int) (tail_prev : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (head_node ≠ tail_node)) (PreH2 : (head_node ≠ (0 : Int))) (PreH3 : (tail_node ≠ (0 : Int))) ,
  ((head) # Ptr |-> (head_node))
  ** ((tail) # Ptr |-> (tail_node))
  ** (dllseg_shape head_node (0 : Int) tail_prev tail_node)
  ** (dlistrep_shape tail_node tail_prev)
|--
  EX v : Int, EX p_prev : Int, EX p_next : Int,
  “ (tail_node ≠ (0 : Int)) ” &&
  “ (head_node ≠ tail_node) ” &&
  “ (head_node ≠ (0 : Int)) ” &&
  “ (tail_node ≠ (0 : Int)) ”
  &&  ((&(((tail_node) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((tail_node) # struct "list") ->ₛ "prev")) # Ptr |-> (p_prev))
  ** (dllseg_shape head_node (0 : Int) p_prev tail_node)
  ** ((&(((tail_node) # struct "list") ->ₛ "next")) # Ptr |-> (p_next))
  ** (dlistrep_shape p_next tail_node)
  ** ((head) # Ptr |-> (head_node))
  ** ((tail) # Ptr |-> (tail_node))

noncomputable def iter_back_2_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (head_node : Int) (tail_node : Int) (head : Int) (tail : Int) (v : Int) (p : Int) (p_prev : Int) (p_next : Int) ,
forall (PreH1 : (p ≠ head_node)) (PreH2 : (p ≠ (0 : Int))) (PreH3 : (head_node ≠ tail_node)) (PreH4 : (head_node ≠ (0 : Int))) (PreH5 : (tail_node ≠ (0 : Int))) ,
  ((&(((p) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((p) # struct "list") ->ₛ "prev")) # Ptr |-> (p_prev))
  ** (dllseg_shape head_node (0 : Int) p_prev p)
  ** ((&(((p) # struct "list") ->ₛ "next")) # Ptr |-> (p_next))
  ** (dlistrep_shape p_next p)
  ** ((head) # Ptr |-> (head_node))
  ** ((tail) # Ptr |-> (tail_node))
|--
  EX v_2 : Int, EX p_prev_2 : Int, EX p_next_2 : Int,
  “ (p_prev ≠ (0 : Int)) ” &&
  “ (head_node ≠ tail_node) ” &&
  “ (head_node ≠ (0 : Int)) ” &&
  “ (tail_node ≠ (0 : Int)) ”
  &&  ((&(((p_prev) # struct "list") ->ₛ "data")) # Int |-> (v_2))
  ** ((&(((p_prev) # struct "list") ->ₛ "prev")) # Ptr |-> (p_prev_2))
  ** (dllseg_shape head_node (0 : Int) p_prev_2 p_prev)
  ** ((&(((p_prev) # struct "list") ->ₛ "next")) # Ptr |-> (p_next_2))
  ** (dlistrep_shape p_next_2 p_prev)
  ** ((head) # Ptr |-> (head_node))
  ** ((tail) # Ptr |-> (tail_node))

noncomputable def iter_back_2_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (head_node : Int) (tail_node : Int) (head : Int) (tail : Int) (v : Int) (p : Int) (p_prev : Int) (p_next : Int) ,
forall (PreH1 : (p = head_node)) (PreH2 : (p ≠ (0 : Int))) (PreH3 : (head_node ≠ tail_node)) (PreH4 : (head_node ≠ (0 : Int))) (PreH5 : (tail_node ≠ (0 : Int))) ,
  ((&(((p) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((p) # struct "list") ->ₛ "prev")) # Ptr |-> (p_prev))
  ** (dllseg_shape head_node (0 : Int) p_prev p)
  ** ((&(((p) # struct "list") ->ₛ "next")) # Ptr |-> (p_next))
  ** (dlistrep_shape p_next p)
  ** ((head) # Ptr |-> (head_node))
  ** ((tail) # Ptr |-> (tail_node))
|--
  ((head) # Ptr |-> (head_node))
  ** ((tail) # Ptr |-> (tail_node))
  ** (dlistrep_shape p (0 : Int))

noncomputable def iter_back_2_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (head_node : Int) (tail_node : Int) (tail_prev : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (head_node = tail_node)) (PreH2 : (head_node ≠ (0 : Int))) (PreH3 : (tail_node ≠ (0 : Int))) ,
  ((head) # Ptr |-> (head_node))
  ** ((tail) # Ptr |-> (tail_node))
  ** (dllseg_shape head_node (0 : Int) tail_prev tail_node)
  ** (dlistrep_shape tail_node tail_prev)
|--
  ((head) # Ptr |-> (head_node))
  ** ((tail) # Ptr |-> (tail_node))
  ** (dlistrep_shape tail_node (0 : Int))

noncomputable def multi_merge_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (z : Int) ,
  ((( &( "u" ) )) # Ptr |->_)
  ** ((( &( "t" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** (dlistrep_shape x (0 : Int))
  ** (dlistrep_shape y (0 : Int))
  ** (dlistrep_shape z (0 : Int))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def multi_merge_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (y : Int) (z : Int) (t_prev : Int) (x_2 : Int) (y_2 : Int) (x_3 : Int) (y_3 : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u ≠ (0 : Int))) (PreH5 : (y ≠ (0 : Int))) (PreH6 : (y_2 ≠ (0 : Int))) ,
  ((&(((u) # struct "list") ->ₛ "prev")) # Ptr |-> (y))
  ** (dlistrep_shape y_3 u)
  ** ((&(((u) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ((&(((u) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((&(((y) # struct "list") ->ₛ "prev")) # Ptr |-> (t))
  ** (dlistrep_shape y_2 y)
  ** ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** ((( &( "t" ) )) # Ptr |-> (y))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ((( &( "y" ) )) # Ptr |-> (y_2))
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** (dlistrep_shape z (0 : Int))
  ** ((&(((t) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
  ** ((( &( "x" ) )) # Ptr |-> (x))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def multi_merge_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (y : Int) (z : Int) (t_prev : Int) (x_2 : Int) (y_2 : Int) (x_3 : Int) (y_3 : Int) (x_4 : Int) (y_4 : Int) (x_5 : Int) (y_5 : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u ≠ (0 : Int))) (PreH5 : (y ≠ (0 : Int))) (PreH6 : (y_2 ≠ (0 : Int))) (PreH7 : (z ≠ (0 : Int))) (PreH8 : (y_5 ≠ (0 : Int))) ,
  ((&(((z) # struct "list") ->ₛ "prev")) # Ptr |-> (y))
  ** (dlistrep_shape y_5 z)
  ** ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (y_5))
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_5))
  ** ((&(((y_2) # struct "list") ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** (dlistrep_shape y_4 y_2)
  ** ((&(((y_2) # struct "list") ->ₛ "next")) # Ptr |-> (y_4))
  ** ((&(((y_2) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((u) # struct "list") ->ₛ "prev")) # Ptr |-> (z))
  ** (dlistrep_shape y_3 u)
  ** ((&(((u) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ((&(((u) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((&(((y) # struct "list") ->ₛ "prev")) # Ptr |-> (t))
  ** ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (z))
  ** ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** ((( &( "t" ) )) # Ptr |-> (z))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ((( &( "y" ) )) # Ptr |-> (y_2))
  ** ((( &( "z" ) )) # Ptr |-> (y_5))
  ** ((&(((t) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
  ** ((( &( "x" ) )) # Ptr |-> (x))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def multi_merge_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (y : Int) (z : Int) (t_prev : Int) (x_2 : Int) (y_2 : Int) (x_3 : Int) (y_3 : Int) (x_4 : Int) (y_4 : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u ≠ (0 : Int))) (PreH5 : (y ≠ (0 : Int))) (PreH6 : (y_2 = (0 : Int))) (PreH7 : (z ≠ (0 : Int))) (PreH8 : (y_4 ≠ (0 : Int))) ,
  ((&(((z) # struct "list") ->ₛ "prev")) # Ptr |-> (y))
  ** (dlistrep_shape y_4 z)
  ** ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (y_4))
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((u) # struct "list") ->ₛ "prev")) # Ptr |-> (z))
  ** (dlistrep_shape y_3 u)
  ** ((&(((u) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ((&(((u) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((&(((y) # struct "list") ->ₛ "prev")) # Ptr |-> (t))
  ** ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (z))
  ** ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** ((( &( "t" ) )) # Ptr |-> (z))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ((( &( "y" ) )) # Ptr |-> (y_2))
  ** ((( &( "z" ) )) # Ptr |-> (y_4))
  ** ((&(((t) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
  ** ((( &( "x" ) )) # Ptr |-> (x))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def multi_merge_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (z : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (x ≠ (0 : Int))) ,
  ((&(((x) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** (dlistrep_shape y_2 x)
  ** ((&(((x) # struct "list") ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&(((x) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** (dlistrep_shape y (0 : Int))
  ** (dlistrep_shape z (0 : Int))
|--
  EX v : Int, EX t_next : Int, EX t_prev : Int,
  “ (y_2 = t_next) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((&(((x) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((x) # struct "list") ->ₛ "next")) # Ptr |-> (t_next))
  ** (dlistrep_shape y (0 : Int))
  ** (dlistrep_shape z (0 : Int))
  ** (dlistrep_shape y_2 x)
  ** ((&(((x) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev x)

noncomputable def multi_merge_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (y : Int) (z : Int) (t_prev : Int) (x_2 : Int) (y_2 : Int) (x_3 : Int) (y_3 : Int) (x_4 : Int) (y_4 : Int) (x_5 : Int) (y_5 : Int) (x_6 : Int) (y_6 : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u ≠ (0 : Int))) (PreH5 : (y ≠ (0 : Int))) (PreH6 : (y_2 ≠ (0 : Int))) (PreH7 : (z ≠ (0 : Int))) (PreH8 : (y_5 ≠ (0 : Int))) ,
  ((&(((y_5) # struct "list") ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** (dlistrep_shape y_6 y_5)
  ** ((&(((y_5) # struct "list") ->ₛ "next")) # Ptr |-> (y_6))
  ** ((&(((y_5) # struct "list") ->ₛ "data")) # Int |-> (x_6))
  ** ((&(((z) # struct "list") ->ₛ "prev")) # Ptr |-> (y))
  ** ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (u))
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_5))
  ** ((&(((y_2) # struct "list") ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** (dlistrep_shape y_4 y_2)
  ** ((&(((y_2) # struct "list") ->ₛ "next")) # Ptr |-> (y_4))
  ** ((&(((y_2) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((u) # struct "list") ->ₛ "prev")) # Ptr |-> (z))
  ** (dlistrep_shape y_3 u)
  ** ((&(((u) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ((&(((u) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((&(((y) # struct "list") ->ₛ "prev")) # Ptr |-> (t))
  ** ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (z))
  ** ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ((&(((t) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
|--
  EX v_2 : Int, EX t_next_2 : Int, EX t_prev_2 : Int,
  “ (y_3 = t_next_2) ” &&
  “ (u ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((&(((u) # struct "list") ->ₛ "data")) # Int |-> (v_2))
  ** ((&(((u) # struct "list") ->ₛ "next")) # Ptr |-> (t_next_2))
  ** (dlistrep_shape y_2 (0 : Int))
  ** (dlistrep_shape y_5 (0 : Int))
  ** (dlistrep_shape y_3 u)
  ** ((&(((u) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev_2))
  ** (dllseg_shape x (0 : Int) t_prev_2 u)

noncomputable def multi_merge_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (y : Int) (z : Int) (t_prev : Int) (x_2 : Int) (y_2 : Int) (x_3 : Int) (y_3 : Int) (x_4 : Int) (y_4 : Int) (x_5 : Int) (y_5 : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u ≠ (0 : Int))) (PreH5 : (y ≠ (0 : Int))) (PreH6 : (y_2 = (0 : Int))) (PreH7 : (z ≠ (0 : Int))) (PreH8 : (y_4 ≠ (0 : Int))) ,
  ((&(((y_4) # struct "list") ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** (dlistrep_shape y_5 y_4)
  ** ((&(((y_4) # struct "list") ->ₛ "next")) # Ptr |-> (y_5))
  ** ((&(((y_4) # struct "list") ->ₛ "data")) # Int |-> (x_5))
  ** ((&(((z) # struct "list") ->ₛ "prev")) # Ptr |-> (y))
  ** ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (u))
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((u) # struct "list") ->ₛ "prev")) # Ptr |-> (z))
  ** (dlistrep_shape y_3 u)
  ** ((&(((u) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ((&(((u) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((&(((y) # struct "list") ->ₛ "prev")) # Ptr |-> (t))
  ** ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (z))
  ** ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ((&(((t) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
|--
  EX v_2 : Int, EX t_next_2 : Int, EX t_prev_2 : Int,
  “ (y_3 = t_next_2) ” &&
  “ (u ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((&(((u) # struct "list") ->ₛ "data")) # Int |-> (v_2))
  ** ((&(((u) # struct "list") ->ₛ "next")) # Ptr |-> (t_next_2))
  ** (dlistrep_shape y_2 (0 : Int))
  ** (dlistrep_shape y_4 (0 : Int))
  ** (dlistrep_shape y_3 u)
  ** ((&(((u) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev_2))
  ** (dllseg_shape x (0 : Int) t_prev_2 u)

noncomputable def multi_merge_entail_wit_2_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (y : Int) (z : Int) (t_prev : Int) (x_2 : Int) (y_2 : Int) (x_3 : Int) (y_3 : Int) (x_4 : Int) (y_4 : Int) (x_5 : Int) (y_5 : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u ≠ (0 : Int))) (PreH5 : (y ≠ (0 : Int))) (PreH6 : (y_2 ≠ (0 : Int))) (PreH7 : (z ≠ (0 : Int))) (PreH8 : (y_5 = (0 : Int))) ,
  ((&(((z) # struct "list") ->ₛ "prev")) # Ptr |-> (y))
  ** (dlistrep_shape y_5 z)
  ** ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (u))
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_5))
  ** ((&(((y_2) # struct "list") ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** (dlistrep_shape y_4 y_2)
  ** ((&(((y_2) # struct "list") ->ₛ "next")) # Ptr |-> (y_4))
  ** ((&(((y_2) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((u) # struct "list") ->ₛ "prev")) # Ptr |-> (z))
  ** (dlistrep_shape y_3 u)
  ** ((&(((u) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ((&(((u) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((&(((y) # struct "list") ->ₛ "prev")) # Ptr |-> (t))
  ** ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (z))
  ** ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ((&(((t) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
|--
  EX v_2 : Int, EX t_next_2 : Int, EX t_prev_2 : Int,
  “ (y_3 = t_next_2) ” &&
  “ (u ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((&(((u) # struct "list") ->ₛ "data")) # Int |-> (v_2))
  ** ((&(((u) # struct "list") ->ₛ "next")) # Ptr |-> (t_next_2))
  ** (dlistrep_shape y_2 (0 : Int))
  ** (dlistrep_shape y_5 (0 : Int))
  ** (dlistrep_shape y_3 u)
  ** ((&(((u) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev_2))
  ** (dllseg_shape x (0 : Int) t_prev_2 u)

noncomputable def multi_merge_entail_wit_2_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (y : Int) (z : Int) (t_prev : Int) (x_2 : Int) (y_2 : Int) (x_3 : Int) (y_3 : Int) (x_4 : Int) (y_4 : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u ≠ (0 : Int))) (PreH5 : (y ≠ (0 : Int))) (PreH6 : (y_2 = (0 : Int))) (PreH7 : (z ≠ (0 : Int))) (PreH8 : (y_4 = (0 : Int))) ,
  ((&(((z) # struct "list") ->ₛ "prev")) # Ptr |-> (y))
  ** (dlistrep_shape y_4 z)
  ** ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (u))
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((u) # struct "list") ->ₛ "prev")) # Ptr |-> (z))
  ** (dlistrep_shape y_3 u)
  ** ((&(((u) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ((&(((u) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((&(((y) # struct "list") ->ₛ "prev")) # Ptr |-> (t))
  ** ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (z))
  ** ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ((&(((t) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
|--
  EX v_2 : Int, EX t_next_2 : Int, EX t_prev_2 : Int,
  “ (y_3 = t_next_2) ” &&
  “ (u ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((&(((u) # struct "list") ->ₛ "data")) # Int |-> (v_2))
  ** ((&(((u) # struct "list") ->ₛ "next")) # Ptr |-> (t_next_2))
  ** (dlistrep_shape y_2 (0 : Int))
  ** (dlistrep_shape y_4 (0 : Int))
  ** (dlistrep_shape y_3 u)
  ** ((&(((u) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev_2))
  ** (dllseg_shape x (0 : Int) t_prev_2 u)

noncomputable def multi_merge_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (t_prev : Int) (retval : Int) (x_2 : Int) (y : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u = (0 : Int))) (PreH5 : (retval ≠ (0 : Int))) ,
  ((&(((retval) # struct "list") ->ₛ "prev")) # Ptr |-> (t))
  ** (dlistrep_shape y retval)
  ** ((&(((retval) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ((&(((retval) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (retval))
  ** ((&(((t) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
|--
  (dlistrep_shape x (0 : Int))

noncomputable def multi_merge_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (t_prev : Int) (retval : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u = (0 : Int))) (PreH5 : (retval = (0 : Int))) ,
  (dlistrep_shape retval (0 : Int))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (retval))
  ** ((&(((t) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
|--
  (dlistrep_shape x (0 : Int))

noncomputable def multi_merge_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (y : Int) (z : Int) (t_prev : Int) (x_2 : Int) (y_2 : Int) (retval : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u ≠ (0 : Int))) (PreH5 : (y ≠ (0 : Int))) (PreH6 : (y_2 ≠ (0 : Int))) (PreH7 : (z = (0 : Int))) ,
  (dlistrep_shape retval y)
  ** ((&(((y) # struct "list") ->ₛ "prev")) # Ptr |-> (t))
  ** ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (retval))
  ** ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ((&(((t) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
|--
  (dlistrep_shape x (0 : Int))

noncomputable def multi_merge_return_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (y : Int) (z : Int) (t_prev : Int) (x_2 : Int) (y_2 : Int) (retval : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u ≠ (0 : Int))) (PreH5 : (y ≠ (0 : Int))) (PreH6 : (y_2 = (0 : Int))) (PreH7 : (z = (0 : Int))) ,
  (dlistrep_shape retval y)
  ** ((&(((y) # struct "list") ->ₛ "prev")) # Ptr |-> (t))
  ** ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (retval))
  ** ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ((&(((t) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
|--
  (dlistrep_shape x (0 : Int))

noncomputable def multi_merge_return_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (y : Int) (t_prev : Int) (retval : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u ≠ (0 : Int))) (PreH5 : (y = (0 : Int))) ,
  (dlistrep_shape retval t)
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (retval))
  ** ((&(((t) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
|--
  (dlistrep_shape x (0 : Int))

noncomputable def multi_merge_return_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (retval : Int) ,
forall (PreH1 : (x = (0 : Int))) ,
  (dlistrep_shape retval (0 : Int))
|--
  (dlistrep_shape retval (0 : Int))

noncomputable def multi_merge_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (z : Int) ,
forall (PreH1 : (x = (0 : Int))) ,
  (dlistrep_shape x (0 : Int))
  ** (dlistrep_shape y (0 : Int))
  ** (dlistrep_shape z (0 : Int))
|--
  “ (x = (0 : Int)) ”
  &&  (dlistrep_shape y (0 : Int))
  ** (dlistrep_shape z (0 : Int))

noncomputable def multi_merge_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (z : Int) ,
forall (PreH1 : (x ≠ (0 : Int))) ,
  (dlistrep_shape x (0 : Int))
  ** (dlistrep_shape y (0 : Int))
  ** (dlistrep_shape z (0 : Int))
|--
  EX x_2 : Int, EX y_2 : Int,
  “ (x ≠ (0 : Int)) ”
  &&  ((&(((x) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** (dlistrep_shape y_2 x)
  ** ((&(((x) # struct "list") ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&(((x) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** (dlistrep_shape y (0 : Int))
  ** (dlistrep_shape z (0 : Int))

noncomputable def multi_merge_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (y : Int) (z : Int) (t_prev : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u ≠ (0 : Int))) (PreH5 : (y ≠ (0 : Int))) ,
  ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** (dlistrep_shape y (0 : Int))
  ** (dlistrep_shape z (0 : Int))
  ** (dlistrep_shape u t)
  ** ((&(((t) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
|--
  EX x_2 : Int, EX y_2 : Int,
  “ (u = t_next) ” &&
  “ (t ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (u ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ”
  &&  ((&(((y) # struct "list") ->ₛ "prev")) # Ptr |->_)
  ** (dlistrep_shape y_2 y)
  ** ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** (dlistrep_shape z (0 : Int))
  ** (dlistrep_shape u t)
  ** ((&(((t) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)

noncomputable def multi_merge_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (y : Int) (z : Int) (t_prev : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u ≠ (0 : Int))) (PreH5 : (y ≠ (0 : Int))) ,
  ((&(((y) # struct "list") ->ₛ "prev")) # Ptr |-> (t))
  ** (dlistrep_shape y_2 y)
  ** ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** (dlistrep_shape z (0 : Int))
  ** (dlistrep_shape u t)
  ** ((&(((t) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
|--
  EX x_3 : Int, EX y_3 : Int,
  “ (u = t_next) ” &&
  “ (t ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (u ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ”
  &&  ((&(((u) # struct "list") ->ₛ "prev")) # Ptr |->_)
  ** (dlistrep_shape y_3 u)
  ** ((&(((u) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ((&(((u) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((&(((y) # struct "list") ->ₛ "prev")) # Ptr |-> (t))
  ** (dlistrep_shape y_2 y)
  ** ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** (dlistrep_shape z (0 : Int))
  ** ((&(((t) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)

noncomputable def multi_merge_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (y : Int) (z : Int) (t_prev : Int) (x_2 : Int) (y_2 : Int) (x_3 : Int) (y_3 : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u ≠ (0 : Int))) (PreH5 : (y ≠ (0 : Int))) (PreH6 : (y_2 ≠ (0 : Int))) ,
  ((&(((u) # struct "list") ->ₛ "prev")) # Ptr |-> (y))
  ** (dlistrep_shape y_3 u)
  ** ((&(((u) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ((&(((u) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((&(((y) # struct "list") ->ₛ "prev")) # Ptr |-> (t))
  ** (dlistrep_shape y_2 y)
  ** ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** (dlistrep_shape z (0 : Int))
  ** ((&(((t) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
|--
  EX x_4 : Int, EX y_4 : Int,
  “ (u = t_next) ” &&
  “ (t ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (u ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (y_2 ≠ (0 : Int)) ”
  &&  ((&(((y_2) # struct "list") ->ₛ "prev")) # Ptr |->_)
  ** (dlistrep_shape y_4 y_2)
  ** ((&(((y_2) # struct "list") ->ₛ "next")) # Ptr |-> (y_4))
  ** ((&(((y_2) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((u) # struct "list") ->ₛ "prev")) # Ptr |-> (y))
  ** (dlistrep_shape y_3 u)
  ** ((&(((u) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ((&(((u) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((&(((y) # struct "list") ->ₛ "prev")) # Ptr |-> (t))
  ** ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** (dlistrep_shape z (0 : Int))
  ** ((&(((t) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)

noncomputable def multi_merge_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (y : Int) (z : Int) (t_prev : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u ≠ (0 : Int))) (PreH5 : (y = (0 : Int))) ,
  ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (t_next))
  ** (dlistrep_shape y (0 : Int))
  ** (dlistrep_shape z (0 : Int))
  ** (dlistrep_shape u t)
  ** ((&(((t) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
|--
  “ (u = t_next) ” &&
  “ (t ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (u ≠ (0 : Int)) ” &&
  “ (y = (0 : Int)) ”
  &&  (dlistrep_shape u t)
  ** (dlistrep_shape z (0 : Int))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (t_next))
  ** ((&(((t) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)

noncomputable def multi_merge_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (y : Int) (z : Int) (t_prev : Int) (x_2 : Int) (y_2 : Int) (x_3 : Int) (y_3 : Int) (x_4 : Int) (y_4 : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u ≠ (0 : Int))) (PreH5 : (y ≠ (0 : Int))) (PreH6 : (y_2 ≠ (0 : Int))) (PreH7 : (z ≠ (0 : Int))) ,
  ((&(((y_2) # struct "list") ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** (dlistrep_shape y_4 y_2)
  ** ((&(((y_2) # struct "list") ->ₛ "next")) # Ptr |-> (y_4))
  ** ((&(((y_2) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((u) # struct "list") ->ₛ "prev")) # Ptr |-> (y))
  ** (dlistrep_shape y_3 u)
  ** ((&(((u) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ((&(((u) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((&(((y) # struct "list") ->ₛ "prev")) # Ptr |-> (t))
  ** ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (z))
  ** ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** (dlistrep_shape z (0 : Int))
  ** ((&(((t) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
|--
  EX x_5 : Int, EX y_5 : Int,
  “ (u = t_next) ” &&
  “ (t ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (u ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (y_2 ≠ (0 : Int)) ” &&
  “ (z ≠ (0 : Int)) ”
  &&  ((&(((z) # struct "list") ->ₛ "prev")) # Ptr |->_)
  ** (dlistrep_shape y_5 z)
  ** ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (y_5))
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_5))
  ** ((&(((y_2) # struct "list") ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** (dlistrep_shape y_4 y_2)
  ** ((&(((y_2) # struct "list") ->ₛ "next")) # Ptr |-> (y_4))
  ** ((&(((y_2) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((u) # struct "list") ->ₛ "prev")) # Ptr |-> (y))
  ** (dlistrep_shape y_3 u)
  ** ((&(((u) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ((&(((u) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((&(((y) # struct "list") ->ₛ "prev")) # Ptr |-> (t))
  ** ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (z))
  ** ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ((&(((t) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)

noncomputable def multi_merge_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (y : Int) (z : Int) (t_prev : Int) (x_2 : Int) (y_2 : Int) (x_3 : Int) (y_3 : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u ≠ (0 : Int))) (PreH5 : (y ≠ (0 : Int))) (PreH6 : (y_2 = (0 : Int))) (PreH7 : (z ≠ (0 : Int))) ,
  ((&(((u) # struct "list") ->ₛ "prev")) # Ptr |-> (y))
  ** (dlistrep_shape y_3 u)
  ** ((&(((u) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ((&(((u) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((&(((y) # struct "list") ->ₛ "prev")) # Ptr |-> (t))
  ** (dlistrep_shape y_2 y)
  ** ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (z))
  ** ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** (dlistrep_shape z (0 : Int))
  ** ((&(((t) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
|--
  EX x_4 : Int, EX y_4 : Int,
  “ (u = t_next) ” &&
  “ (t ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (u ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (y_2 = (0 : Int)) ” &&
  “ (z ≠ (0 : Int)) ”
  &&  ((&(((z) # struct "list") ->ₛ "prev")) # Ptr |->_)
  ** (dlistrep_shape y_4 z)
  ** ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (y_4))
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((u) # struct "list") ->ₛ "prev")) # Ptr |-> (y))
  ** (dlistrep_shape y_3 u)
  ** ((&(((u) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ((&(((u) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((&(((y) # struct "list") ->ₛ "prev")) # Ptr |-> (t))
  ** ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (z))
  ** ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ((&(((t) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)

noncomputable def multi_merge_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (y : Int) (z : Int) (t_prev : Int) (x_2 : Int) (y_2 : Int) (x_3 : Int) (y_3 : Int) (x_4 : Int) (y_4 : Int) (x_5 : Int) (y_5 : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u ≠ (0 : Int))) (PreH5 : (y ≠ (0 : Int))) (PreH6 : (y_2 ≠ (0 : Int))) (PreH7 : (z ≠ (0 : Int))) (PreH8 : (y_5 ≠ (0 : Int))) ,
  ((&(((z) # struct "list") ->ₛ "prev")) # Ptr |-> (y))
  ** (dlistrep_shape y_5 z)
  ** ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (y_5))
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_5))
  ** ((&(((y_2) # struct "list") ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** (dlistrep_shape y_4 y_2)
  ** ((&(((y_2) # struct "list") ->ₛ "next")) # Ptr |-> (y_4))
  ** ((&(((y_2) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((u) # struct "list") ->ₛ "prev")) # Ptr |-> (z))
  ** (dlistrep_shape y_3 u)
  ** ((&(((u) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ((&(((u) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((&(((y) # struct "list") ->ₛ "prev")) # Ptr |-> (t))
  ** ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (z))
  ** ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ((&(((t) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
|--
  EX x_6 : Int, EX y_6 : Int,
  “ (u = t_next) ” &&
  “ (t ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (u ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (y_2 ≠ (0 : Int)) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (y_5 ≠ (0 : Int)) ”
  &&  ((&(((y_5) # struct "list") ->ₛ "prev")) # Ptr |->_)
  ** (dlistrep_shape y_6 y_5)
  ** ((&(((y_5) # struct "list") ->ₛ "next")) # Ptr |-> (y_6))
  ** ((&(((y_5) # struct "list") ->ₛ "data")) # Int |-> (x_6))
  ** ((&(((z) # struct "list") ->ₛ "prev")) # Ptr |-> (y))
  ** ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (y_5))
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_5))
  ** ((&(((y_2) # struct "list") ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** (dlistrep_shape y_4 y_2)
  ** ((&(((y_2) # struct "list") ->ₛ "next")) # Ptr |-> (y_4))
  ** ((&(((y_2) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((u) # struct "list") ->ₛ "prev")) # Ptr |-> (z))
  ** (dlistrep_shape y_3 u)
  ** ((&(((u) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ((&(((u) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((&(((y) # struct "list") ->ₛ "prev")) # Ptr |-> (t))
  ** ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (z))
  ** ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ((&(((t) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)

noncomputable def multi_merge_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (y : Int) (z : Int) (t_prev : Int) (x_2 : Int) (y_2 : Int) (x_3 : Int) (y_3 : Int) (x_4 : Int) (y_4 : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u ≠ (0 : Int))) (PreH5 : (y ≠ (0 : Int))) (PreH6 : (y_2 = (0 : Int))) (PreH7 : (z ≠ (0 : Int))) (PreH8 : (y_4 ≠ (0 : Int))) ,
  ((&(((z) # struct "list") ->ₛ "prev")) # Ptr |-> (y))
  ** (dlistrep_shape y_4 z)
  ** ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (y_4))
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((u) # struct "list") ->ₛ "prev")) # Ptr |-> (z))
  ** (dlistrep_shape y_3 u)
  ** ((&(((u) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ((&(((u) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((&(((y) # struct "list") ->ₛ "prev")) # Ptr |-> (t))
  ** ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (z))
  ** ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ((&(((t) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
|--
  EX x_5 : Int, EX y_5 : Int,
  “ (u = t_next) ” &&
  “ (t ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (u ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (y_2 = (0 : Int)) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (y_4 ≠ (0 : Int)) ”
  &&  ((&(((y_4) # struct "list") ->ₛ "prev")) # Ptr |->_)
  ** (dlistrep_shape y_5 y_4)
  ** ((&(((y_4) # struct "list") ->ₛ "next")) # Ptr |-> (y_5))
  ** ((&(((y_4) # struct "list") ->ₛ "data")) # Int |-> (x_5))
  ** ((&(((z) # struct "list") ->ₛ "prev")) # Ptr |-> (y))
  ** ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (y_4))
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((u) # struct "list") ->ₛ "prev")) # Ptr |-> (z))
  ** (dlistrep_shape y_3 u)
  ** ((&(((u) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ((&(((u) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((&(((y) # struct "list") ->ₛ "prev")) # Ptr |-> (t))
  ** ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (z))
  ** ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ((&(((t) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)

noncomputable def multi_merge_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (y : Int) (z : Int) (t_prev : Int) (x_2 : Int) (y_2 : Int) (x_3 : Int) (y_3 : Int) (x_4 : Int) (y_4 : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u ≠ (0 : Int))) (PreH5 : (y ≠ (0 : Int))) (PreH6 : (y_2 ≠ (0 : Int))) (PreH7 : (z = (0 : Int))) ,
  ((&(((y_2) # struct "list") ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** (dlistrep_shape y_4 y_2)
  ** ((&(((y_2) # struct "list") ->ₛ "next")) # Ptr |-> (y_4))
  ** ((&(((y_2) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((u) # struct "list") ->ₛ "prev")) # Ptr |-> (y))
  ** (dlistrep_shape y_3 u)
  ** ((&(((u) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ((&(((u) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((&(((y) # struct "list") ->ₛ "prev")) # Ptr |-> (t))
  ** ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** (dlistrep_shape z (0 : Int))
  ** ((&(((t) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
|--
  “ (u = t_next) ” &&
  “ (t ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (u ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (y_2 ≠ (0 : Int)) ” &&
  “ (z = (0 : Int)) ”
  &&  (dlistrep_shape u y)
  ** (dlistrep_shape y_2 (0 : Int))
  ** ((&(((y) # struct "list") ->ₛ "prev")) # Ptr |-> (t))
  ** ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ((&(((t) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)

noncomputable def multi_merge_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (y : Int) (z : Int) (t_prev : Int) (x_2 : Int) (y_2 : Int) (x_3 : Int) (y_3 : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u ≠ (0 : Int))) (PreH5 : (y ≠ (0 : Int))) (PreH6 : (y_2 = (0 : Int))) (PreH7 : (z = (0 : Int))) ,
  ((&(((u) # struct "list") ->ₛ "prev")) # Ptr |-> (y))
  ** (dlistrep_shape y_3 u)
  ** ((&(((u) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ((&(((u) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((&(((y) # struct "list") ->ₛ "prev")) # Ptr |-> (t))
  ** (dlistrep_shape y_2 y)
  ** ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** (dlistrep_shape z (0 : Int))
  ** ((&(((t) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
|--
  “ (u = t_next) ” &&
  “ (t ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (u ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (y_2 = (0 : Int)) ” &&
  “ (z = (0 : Int)) ”
  &&  (dlistrep_shape u y)
  ** (dlistrep_shape y_2 (0 : Int))
  ** ((&(((y) # struct "list") ->ₛ "prev")) # Ptr |-> (t))
  ** ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ((&(((t) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)

noncomputable def multi_merge_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (y : Int) (z : Int) (t_prev : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u = (0 : Int))) ,
  ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (t_next))
  ** (dlistrep_shape y (0 : Int))
  ** (dlistrep_shape z (0 : Int))
  ** (dlistrep_shape u t)
  ** ((&(((t) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
|--
  “ (u = t_next) ” &&
  “ (t ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (u = (0 : Int)) ”
  &&  (dlistrep_shape y (0 : Int))
  ** (dlistrep_shape z (0 : Int))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (t_next))
  ** ((&(((t) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)

noncomputable def multi_merge_partial_solve_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (v : Int) (t : Int) (u : Int) (t_next : Int) (t_prev : Int) (retval : Int) ,
forall (PreH1 : (u = t_next)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (u = (0 : Int))) (PreH5 : (retval ≠ (0 : Int))) ,
  (dlistrep_shape retval (0 : Int))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (retval))
  ** ((&(((t) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)
|--
  EX x_2 : Int, EX y : Int,
  “ (u = t_next) ” &&
  “ (t ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (u = (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  ((&(((retval) # struct "list") ->ₛ "prev")) # Ptr |->_)
  ** (dlistrep_shape y retval)
  ** ((&(((retval) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ((&(((retval) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (retval))
  ** ((&(((t) # struct "list") ->ₛ "prev")) # Ptr |-> (t_prev))
  ** (dllseg_shape x (0 : Int) t_prev t)

noncomputable def multi_rev_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (q : Int) ,
  ((( &( "y" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |->_)
  ** ((( &( "v" ) )) # Ptr |->_)
  ** ((( &( "t" ) )) # Ptr |->_)
  ** ((( &( "w" ) )) # Ptr |->_)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** (dlistrep_shape p (0 : Int))
  ** (dlistrep_shape q (0 : Int))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def multi_rev_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (q : Int) ,
  ((( &( "y" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |->_)
  ** ((( &( "v" ) )) # Ptr |->_)
  ** ((( &( "t" ) )) # Ptr |->_)
  ** ((( &( "w" ) )) # Ptr |-> ((0 : Int)))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** (dlistrep_shape p (0 : Int))
  ** (dlistrep_shape q (0 : Int))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def multi_rev_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (q : Int) (v : Int) (w : Int) (y : Int) (x : Int) ,
  ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** (dlistrep_shape w v)
  ** (dlistrep_shape v w)
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** (dlistrep_shape x y)
  ** (dlistrep_shape y x)
  ** ((( &( "t" ) )) # Ptr |->_)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "q" ) )) # Ptr |-> (q))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def multi_rev_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (q : Int) ,
  (dlistrep_shape p (0 : Int))
  ** (dlistrep_shape q (0 : Int))
|--
  (dlistrep_shape (0 : Int) p)
  ** (dlistrep_shape p (0 : Int))
  ** (dlistrep_shape (0 : Int) q)
  ** (dlistrep_shape q (0 : Int))

noncomputable def multi_rev_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (v : Int) (w : Int) (y : Int) (x : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (v ≠ (0 : Int))) ,
  ((&(((v) # struct "list") ->ₛ "next")) # Ptr |-> (w))
  ** (dlistrep_shape y_2 v)
  ** ((&(((v) # struct "list") ->ₛ "prev")) # Ptr |-> (y_2))
  ** ((&(((v) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** (dlistrep_shape w v)
  ** (dlistrep_shape x y)
  ** (dlistrep_shape y x)
  ** ((( &( "t" ) )) # Ptr |-> (y_2))
|--
  (dlistrep_shape v y_2)
  ** (dlistrep_shape y_2 v)
  ** (dlistrep_shape x y)
  ** (dlistrep_shape y x)
  ** ((( &( "t" ) )) # Ptr |->_)

noncomputable def multi_rev_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (v : Int) (w : Int) (y : Int) (x : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (v = (0 : Int))) (PreH2 : (y ≠ (0 : Int))) ,
  ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (x))
  ** (dlistrep_shape y_2 y)
  ** ((&(((y) # struct "list") ->ₛ "prev")) # Ptr |-> (y_2))
  ** ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** (dlistrep_shape w v)
  ** (dlistrep_shape x y)
  ** ((( &( "t" ) )) # Ptr |-> (y_2))
|--
  (dlistrep_shape w v)
  ** (dlistrep_shape v w)
  ** (dlistrep_shape y y_2)
  ** (dlistrep_shape y_2 y)
  ** ((( &( "t" ) )) # Ptr |->_)

noncomputable def multi_rev_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (v : Int) (y : Int) (retval : Int) ,
forall (PreH1 : (v = (0 : Int))) (PreH2 : (y = (0 : Int))) ,
  (dlistrep_shape retval (0 : Int))
|--
  (dlistrep_shape retval (0 : Int))

noncomputable def multi_rev_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (v : Int) (w : Int) (y : Int) (x : Int) ,
forall (PreH1 : (v ≠ (0 : Int))) ,
  (dlistrep_shape w v)
  ** (dlistrep_shape v w)
  ** (dlistrep_shape x y)
  ** (dlistrep_shape y x)
|--
  EX x_2 : Int, EX y_2 : Int,
  “ (v ≠ (0 : Int)) ”
  &&  ((&(((v) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** (dlistrep_shape y_2 v)
  ** ((&(((v) # struct "list") ->ₛ "prev")) # Ptr |-> (w))
  ** ((&(((v) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** (dlistrep_shape w v)
  ** (dlistrep_shape x y)
  ** (dlistrep_shape y x)

noncomputable def multi_rev_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (v : Int) (w : Int) (y : Int) (x : Int) ,
forall (PreH1 : (v = (0 : Int))) (PreH2 : (y ≠ (0 : Int))) ,
  (dlistrep_shape w v)
  ** (dlistrep_shape v w)
  ** (dlistrep_shape x y)
  ** (dlistrep_shape y x)
|--
  EX x_2 : Int, EX y_2 : Int,
  “ (v = (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ”
  &&  ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** (dlistrep_shape y_2 y)
  ** ((&(((y) # struct "list") ->ₛ "prev")) # Ptr |-> (x))
  ** ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** (dlistrep_shape w v)
  ** (dlistrep_shape x y)

noncomputable def multi_rev_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (v : Int) (w : Int) (y : Int) (x : Int) ,
forall (PreH1 : (v = (0 : Int))) (PreH2 : (y = (0 : Int))) ,
  (dlistrep_shape w v)
  ** (dlistrep_shape v w)
  ** (dlistrep_shape x y)
  ** (dlistrep_shape y x)
|--
  “ (v = (0 : Int)) ” &&
  “ (y = (0 : Int)) ”
  &&  (dlistrep_shape w (0 : Int))
  ** (dlistrep_shape x (0 : Int))


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_dll_copy_safety_wit_1 : dll_copy_safety_wit_1 (programVariables := programVariables)
  proof_of_dll_copy_safety_wit_2 : dll_copy_safety_wit_2 (programVariables := programVariables)
  proof_of_dll_copy_entail_wit_1 : dll_copy_entail_wit_1 (programVariables := programVariables)
  proof_of_dll_copy_entail_wit_2 : dll_copy_entail_wit_2 (programVariables := programVariables)
  proof_of_dll_copy_return_wit_1 : dll_copy_return_wit_1 (programVariables := programVariables)
  proof_of_dll_copy_return_wit_2 : dll_copy_return_wit_2 (programVariables := programVariables)
  proof_of_dll_copy_partial_solve_wit_1 : dll_copy_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_dll_copy_partial_solve_wit_2 : dll_copy_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_dll_copy_partial_solve_wit_3 : dll_copy_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_dll_copy_partial_solve_wit_4 : dll_copy_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_dll_free_entail_wit_1 : dll_free_entail_wit_1 (programVariables := programVariables)
  proof_of_dll_free_entail_wit_2 : dll_free_entail_wit_2 (programVariables := programVariables)
  proof_of_dll_free_return_wit_1 : dll_free_return_wit_1 (programVariables := programVariables)
  proof_of_dll_free_partial_solve_wit_1 : dll_free_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_dll_free_partial_solve_wit_2 : dll_free_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_reverse_safety_wit_1 : reverse_safety_wit_1 (programVariables := programVariables)
  proof_of_reverse_entail_wit_1 : reverse_entail_wit_1 (programVariables := programVariables)
  proof_of_reverse_entail_wit_2 : reverse_entail_wit_2 (programVariables := programVariables)
  proof_of_reverse_return_wit_1 : reverse_return_wit_1 (programVariables := programVariables)
  proof_of_reverse_partial_solve_wit_1 : reverse_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_append_safety_wit_1 : append_safety_wit_1 (programVariables := programVariables)
  proof_of_append_entail_wit_1 : append_entail_wit_1 (programVariables := programVariables)
  proof_of_append_entail_wit_2 : append_entail_wit_2 (programVariables := programVariables)
  proof_of_append_return_wit_1 : append_return_wit_1 (programVariables := programVariables)
  proof_of_append_return_wit_2 : append_return_wit_2 (programVariables := programVariables)
  proof_of_append_return_wit_3 : append_return_wit_3 (programVariables := programVariables)
  proof_of_append_partial_solve_wit_1 : append_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_append_partial_solve_wit_2 : append_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_append_partial_solve_wit_3 : append_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_iter_entail_wit_1 : iter_entail_wit_1 (programVariables := programVariables)
  proof_of_iter_entail_wit_2 : iter_entail_wit_2 (programVariables := programVariables)
  proof_of_iter_return_wit_1 : iter_return_wit_1 (programVariables := programVariables)
  proof_of_iter_partial_solve_wit_1 : iter_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_iter_back_safety_wit_1 : iter_back_safety_wit_1 (programVariables := programVariables)
  proof_of_iter_back_entail_wit_1 : iter_back_entail_wit_1 (programVariables := programVariables)
  proof_of_iter_back_entail_wit_2 : iter_back_entail_wit_2 (programVariables := programVariables)
  proof_of_iter_back_return_wit_1 : iter_back_return_wit_1 (programVariables := programVariables)
  proof_of_iter_back_return_wit_2 : iter_back_return_wit_2 (programVariables := programVariables)
  proof_of_iter_back_2_entail_wit_1 : iter_back_2_entail_wit_1 (programVariables := programVariables)
  proof_of_iter_back_2_entail_wit_2 : iter_back_2_entail_wit_2 (programVariables := programVariables)
  proof_of_iter_back_2_return_wit_1 : iter_back_2_return_wit_1 (programVariables := programVariables)
  proof_of_iter_back_2_return_wit_2 : iter_back_2_return_wit_2 (programVariables := programVariables)
  proof_of_multi_merge_safety_wit_1 : multi_merge_safety_wit_1 (programVariables := programVariables)
  proof_of_multi_merge_safety_wit_2 : multi_merge_safety_wit_2 (programVariables := programVariables)
  proof_of_multi_merge_safety_wit_3 : multi_merge_safety_wit_3 (programVariables := programVariables)
  proof_of_multi_merge_safety_wit_4 : multi_merge_safety_wit_4 (programVariables := programVariables)
  proof_of_multi_merge_entail_wit_1 : multi_merge_entail_wit_1 (programVariables := programVariables)
  proof_of_multi_merge_entail_wit_2_1 : multi_merge_entail_wit_2_1 (programVariables := programVariables)
  proof_of_multi_merge_entail_wit_2_2 : multi_merge_entail_wit_2_2 (programVariables := programVariables)
  proof_of_multi_merge_entail_wit_2_3 : multi_merge_entail_wit_2_3 (programVariables := programVariables)
  proof_of_multi_merge_entail_wit_2_4 : multi_merge_entail_wit_2_4 (programVariables := programVariables)
  proof_of_multi_merge_return_wit_1 : multi_merge_return_wit_1 (programVariables := programVariables)
  proof_of_multi_merge_return_wit_2 : multi_merge_return_wit_2 (programVariables := programVariables)
  proof_of_multi_merge_return_wit_3 : multi_merge_return_wit_3 (programVariables := programVariables)
  proof_of_multi_merge_return_wit_4 : multi_merge_return_wit_4 (programVariables := programVariables)
  proof_of_multi_merge_return_wit_5 : multi_merge_return_wit_5 (programVariables := programVariables)
  proof_of_multi_merge_return_wit_6 : multi_merge_return_wit_6 (programVariables := programVariables)
  proof_of_multi_merge_partial_solve_wit_1 : multi_merge_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_multi_merge_partial_solve_wit_2 : multi_merge_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_multi_merge_partial_solve_wit_3 : multi_merge_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_multi_merge_partial_solve_wit_4 : multi_merge_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_multi_merge_partial_solve_wit_5 : multi_merge_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_multi_merge_partial_solve_wit_6 : multi_merge_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_multi_merge_partial_solve_wit_7 : multi_merge_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_multi_merge_partial_solve_wit_8 : multi_merge_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_multi_merge_partial_solve_wit_9 : multi_merge_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_multi_merge_partial_solve_wit_10 : multi_merge_partial_solve_wit_10 (programVariables := programVariables)
  proof_of_multi_merge_partial_solve_wit_11 : multi_merge_partial_solve_wit_11 (programVariables := programVariables)
  proof_of_multi_merge_partial_solve_wit_12 : multi_merge_partial_solve_wit_12 (programVariables := programVariables)
  proof_of_multi_merge_partial_solve_wit_13 : multi_merge_partial_solve_wit_13 (programVariables := programVariables)
  proof_of_multi_merge_partial_solve_wit_14 : multi_merge_partial_solve_wit_14 (programVariables := programVariables)
  proof_of_multi_rev_safety_wit_1 : multi_rev_safety_wit_1 (programVariables := programVariables)
  proof_of_multi_rev_safety_wit_2 : multi_rev_safety_wit_2 (programVariables := programVariables)
  proof_of_multi_rev_safety_wit_3 : multi_rev_safety_wit_3 (programVariables := programVariables)
  proof_of_multi_rev_entail_wit_1 : multi_rev_entail_wit_1 (programVariables := programVariables)
  proof_of_multi_rev_entail_wit_2_1 : multi_rev_entail_wit_2_1 (programVariables := programVariables)
  proof_of_multi_rev_entail_wit_2_2 : multi_rev_entail_wit_2_2 (programVariables := programVariables)
  proof_of_multi_rev_return_wit_1 : multi_rev_return_wit_1 (programVariables := programVariables)
  proof_of_multi_rev_partial_solve_wit_1 : multi_rev_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_multi_rev_partial_solve_wit_2 : multi_rev_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_multi_rev_partial_solve_wit_3 : multi_rev_partial_solve_wit_3 (programVariables := programVariables)

end SimpleC.EE.QCP_demos_human.dll_auto_goal
