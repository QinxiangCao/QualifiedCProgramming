import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.QCP_demos_human.sll_auto_c_program
import SimpleC.EE.QCP_demos_human.sll_auto_c_program_spec
import SimpleC.EE.QCP_demos_human.sll_shape_def_h_program
import SimpleC.EE.QCP_demos_LLM.sll_shape_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_human.sll_auto_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_human.sll_auto_c_program
open SimpleC.EE.QCP_demos_human.sll_shape_def_h_program
open SimpleC.EE.QCP_demos_LLM
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.QCP_demos_human.sll_auto_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance sll_auto_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def sll_copy_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) ,
  ((( &( "t" ) )) # Ptr |->_)
  ** ((( &( "p" ) )) # Ptr |->_)
  ** ((( &( "y" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  x)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def sll_copy_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) ,
forall (PreH1 : (x = (0 : Int))) ,
  ((( &( "t" ) )) # Ptr |->_)
  ** ((( &( "p" ) )) # Ptr |->_)
  ** ((( &( "y" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  x)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def sll_copy_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (x_2 : Int) (y : Int) (retval : Int) (retval_next : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval_next = (0 : Int))) (PreH3 : (x ≠ (0 : Int))) ,
  ((&(((retval) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** ((&(((retval) # struct "list") ->ₛ "next")) # Ptr |-> (retval_next))
  ** ((&(((x) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y)
  ** ((&(((x) # struct "list") ->ₛ "next")) # Ptr |-> (y))
|--
  EX v : Int, EX t_next : Int,
  “ (retval ≠ (0 : Int)) ” &&
  “ (t_next = (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval_next = (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((&(((retval) # struct "list") ->ₛ "next")) # Ptr |-> (t_next))
  ** ((&(((retval) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.lseg  x y)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.lseg  retval retval)

noncomputable def sll_copy_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (retval : Int) (retval_next : Int) (v : Int) (t : Int) (t_next : Int) (p : Int) (y : Int) (x_2 : Int) (y_2 : Int) (retval_2 : Int) (retval_next_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval_next_2 = (0 : Int))) (PreH3 : (t ≠ (0 : Int))) (PreH4 : (t_next = (0 : Int))) (PreH5 : (retval ≠ (0 : Int))) (PreH6 : (retval_next = (0 : Int))) (PreH7 : (x ≠ (0 : Int))) (PreH8 : (p ≠ (0 : Int))) ,
  ((&(((retval_2) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** ((&(((retval_2) # struct "list") ->ₛ "next")) # Ptr |-> (retval_next_2))
  ** ((&(((p) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y_2)
  ** ((&(((p) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (retval_2))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.lseg  x p)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.lseg  y t)
|--
  EX v_2 : Int, EX t_next_2 : Int,
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (t_next_2 = (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval_next = (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((&(((retval_2) # struct "list") ->ₛ "next")) # Ptr |-> (t_next_2))
  ** ((&(((retval_2) # struct "list") ->ₛ "data")) # Int |-> (v_2))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.lseg  x y_2)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y_2)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.lseg  y retval_2)

noncomputable def sll_copy_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (retval : Int) (retval_next : Int) (v : Int) (t : Int) (t_next : Int) (p : Int) (y : Int) ,
forall (PreH1 : (t ≠ (0 : Int))) (PreH2 : (t_next = (0 : Int))) (PreH3 : (retval ≠ (0 : Int))) (PreH4 : (retval_next = (0 : Int))) (PreH5 : (x ≠ (0 : Int))) (PreH6 : (p = (0 : Int))) ,
  ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (t_next))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.lseg  x p)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  p)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.lseg  y t)
|--
  ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  x)

noncomputable def sll_copy_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) ,
forall (PreH1 : (x = (0 : Int))) ,
  ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  x)
|--
  ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  (0 : Int))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  x)

noncomputable def sll_copy_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) ,
forall (PreH1 : (x ≠ (0 : Int))) ,
  ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  x)
|--
  EX x_2 : Int, EX y : Int,
  “ (x ≠ (0 : Int)) ”
  &&  ((&(((x) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y)
  ** ((&(((x) # struct "list") ->ₛ "next")) # Ptr |-> (y))

noncomputable def sll_copy_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (x_2 : Int) (y : Int) ,
forall (PreH1 : (x ≠ (0 : Int))) ,
  ((&(((x) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y)
  ** ((&(((x) # struct "list") ->ₛ "next")) # Ptr |-> (y))
|--
  “ (x_2 = x_2) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((&(((x) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y)
  ** ((&(((x) # struct "list") ->ₛ "next")) # Ptr |-> (y))

noncomputable def sll_copy_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (retval : Int) (retval_next : Int) (v : Int) (t : Int) (t_next : Int) (p : Int) (y : Int) ,
forall (PreH1 : (t ≠ (0 : Int))) (PreH2 : (t_next = (0 : Int))) (PreH3 : (retval ≠ (0 : Int))) (PreH4 : (retval_next = (0 : Int))) (PreH5 : (x ≠ (0 : Int))) (PreH6 : (p ≠ (0 : Int))) ,
  ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (t_next))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.lseg  x p)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  p)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.lseg  y t)
|--
  EX x_2 : Int, EX y_2 : Int,
  “ (t ≠ (0 : Int)) ” &&
  “ (t_next = (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval_next = (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ”
  &&  ((&(((p) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y_2)
  ** ((&(((p) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (t_next))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.lseg  x p)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.lseg  y t)

noncomputable def sll_copy_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (retval : Int) (retval_next : Int) (v : Int) (t : Int) (t_next : Int) (p : Int) (y : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (t ≠ (0 : Int))) (PreH2 : (t_next = (0 : Int))) (PreH3 : (retval ≠ (0 : Int))) (PreH4 : (retval_next = (0 : Int))) (PreH5 : (x ≠ (0 : Int))) (PreH6 : (p ≠ (0 : Int))) ,
  ((&(((p) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y_2)
  ** ((&(((p) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (t_next))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.lseg  x p)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.lseg  y t)
|--
  “ (x_2 = x_2) ” &&
  “ (t ≠ (0 : Int)) ” &&
  “ (t_next = (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval_next = (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ”
  &&  ((&(((p) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y_2)
  ** ((&(((p) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (t_next))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.lseg  x p)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.lseg  y t)

noncomputable def sll_free_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) ,
  ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  x)
|--
  ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  x)

noncomputable def sll_free_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) ,
forall (PreH1 : (x ≠ (0 : Int))) ,
  ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y)
  ** ((( &( "y" ) )) # Ptr |-> (y))
|--
  ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y)
  ** ((( &( "y" ) )) # Ptr |->_)

noncomputable def sll_free_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) ,
forall (PreH1 : (x = (0 : Int))) ,
  ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  x)
|--
  TT && emp 

noncomputable def sll_free_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) ,
forall (PreH1 : (x ≠ (0 : Int))) ,
  ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  x)
|--
  EX x_2 : Int, EX y : Int,
  “ (x ≠ (0 : Int)) ”
  &&  ((&(((x) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y)
  ** ((&(((x) # struct "list") ->ₛ "data")) # Int |-> (x_2))

noncomputable def sll_free_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (x_2 : Int) (y : Int) ,
forall (PreH1 : (x ≠ (0 : Int))) ,
  ((&(((x) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y)
  ** ((&(((x) # struct "list") ->ₛ "data")) # Int |-> (x_2))
|--
  “ (x ≠ (0 : Int)) ”
  &&  ((&(((x) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** ((&(((x) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y)

noncomputable def reverse_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) ,
  ((( &( "w" ) )) # Ptr |->_)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  p)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def reverse_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) ,
  ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  p)
|--
  ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  (0 : Int))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  p)

noncomputable def reverse_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w : Int) (v : Int) (x : Int) (y : Int) ,
forall (PreH1 : (v ≠ (0 : Int))) ,
  ((&(((v) # struct "list") ->ₛ "next")) # Ptr |-> (w))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y)
  ** ((&(((v) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  w)
|--
  ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  v)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y)

noncomputable def reverse_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w : Int) (v : Int) ,
forall (PreH1 : (v = (0 : Int))) ,
  ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  w)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  v)
|--
  ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  w)

noncomputable def reverse_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w : Int) (v : Int) ,
forall (PreH1 : (v ≠ (0 : Int))) ,
  ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  w)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  v)
|--
  EX x : Int, EX y : Int,
  “ (v ≠ (0 : Int)) ”
  &&  ((&(((v) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y)
  ** ((&(((v) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  w)

noncomputable def append_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) ,
  ((( &( "u" ) )) # Ptr |->_)
  ** ((( &( "t" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  x)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def append_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (x ≠ (0 : Int))) ,
  ((&(((x) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y_2)
  ** ((&(((x) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y)
|--
  EX w : Int,
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((&(((x) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&(((x) # struct "list") ->ₛ "data")) # Int |-> (w))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y_2)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.lseg  x x)

noncomputable def append_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (w : Int) (t : Int) (u : Int) (y : Int) (x_2 : Int) (x_3 : Int) (y_2 : Int) ,
forall (PreH1 : (t ≠ (0 : Int))) (PreH2 : (x ≠ (0 : Int))) (PreH3 : (u ≠ (0 : Int))) ,
  ((&(((u) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y_2)
  ** ((&(((u) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (u))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (w))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.lseg  x_2 t)
|--
  EX w_2 : Int,
  “ (u ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((&(((u) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&(((u) # struct "list") ->ₛ "data")) # Int |-> (w_2))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y_2)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.lseg  x_2 u)

noncomputable def append_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (w : Int) (t : Int) (u : Int) (y : Int) (x_2 : Int) ,
forall (PreH1 : (t ≠ (0 : Int))) (PreH2 : (x ≠ (0 : Int))) (PreH3 : (u = (0 : Int))) ,
  ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (w))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  u)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.lseg  x_2 t)
|--
  ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  x_2)

noncomputable def append_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) ,
forall (PreH1 : (x = (0 : Int))) ,
  ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  x)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y)
|--
  ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y)

noncomputable def append_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) ,
forall (PreH1 : (x ≠ (0 : Int))) ,
  ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  x)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y)
|--
  EX x_2 : Int, EX y_2 : Int,
  “ (x ≠ (0 : Int)) ”
  &&  ((&(((x) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y_2)
  ** ((&(((x) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y)

noncomputable def append_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (w : Int) (t : Int) (u : Int) (y : Int) (x_2 : Int) ,
forall (PreH1 : (t ≠ (0 : Int))) (PreH2 : (x ≠ (0 : Int))) (PreH3 : (u ≠ (0 : Int))) ,
  ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (u))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (w))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  u)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.lseg  x_2 t)
|--
  EX x_3 : Int, EX y_2 : Int,
  “ (t ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (u ≠ (0 : Int)) ”
  &&  ((&(((u) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y_2)
  ** ((&(((u) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (u))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (w))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.lseg  x_2 t)

noncomputable def merge_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) ,
  ((( &( "t" ) )) # Ptr |->_)
  ** ((( &( "z" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  x)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def merge_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (t : Int) (x_2 : Int) (z : Int) (x_3 : Int) (y_2 : Int) (x_4 : Int) (y_3 : Int) ,
forall (PreH1 : (y = t)) (PreH2 : (x_2 ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (y ≠ (0 : Int))) ,
  ((&(((x_2) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y_3)
  ** ((&(((x_2) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y_2)
  ** ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "t" ) )) # Ptr |-> (y_2))
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.lseg  z x_2)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def merge_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) ,
forall (PreH1 : (x ≠ (0 : Int))) ,
  ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  x)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y)
|--
  “ (y = y) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.lseg  x x)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  x)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y)

noncomputable def merge_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (t : Int) (x_2 : Int) (z : Int) (x_3 : Int) (y_2 : Int) (x_4 : Int) (y_3 : Int) ,
forall (PreH1 : (y_3 ≠ (0 : Int))) (PreH2 : (y = t)) (PreH3 : (x_2 ≠ (0 : Int))) (PreH4 : (x ≠ (0 : Int))) (PreH5 : (y ≠ (0 : Int))) ,
  ((&(((x_2) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y_3)
  ** ((&(((x_2) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y_2)
  ** ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.lseg  z x_2)
|--
  “ (y_2 = y_2) ” &&
  “ (y_3 ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.lseg  z y_3)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y_3)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y_2)

noncomputable def merge_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (t : Int) (x_2 : Int) (z : Int) ,
forall (PreH1 : (y = t)) (PreH2 : (x_2 ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (y = (0 : Int))) ,
  ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.lseg  z x_2)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  x_2)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y)
|--
  ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  z)

noncomputable def merge_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (t : Int) (x_2 : Int) (z : Int) (x_3 : Int) (y_2 : Int) (x_4 : Int) (y_3 : Int) ,
forall (PreH1 : (y_3 = (0 : Int))) (PreH2 : (y = t)) (PreH3 : (x_2 ≠ (0 : Int))) (PreH4 : (x ≠ (0 : Int))) (PreH5 : (y ≠ (0 : Int))) ,
  ((&(((x_2) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y_3)
  ** ((&(((x_2) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y_2)
  ** ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.lseg  z x_2)
|--
  ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  z)

noncomputable def merge_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) ,
forall (PreH1 : (x = (0 : Int))) ,
  ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  x)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y)
|--
  ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y)

noncomputable def merge_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (t : Int) (x_2 : Int) (z : Int) ,
forall (PreH1 : (y = t)) (PreH2 : (x_2 ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (y ≠ (0 : Int))) ,
  ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.lseg  z x_2)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  x_2)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y)
|--
  EX x_3 : Int, EX y_2 : Int,
  “ (y = t) ” &&
  “ (x_2 ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ”
  &&  ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y_2)
  ** ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.lseg  z x_2)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  x_2)

noncomputable def merge_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (t : Int) (x_2 : Int) (z : Int) (x_3 : Int) (y_2 : Int) ,
forall (PreH1 : (y = t)) (PreH2 : (x_2 ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (y ≠ (0 : Int))) ,
  ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y_2)
  ** ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.lseg  z x_2)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  x_2)
|--
  EX x_4 : Int, EX y_3 : Int,
  “ (y = t) ” &&
  “ (x_2 ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ”
  &&  ((&(((x_2) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y_3)
  ** ((&(((x_2) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y_2)
  ** ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.lseg  z x_2)

noncomputable def multi_append_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (z : Int) ,
  ((( &( "u" ) )) # Ptr |->_)
  ** ((( &( "t" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  x)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  z)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def multi_append_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (z : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (x ≠ (0 : Int))) ,
  ((&(((x) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y_2)
  ** ((&(((x) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  z)
|--
  EX v : Int,
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((&(((x) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((x) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  z)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y_2)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.lseg  x x)

noncomputable def multi_append_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (v : Int) (t : Int) (u : Int) (y : Int) (z : Int) (x_2 : Int) (x_3 : Int) (y_2 : Int) (x_4 : Int) (y_3 : Int) ,
forall (PreH1 : (t ≠ (0 : Int))) (PreH2 : (x ≠ (0 : Int))) (PreH3 : (u ≠ (0 : Int))) (PreH4 : (y ≠ (0 : Int))) ,
  ((&(((u) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y_3)
  ** ((&(((u) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (u))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y_2)
  ** ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  z)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.lseg  x_2 t)
|--
  EX v_2 : Int,
  “ (u ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((&(((u) # struct "list") ->ₛ "data")) # Int |-> (v_2))
  ** ((&(((u) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y_2)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  z)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y_3)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.lseg  x_2 u)

noncomputable def multi_append_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (v : Int) (t : Int) (u : Int) (x_2 : Int) (retval : Int) ,
forall (PreH1 : (t ≠ (0 : Int))) (PreH2 : (x ≠ (0 : Int))) (PreH3 : (u = (0 : Int))) ,
  ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  retval)
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (retval))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.lseg  x_2 t)
|--
  ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  x_2)

noncomputable def multi_append_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (v : Int) (t : Int) (u : Int) (y : Int) (x_2 : Int) (retval : Int) ,
forall (PreH1 : (t ≠ (0 : Int))) (PreH2 : (x ≠ (0 : Int))) (PreH3 : (u ≠ (0 : Int))) (PreH4 : (y = (0 : Int))) ,
  ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  retval)
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (retval))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.lseg  x_2 t)
|--
  ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  x_2)

noncomputable def multi_append_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (retval : Int) ,
forall (PreH1 : (x = (0 : Int))) ,
  ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  retval)
|--
  ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  retval)

noncomputable def multi_append_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (z : Int) ,
forall (PreH1 : (x = (0 : Int))) ,
  ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  x)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  z)
|--
  “ (x = (0 : Int)) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  z)

noncomputable def multi_append_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (z : Int) ,
forall (PreH1 : (x ≠ (0 : Int))) ,
  ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  x)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  z)
|--
  EX x_2 : Int, EX y_2 : Int,
  “ (x ≠ (0 : Int)) ”
  &&  ((&(((x) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y_2)
  ** ((&(((x) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  z)

noncomputable def multi_append_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (v : Int) (t : Int) (u : Int) (y : Int) (z : Int) (x_2 : Int) ,
forall (PreH1 : (t ≠ (0 : Int))) (PreH2 : (x ≠ (0 : Int))) (PreH3 : (u ≠ (0 : Int))) (PreH4 : (y ≠ (0 : Int))) ,
  ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  z)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  u)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.lseg  x_2 t)
|--
  EX x_3 : Int, EX y_2 : Int,
  “ (t ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (u ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ”
  &&  ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y_2)
  ** ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  z)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  u)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.lseg  x_2 t)

noncomputable def multi_append_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (v : Int) (t : Int) (u : Int) (y : Int) (z : Int) (x_2 : Int) (x_3 : Int) (y_2 : Int) ,
forall (PreH1 : (t ≠ (0 : Int))) (PreH2 : (x ≠ (0 : Int))) (PreH3 : (u ≠ (0 : Int))) (PreH4 : (y ≠ (0 : Int))) ,
  ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (u))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y_2)
  ** ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  z)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  u)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.lseg  x_2 t)
|--
  EX x_4 : Int, EX y_3 : Int,
  “ (t ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (u ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ”
  &&  ((&(((u) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y_3)
  ** ((&(((u) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (u))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y_2)
  ** ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  z)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.lseg  x_2 t)

noncomputable def multi_append_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (v : Int) (t : Int) (u : Int) (y : Int) (z : Int) (x_2 : Int) ,
forall (PreH1 : (t ≠ (0 : Int))) (PreH2 : (x ≠ (0 : Int))) (PreH3 : (u ≠ (0 : Int))) (PreH4 : (y = (0 : Int))) ,
  ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (u))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  z)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  u)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.lseg  x_2 t)
|--
  “ (t ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (u ≠ (0 : Int)) ” &&
  “ (y = (0 : Int)) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  u)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  z)
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (u))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.lseg  x_2 t)

noncomputable def multi_append_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (v : Int) (t : Int) (u : Int) (y : Int) (z : Int) (x_2 : Int) ,
forall (PreH1 : (t ≠ (0 : Int))) (PreH2 : (x ≠ (0 : Int))) (PreH3 : (u = (0 : Int))) ,
  ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (u))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  z)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  u)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.lseg  x_2 t)
|--
  “ (t ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (u = (0 : Int)) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  y)
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  z)
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (u))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.lseg  x_2 t)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_sll_copy_safety_wit_1 : sll_copy_safety_wit_1 (programVariables := programVariables)
  proof_of_sll_copy_safety_wit_2 : sll_copy_safety_wit_2 (programVariables := programVariables)
  proof_of_sll_copy_entail_wit_1 : sll_copy_entail_wit_1 (programVariables := programVariables)
  proof_of_sll_copy_entail_wit_2 : sll_copy_entail_wit_2 (programVariables := programVariables)
  proof_of_sll_copy_return_wit_1 : sll_copy_return_wit_1 (programVariables := programVariables)
  proof_of_sll_copy_return_wit_2 : sll_copy_return_wit_2 (programVariables := programVariables)
  proof_of_sll_copy_partial_solve_wit_1 : sll_copy_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_sll_copy_partial_solve_wit_2 : sll_copy_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_sll_copy_partial_solve_wit_3 : sll_copy_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_sll_copy_partial_solve_wit_4 : sll_copy_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_sll_free_entail_wit_1 : sll_free_entail_wit_1 (programVariables := programVariables)
  proof_of_sll_free_entail_wit_2 : sll_free_entail_wit_2 (programVariables := programVariables)
  proof_of_sll_free_return_wit_1 : sll_free_return_wit_1 (programVariables := programVariables)
  proof_of_sll_free_partial_solve_wit_1 : sll_free_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_sll_free_partial_solve_wit_2 : sll_free_partial_solve_wit_2 (programVariables := programVariables)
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
  proof_of_append_partial_solve_wit_1 : append_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_append_partial_solve_wit_2 : append_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_merge_safety_wit_1 : merge_safety_wit_1 (programVariables := programVariables)
  proof_of_merge_safety_wit_2 : merge_safety_wit_2 (programVariables := programVariables)
  proof_of_merge_entail_wit_1 : merge_entail_wit_1 (programVariables := programVariables)
  proof_of_merge_entail_wit_2 : merge_entail_wit_2 (programVariables := programVariables)
  proof_of_merge_return_wit_1 : merge_return_wit_1 (programVariables := programVariables)
  proof_of_merge_return_wit_2 : merge_return_wit_2 (programVariables := programVariables)
  proof_of_merge_return_wit_3 : merge_return_wit_3 (programVariables := programVariables)
  proof_of_merge_partial_solve_wit_1 : merge_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_merge_partial_solve_wit_2 : merge_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_multi_append_safety_wit_1 : multi_append_safety_wit_1 (programVariables := programVariables)
  proof_of_multi_append_entail_wit_1 : multi_append_entail_wit_1 (programVariables := programVariables)
  proof_of_multi_append_entail_wit_2 : multi_append_entail_wit_2 (programVariables := programVariables)
  proof_of_multi_append_return_wit_1 : multi_append_return_wit_1 (programVariables := programVariables)
  proof_of_multi_append_return_wit_2 : multi_append_return_wit_2 (programVariables := programVariables)
  proof_of_multi_append_return_wit_3 : multi_append_return_wit_3 (programVariables := programVariables)
  proof_of_multi_append_partial_solve_wit_1 : multi_append_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_multi_append_partial_solve_wit_2 : multi_append_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_multi_append_partial_solve_wit_3 : multi_append_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_multi_append_partial_solve_wit_4 : multi_append_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_multi_append_partial_solve_wit_5 : multi_append_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_multi_append_partial_solve_wit_6 : multi_append_partial_solve_wit_6 (programVariables := programVariables)

end SimpleC.EE.QCP_demos_human.sll_auto_goal
