import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.QCP_demos_human.dll_queue_c_program
import SimpleC.EE.QCP_demos_human.dll_queue_c_program_spec
import SimpleC.EE.QCP_demos_human.dll_queue_def_h_program
import SimpleC.EE.QCP_demos_LLM.dll_queue_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_human.dll_queue_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_human.dll_queue_c_program
open SimpleC.EE.QCP_demos_human.dll_queue_def_h_program
open SimpleC.EE.QCP_demos_LLM
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.QCP_demos_human.dll_queue_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance dll_queue_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def enqueue_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (q : Int) (x : Int) (q_tail : Int) (q_head : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) ,
  ((&(((retval) # struct "list") ->ₛ "next")) # Ptr |-> ((0 : Int)))
  ** ((&(((retval) # struct "list") ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&(((retval) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** ((( &( "p" ) )) # Ptr |-> (retval))
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (q_tail))
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (q_head))
  ** (dllseg q_head (0 : Int) (0 : Int) q_tail l)
  ** ((( &( "x" ) )) # Int |-> (x))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def enqueue_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (q : Int) (x : Int) (q_tail : Int) (q_head : Int) (retval : Int) ,
forall (PreH1 : (q_head = (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) ,
  ((&(((retval) # struct "list") ->ₛ "next")) # Ptr |-> ((0 : Int)))
  ** ((&(((retval) # struct "list") ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&(((retval) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** ((( &( "p" ) )) # Ptr |-> (retval))
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (retval))
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (retval))
  ** (dllseg q_head (0 : Int) (0 : Int) q_tail l)
  ** ((( &( "x" ) )) # Int |-> (x))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def enqueue_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (q : Int) (x : Int) (q_tail : Int) (q_head : Int) (retval : Int) ,
forall (PreH1 : (q_head = (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) ,
  ((&(((retval) # struct "list") ->ₛ "next")) # Ptr |-> ((0 : Int)))
  ** ((&(((retval) # struct "list") ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&(((retval) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** ((( &( "p" ) )) # Ptr |-> (retval))
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (retval))
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (retval))
  ** (dllseg q_head (0 : Int) (0 : Int) q_tail l)
  ** ((( &( "x" ) )) # Int |-> (x))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def enqueue_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (q : Int) (x : Int) (q_tail : Int) (q_head : Int) (retval : Int) (l0 : (List Int)) (q_tail_data : Int) (q_tail_next : Int) (q_tail_prev : Int) ,
forall (PreH1 : (q_tail ≠ (0 : Int))) (PreH2 : (l = (l0 ++ (q_tail_data :: (@List.nil Int))))) (PreH3 : (q_tail_next = (0 : Int))) (PreH4 : (q_head ≠ (0 : Int))) (PreH5 : (retval ≠ (0 : Int))) ,
  ((( &( "q" ) )) # Ptr |-> (q))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (retval))
  ** ((&(((q_tail) # struct "list") ->ₛ "data")) # Int |-> (q_tail_data))
  ** ((&(((q_tail) # struct "list") ->ₛ "next")) # Ptr |-> (retval))
  ** ((&(((q_tail) # struct "list") ->ₛ "prev")) # Ptr |-> (q_tail_prev))
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (q_head))
  ** (dllseg q_head q_tail (0 : Int) q_tail_prev l0)
  ** ((&(((retval) # struct "list") ->ₛ "next")) # Ptr |-> ((0 : Int)))
  ** ((&(((retval) # struct "list") ->ₛ "prev")) # Ptr |-> (q_tail))
  ** ((&(((retval) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** ((( &( "p" ) )) # Ptr |-> (retval))
  ** ((( &( "x" ) )) # Int |-> (x))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def enqueue_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (q : Int) (x : Int) (q_tail : Int) (q_head : Int) (retval : Int) ,
forall (PreH1 : (q_head = (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) ,
  ((&(((retval) # struct "list") ->ₛ "next")) # Ptr |-> ((0 : Int)))
  ** ((&(((retval) # struct "list") ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&(((retval) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (retval))
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (retval))
  ** (dllseg q_head (0 : Int) (0 : Int) q_tail l)
|--
  (store_queue q (l ++ (x :: (@List.nil Int))))
) ∨
(
forall (l : (List Int)) (q : Int) (x : Int) (q_tail : Int) (q_head : Int) (retval : Int) ,
forall (PreH1 : (x <= INT_MAX)) (PreH2 : (x >= INT_MIN)) (PreH3 : (q_head = (0 : Int))) (PreH4 : (retval ≠ (0 : Int))) ,
  ((&(((retval) # struct "list") ->ₛ "next")) # Ptr |-> ((0 : Int)))
  ** ((&(((retval) # struct "list") ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&(((retval) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (retval))
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (retval))
  ** (dllseg q_head (0 : Int) (0 : Int) q_tail l)
|--
  (store_queue q (l ++ (x :: (@List.nil Int))))
)

noncomputable def enqueue_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (q : Int) (x : Int) (q_tail : Int) (q_head : Int) (retval : Int) ,
forall (PreH1 : (x <= INT_MAX)) (PreH2 : (x >= INT_MIN)) (PreH3 : (q_head = (0 : Int))) (PreH4 : (retval ≠ (0 : Int))) ,
  ((&(((retval) # struct "list") ->ₛ "next")) # Ptr |-> ((0 : Int)))
  ** ((&(((retval) # struct "list") ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&(((retval) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (retval))
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (retval))
  ** (dllseg q_head (0 : Int) (0 : Int) q_tail l)
|--
  (store_queue q (l ++ (x :: (@List.nil Int))))

noncomputable def enqueue_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (q : Int) (x : Int) (q_tail : Int) (q_head : Int) (retval : Int) (l0 : (List Int)) (q_tail_data : Int) (q_tail_next : Int) (q_tail_prev : Int) ,
forall (PreH1 : (q_tail ≠ (0 : Int))) (PreH2 : (l = (l0 ++ (q_tail_data :: (@List.nil Int))))) (PreH3 : (q_tail_next = (0 : Int))) (PreH4 : (q_head ≠ (0 : Int))) (PreH5 : (retval ≠ (0 : Int))) ,
  ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (retval))
  ** ((&(((q_tail) # struct "list") ->ₛ "data")) # Int |-> (q_tail_data))
  ** ((&(((q_tail) # struct "list") ->ₛ "next")) # Ptr |-> (retval))
  ** ((&(((q_tail) # struct "list") ->ₛ "prev")) # Ptr |-> (q_tail_prev))
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (q_head))
  ** (dllseg q_head q_tail (0 : Int) q_tail_prev l0)
  ** ((&(((retval) # struct "list") ->ₛ "next")) # Ptr |-> ((0 : Int)))
  ** ((&(((retval) # struct "list") ->ₛ "prev")) # Ptr |-> (q_tail))
  ** ((&(((retval) # struct "list") ->ₛ "data")) # Int |-> (x))
|--
  (store_queue q (l ++ (x :: (@List.nil Int))))
) ∨
(
forall (l : (List Int)) (q : Int) (x : Int) (q_tail : Int) (q_head : Int) (retval : Int) (l0 : (List Int)) (q_tail_data : Int) (q_tail_next : Int) (q_tail_prev : Int) ,
forall (PreH1 : (x <= INT_MAX)) (PreH2 : (q_tail_data <= INT_MAX)) (PreH3 : (x >= INT_MIN)) (PreH4 : (q_tail_data >= INT_MIN)) (PreH5 : (q_tail ≠ (0 : Int))) (PreH6 : (l = (l0 ++ (q_tail_data :: (@List.nil Int))))) (PreH7 : (q_tail_next = (0 : Int))) (PreH8 : (q_head ≠ (0 : Int))) (PreH9 : (retval ≠ (0 : Int))) ,
  ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (retval))
  ** ((&(((q_tail) # struct "list") ->ₛ "data")) # Int |-> (q_tail_data))
  ** ((&(((q_tail) # struct "list") ->ₛ "next")) # Ptr |-> (retval))
  ** ((&(((q_tail) # struct "list") ->ₛ "prev")) # Ptr |-> (q_tail_prev))
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (q_head))
  ** (dllseg q_head q_tail (0 : Int) q_tail_prev l0)
  ** ((&(((retval) # struct "list") ->ₛ "next")) # Ptr |-> ((0 : Int)))
  ** ((&(((retval) # struct "list") ->ₛ "prev")) # Ptr |-> (q_tail))
  ** ((&(((retval) # struct "list") ->ₛ "data")) # Int |-> (x))
|--
  (store_queue q (l ++ (x :: (@List.nil Int))))
)

noncomputable def enqueue_return_wit_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (q : Int) (x : Int) (q_tail : Int) (q_head : Int) (retval : Int) (l0 : (List Int)) (q_tail_data : Int) (q_tail_next : Int) (q_tail_prev : Int) ,
forall (PreH1 : (x <= INT_MAX)) (PreH2 : (q_tail_data <= INT_MAX)) (PreH3 : (x >= INT_MIN)) (PreH4 : (q_tail_data >= INT_MIN)) (PreH5 : (q_tail ≠ (0 : Int))) (PreH6 : (l = (l0 ++ (q_tail_data :: (@List.nil Int))))) (PreH7 : (q_tail_next = (0 : Int))) (PreH8 : (q_head ≠ (0 : Int))) (PreH9 : (retval ≠ (0 : Int))) ,
  ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (retval))
  ** ((&(((q_tail) # struct "list") ->ₛ "data")) # Int |-> (q_tail_data))
  ** ((&(((q_tail) # struct "list") ->ₛ "next")) # Ptr |-> (retval))
  ** ((&(((q_tail) # struct "list") ->ₛ "prev")) # Ptr |-> (q_tail_prev))
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (q_head))
  ** (dllseg q_head q_tail (0 : Int) q_tail_prev l0)
  ** ((&(((retval) # struct "list") ->ₛ "next")) # Ptr |-> ((0 : Int)))
  ** ((&(((retval) # struct "list") ->ₛ "prev")) # Ptr |-> (q_tail))
  ** ((&(((retval) # struct "list") ->ₛ "data")) # Int |-> (x))
|--
  (store_queue q (l ++ (x :: (@List.nil Int))))

noncomputable def enqueue_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (q : Int) ,
  (store_queue q l)
|--
  (store_queue q l)

noncomputable def enqueue_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (q : Int) (q_tail : Int) (q_head : Int) ,
  ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (q_tail))
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (q_head))
  ** (dllseg q_head (0 : Int) (0 : Int) q_tail l)
|--
  ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (q_tail))
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (q_head))
  ** (dllseg q_head (0 : Int) (0 : Int) q_tail l)

noncomputable def enqueue_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (q : Int) (x : Int) (q_tail : Int) (q_head : Int) (retval : Int) ,
forall (PreH1 : (q_head ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) ,
  ((&(((retval) # struct "list") ->ₛ "next")) # Ptr |-> ((0 : Int)))
  ** ((&(((retval) # struct "list") ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&(((retval) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (q_tail))
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (q_head))
  ** (dllseg q_head (0 : Int) (0 : Int) q_tail l)
|--
  “ (q_head ≠ (0 : Int)) ” &&
  “ (q_head ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (q_head))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (q_tail))
  ** (dllseg q_head (0 : Int) (0 : Int) q_tail l)
  ** ((&(((retval) # struct "list") ->ₛ "next")) # Ptr |-> ((0 : Int)))
  ** ((&(((retval) # struct "list") ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&(((retval) # struct "list") ->ₛ "data")) # Int |-> (x))

noncomputable def enqueue_which_implies_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (q : Int) ,
  (store_queue q l)
|--
  EX q_tail : Int, EX q_head : Int,
  ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (q_tail))
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (q_head))
  ** (dllseg q_head (0 : Int) (0 : Int) q_tail l)
) ∨
(
forall (l : (List Int)) (q : Int) ,
  (store_queue q l)
|--
  EX q_tail : Int, EX q_head : Int,
  ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (q_tail))
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (q_head))
  ** (dllseg q_head (0 : Int) (0 : Int) q_tail l)
)

noncomputable def enqueue_which_implies_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (q : Int) (q_head : Int) (q_tail : Int) ,
forall (PreH1 : (q_head ≠ (0 : Int))) ,
  ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (q_head))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (q_tail))
  ** (dllseg q_head (0 : Int) (0 : Int) q_tail l)
|--
  EX l0 : (List Int), EX q_tail_data : Int, EX q_tail_next : Int, EX q_tail_prev : Int,
  “ (q_tail ≠ (0 : Int)) ” &&
  “ (l = (l0 ++ (q_tail_data :: (@List.nil Int)))) ” &&
  “ (q_tail_next = (0 : Int)) ”
  &&  ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (q_tail))
  ** ((&(((q_tail) # struct "list") ->ₛ "data")) # Int |-> (q_tail_data))
  ** ((&(((q_tail) # struct "list") ->ₛ "next")) # Ptr |-> (q_tail_next))
  ** ((&(((q_tail) # struct "list") ->ₛ "prev")) # Ptr |-> (q_tail_prev))
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (q_head))
  ** (dllseg q_head q_tail (0 : Int) q_tail_prev l0)
) ∨
(
forall (l : (List Int)) (q_head : Int) (q_tail : Int) ,
forall (PreH1 : (q_head ≠ (0 : Int))) ,
  (dllseg q_head (0 : Int) (0 : Int) q_tail l)
|--
  EX l0 : (List Int), EX q_tail_data : Int, EX q_tail_prev : Int,
  “ (q_tail ≠ (0 : Int)) ” &&
  “ (l = (l0 ++ (q_tail_data :: (@List.nil Int)))) ”
  &&  ((&(((q_tail) # struct "list") ->ₛ "data")) # Int |-> (q_tail_data))
  ** ((&(((q_tail) # struct "list") ->ₛ "next")) # Ptr |-> ((0 : Int)))
  ** ((&(((q_tail) # struct "list") ->ₛ "prev")) # Ptr |-> (q_tail_prev))
  ** (dllseg q_head q_tail (0 : Int) q_tail_prev l0)
)

noncomputable def dequeue_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (l : (List Int)) (q : Int) (q_head : Int) (q_head_prev : Int) (q_tail : Int) (q_head_next : Int) ,
forall (PreH1 : (q_head_prev = (0 : Int))) ,
  ((( &( "x0" ) )) # Int |-> (x))
  ** ((( &( "p" ) )) # Ptr |-> (q_head))
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (q_head_next))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (q_tail))
  ** (dllseg q_head_next (0 : Int) q_head q_tail l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def dequeue_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (l : (List Int)) (q : Int) (q_head : Int) (q_head_prev : Int) (q_tail : Int) (q_head_next : Int) ,
forall (PreH1 : (q_head_next = (0 : Int))) (PreH2 : (q_head_prev = (0 : Int))) ,
  ((( &( "x0" ) )) # Int |-> (x))
  ** ((( &( "p" ) )) # Ptr |-> (q_head))
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (q_head_next))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (q_tail))
  ** (dllseg q_head_next (0 : Int) q_head q_tail l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def dequeue_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (l : (List Int)) (q : Int) (q_head : Int) (q_head_prev : Int) (q_tail : Int) (q_head_next : Int) (l0 : (List Int)) (q_head_data : Int) (q_head_next_2 : Int) ,
forall (PreH1 : (l = (q_head_data :: l0))) (PreH2 : (q_head_next ≠ (0 : Int))) (PreH3 : (q_head_prev = (0 : Int))) ,
  ((( &( "q" ) )) # Ptr |-> (q))
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (q_head_next))
  ** ((&(((q_head_next) # struct "list") ->ₛ "data")) # Int |-> (q_head_data))
  ** ((&(((q_head_next) # struct "list") ->ₛ "prev")) # Ptr |-> (q_head))
  ** ((( &( "p" ) )) # Ptr |-> (q_head))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (q_tail))
  ** ((&(((q_head_next) # struct "list") ->ₛ "next")) # Ptr |-> (q_head_next_2))
  ** (dllseg q_head_next_2 (0 : Int) q_head_next q_tail l0)
  ** ((( &( "x0" ) )) # Int |-> (x))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def dequeue_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x : Int) (l : (List Int)) (q : Int) (q_head : Int) (q_head_prev : Int) (q_tail : Int) (q_head_next : Int) ,
forall (PreH1 : (q_head_next = (0 : Int))) (PreH2 : (q_head_prev = (0 : Int))) ,
  ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (q_head_next))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> ((0 : Int)))
  ** (dllseg q_head_next (0 : Int) q_head q_tail l)
|--
  “ (x = x) ”
  &&  (store_queue q l)
) ∨
(
forall (l : (List Int)) (q : Int) (q_head : Int) (q_head_prev : Int) (q_tail : Int) (q_head_next : Int) ,
forall (PreH1 : (q_head_next = (0 : Int))) (PreH2 : (q_head_prev = (0 : Int))) ,
  ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (q_head_next))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> ((0 : Int)))
  ** (dllseg q_head_next (0 : Int) q_head q_tail l)
|--
  (store_queue q l)
)

noncomputable def dequeue_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (q : Int) (q_head : Int) (q_head_prev : Int) (q_tail : Int) (q_head_next : Int) ,
forall (PreH1 : (q_head_next = (0 : Int))) (PreH2 : (q_head_prev = (0 : Int))) ,
  ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (q_head_next))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> ((0 : Int)))
  ** (dllseg q_head_next (0 : Int) q_head q_tail l)
|--
  (store_queue q l)

noncomputable def dequeue_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x : Int) (l : (List Int)) (q : Int) (q_head_prev : Int) (q_tail : Int) (q_head_next : Int) (l0 : (List Int)) (q_head_data : Int) (q_head_next_2 : Int) ,
forall (PreH1 : (l = (q_head_data :: l0))) (PreH2 : (q_head_next ≠ (0 : Int))) (PreH3 : (q_head_prev = (0 : Int))) ,
  ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (q_head_next))
  ** ((&(((q_head_next) # struct "list") ->ₛ "data")) # Int |-> (q_head_data))
  ** ((&(((q_head_next) # struct "list") ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (q_tail))
  ** ((&(((q_head_next) # struct "list") ->ₛ "next")) # Ptr |-> (q_head_next_2))
  ** (dllseg q_head_next_2 (0 : Int) q_head_next q_tail l0)
|--
  “ (x = x) ”
  &&  (store_queue q l)
) ∨
(
forall (l : (List Int)) (q : Int) (q_head_prev : Int) (q_tail : Int) (q_head_next : Int) (l0 : (List Int)) (q_head_data : Int) (q_head_next_2 : Int) ,
forall (PreH1 : (q_head_data <= INT_MAX)) (PreH2 : (q_head_data >= INT_MIN)) (PreH3 : (l = (q_head_data :: l0))) (PreH4 : (q_head_next ≠ (0 : Int))) (PreH5 : (q_head_prev = (0 : Int))) ,
  ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (q_head_next))
  ** ((&(((q_head_next) # struct "list") ->ₛ "data")) # Int |-> (q_head_data))
  ** ((&(((q_head_next) # struct "list") ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (q_tail))
  ** ((&(((q_head_next) # struct "list") ->ₛ "next")) # Ptr |-> (q_head_next_2))
  ** (dllseg q_head_next_2 (0 : Int) q_head_next q_tail l0)
|--
  (store_queue q l)
)

noncomputable def dequeue_return_wit_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (q : Int) (q_head_prev : Int) (q_tail : Int) (q_head_next : Int) (l0 : (List Int)) (q_head_data : Int) (q_head_next_2 : Int) ,
forall (PreH1 : (q_head_data <= INT_MAX)) (PreH2 : (q_head_data >= INT_MIN)) (PreH3 : (l = (q_head_data :: l0))) (PreH4 : (q_head_next ≠ (0 : Int))) (PreH5 : (q_head_prev = (0 : Int))) ,
  ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (q_head_next))
  ** ((&(((q_head_next) # struct "list") ->ₛ "data")) # Int |-> (q_head_data))
  ** ((&(((q_head_next) # struct "list") ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (q_tail))
  ** ((&(((q_head_next) # struct "list") ->ₛ "next")) # Ptr |-> (q_head_next_2))
  ** (dllseg q_head_next_2 (0 : Int) q_head_next q_tail l0)
|--
  (store_queue q l)

noncomputable def dequeue_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (l : (List Int)) (q : Int) ,
  (store_queue q (x :: l))
|--
  (store_queue q (x :: l))

noncomputable def dequeue_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (l : (List Int)) (q : Int) (q_head : Int) (q_head_prev : Int) (q_tail : Int) (q_head_next : Int) ,
forall (PreH1 : (q_head_prev = (0 : Int))) ,
  ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (q_head_next))
  ** ((&(((q_head) # struct "list") ->ₛ "prev")) # Ptr |-> (q_head_prev))
  ** ((&(((q_head) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (q_tail))
  ** ((&(((q_head) # struct "list") ->ₛ "next")) # Ptr |-> (q_head_next))
  ** (dllseg q_head_next (0 : Int) q_head q_tail l)
|--
  “ (q_head_prev = (0 : Int)) ”
  &&  ((&(((q_head) # struct "list") ->ₛ "next")) # Ptr |-> (q_head_next))
  ** ((&(((q_head) # struct "list") ->ₛ "prev")) # Ptr |-> (q_head_prev))
  ** ((&(((q_head) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (q_head_next))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (q_tail))
  ** (dllseg q_head_next (0 : Int) q_head q_tail l)

noncomputable def dequeue_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (q : Int) (q_head : Int) (q_head_prev : Int) (q_tail : Int) (q_head_next : Int) ,
forall (PreH1 : (q_head_next ≠ (0 : Int))) (PreH2 : (q_head_prev = (0 : Int))) ,
  ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (q_head_next))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (q_tail))
  ** (dllseg q_head_next (0 : Int) q_head q_tail l)
|--
  “ (q_head_next ≠ (0 : Int)) ” &&
  “ (q_head_next ≠ (0 : Int)) ” &&
  “ (q_head_prev = (0 : Int)) ”
  &&  ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (q_head_next))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (q_tail))
  ** (dllseg q_head_next (0 : Int) q_head q_tail l)

noncomputable def dequeue_which_implies_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x : Int) (l : (List Int)) (q : Int) ,
  (store_queue q (x :: l))
|--
  EX q_head : Int, EX q_head_prev : Int, EX q_tail : Int, EX q_head_next : Int,
  “ (q_head_prev = (0 : Int)) ”
  &&  ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (q_head))
  ** ((&(((q_head) # struct "list") ->ₛ "prev")) # Ptr |-> (q_head_prev))
  ** ((&(((q_head) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (q_tail))
  ** ((&(((q_head) # struct "list") ->ₛ "next")) # Ptr |-> (q_head_next))
  ** (dllseg q_head_next (0 : Int) q_head q_tail l)
) ∨
(
forall (x : Int) (l : (List Int)) (q : Int) ,
  (store_queue q (x :: l))
|--
  EX q_head : Int, EX q_tail : Int, EX q_head_next : Int,
  ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (q_head))
  ** ((&(((q_head) # struct "list") ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&(((q_head) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (q_tail))
  ** ((&(((q_head) # struct "list") ->ₛ "next")) # Ptr |-> (q_head_next))
  ** (dllseg q_head_next (0 : Int) q_head q_tail l)
)

noncomputable def dequeue_which_implies_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (q : Int) (q_head : Int) (q_tail : Int) (p : Int) ,
forall (PreH1 : (q_head ≠ (0 : Int))) ,
  ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (q_head))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (q_tail))
  ** (dllseg q_head (0 : Int) p q_tail l)
|--
  EX l0 : (List Int), EX q_head_data : Int, EX q_head_next : Int,
  “ (l = (q_head_data :: l0)) ”
  &&  ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (q_head))
  ** ((&(((q_head) # struct "list") ->ₛ "data")) # Int |-> (q_head_data))
  ** ((&(((q_head) # struct "list") ->ₛ "prev")) # Ptr |-> (p))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (q_tail))
  ** ((&(((q_head) # struct "list") ->ₛ "next")) # Ptr |-> (q_head_next))
  ** (dllseg q_head_next (0 : Int) q_head q_tail l0)
) ∨
(
forall (l : (List Int)) (q_head : Int) (q_tail : Int) (p : Int) ,
forall (PreH1 : (q_head ≠ (0 : Int))) ,
  (dllseg q_head (0 : Int) p q_tail l)
|--
  EX l0 : (List Int), EX q_head_data : Int, EX q_head_next : Int,
  “ (l = (q_head_data :: l0)) ”
  &&  ((&(((q_head) # struct "list") ->ₛ "data")) # Int |-> (q_head_data))
  ** ((&(((q_head) # struct "list") ->ₛ "prev")) # Ptr |-> (p))
  ** ((&(((q_head) # struct "list") ->ₛ "next")) # Ptr |-> (q_head_next))
  ** (dllseg q_head_next (0 : Int) q_head q_tail l0)
)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_enqueue_safety_wit_1 : enqueue_safety_wit_1 (programVariables := programVariables)
  proof_of_enqueue_safety_wit_2 : enqueue_safety_wit_2 (programVariables := programVariables)
  proof_of_enqueue_safety_wit_3 : enqueue_safety_wit_3 (programVariables := programVariables)
  proof_of_enqueue_safety_wit_4 : enqueue_safety_wit_4 (programVariables := programVariables)
  proof_of_enqueue_partial_solve_wit_1 : enqueue_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_enqueue_partial_solve_wit_2 : enqueue_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_enqueue_partial_solve_wit_3 : enqueue_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_dequeue_safety_wit_1 : dequeue_safety_wit_1 (programVariables := programVariables)
  proof_of_dequeue_safety_wit_2 : dequeue_safety_wit_2 (programVariables := programVariables)
  proof_of_dequeue_safety_wit_3 : dequeue_safety_wit_3 (programVariables := programVariables)
  proof_of_dequeue_partial_solve_wit_1 : dequeue_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_dequeue_partial_solve_wit_2 : dequeue_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_dequeue_partial_solve_wit_3 : dequeue_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_enqueue_return_wit_1 : enqueue_return_wit_1 (programVariables := programVariables)
  proof_of_enqueue_return_wit_2 : enqueue_return_wit_2 (programVariables := programVariables)
  proof_of_enqueue_which_implies_wit_1 : enqueue_which_implies_wit_1 (programVariables := programVariables)
  proof_of_enqueue_which_implies_wit_2 : enqueue_which_implies_wit_2 (programVariables := programVariables)
  proof_of_dequeue_return_wit_1 : dequeue_return_wit_1 (programVariables := programVariables)
  proof_of_dequeue_return_wit_2 : dequeue_return_wit_2 (programVariables := programVariables)
  proof_of_dequeue_which_implies_wit_1 : dequeue_which_implies_wit_1 (programVariables := programVariables)
  proof_of_dequeue_which_implies_wit_2 : dequeue_which_implies_wit_2 (programVariables := programVariables)

end SimpleC.EE.QCP_demos_human.dll_queue_goal
