import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.QCP_demos_LLM.generated.dll_queue_c_program
import SimpleC.EE.QCP_demos_LLM.generated.dll_queue_c_program_spec
import SimpleC.EE.QCP_demos_LLM.generated.dll_queue_def_h_program
import SimpleC.EE.QCP_demos_LLM.dll_queue_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_LLM.generated.dll_queue_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_LLM.generated.dll_queue_c_program
open SimpleC.EE.QCP_demos_LLM.generated.dll_queue_def_h_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.QCP_demos_LLM.generated.dll_queue_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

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
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (q : Int) (x : Int) (qhead : Int) (qtail : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) ,
  ((&(((retval) # struct "list") ->ₛ "next")) # Ptr |-> ((0 : Int)))
  ** ((&(((retval) # struct "list") ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&(((retval) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** ((( &( "p" ) )) # Ptr |-> (retval))
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (dllseg qhead (0 : Int) (0 : Int) qtail l)
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (qhead))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (qtail))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def enqueue_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (q : Int) (x : Int) (qhead : Int) (qtail : Int) (retval : Int) ,
forall (PreH1 : (qhead = (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) ,
  ((&(((retval) # struct "list") ->ₛ "next")) # Ptr |-> ((0 : Int)))
  ** ((&(((retval) # struct "list") ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&(((retval) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** ((( &( "p" ) )) # Ptr |-> (retval))
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (dllseg qhead (0 : Int) (0 : Int) qtail l)
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (retval))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (retval))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def enqueue_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (q : Int) (x : Int) (qhead : Int) (qtail : Int) (retval : Int) ,
forall (PreH1 : (qhead = (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) ,
  ((&(((retval) # struct "list") ->ₛ "next")) # Ptr |-> ((0 : Int)))
  ** ((&(((retval) # struct "list") ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&(((retval) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** ((( &( "p" ) )) # Ptr |-> (retval))
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (dllseg qhead (0 : Int) (0 : Int) qtail l)
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (retval))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (retval))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def enqueue_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (q : Int) (x : Int) (l0 : (List Int)) (qtailv : Int) (qtail : Int) (qhead : Int) (qtailnext : Int) (qtailprev : Int) (p : Int) ,
forall (PreH1 : (p ≠ (0 : Int))) (PreH2 : (qtail ≠ (0 : Int))) (PreH3 : (qhead ≠ (0 : Int))) (PreH4 : (l = (l0 ++ (qtailv :: (@List.nil Int))))) (PreH5 : (qtailnext = (0 : Int))) ,
  ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (dllseg qhead qtail (0 : Int) qtailprev l0)
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (p))
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (qhead))
  ** ((&(((qtail) # struct "list") ->ₛ "next")) # Ptr |-> (p))
  ** ((&(((qtail) # struct "list") ->ₛ "prev")) # Ptr |-> (qtailprev))
  ** ((&(((qtail) # struct "list") ->ₛ "data")) # Int |-> (qtailv))
  ** ((&(((p) # struct "list") ->ₛ "next")) # Ptr |-> ((0 : Int)))
  ** ((&(((p) # struct "list") ->ₛ "prev")) # Ptr |-> (qtail))
  ** ((&(((p) # struct "list") ->ₛ "data")) # Int |-> (x))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def enqueue_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (q : Int) ,
  (store_queue q l)
|--
  EX qhead : Int, EX qtail : Int,
  (dllseg qhead (0 : Int) (0 : Int) qtail l)
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (qhead))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (qtail))
) ∨
(
forall (l : (List Int)) (q : Int) ,
  (store_queue q l)
|--
  EX qhead : Int, EX qtail : Int,
  (dllseg qhead (0 : Int) (0 : Int) qtail l)
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (qhead))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (qtail))
)

noncomputable def enqueue_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (q : Int) (x : Int) (qhead : Int) (qtail : Int) (retval : Int) ,
forall (PreH1 : (qhead ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) ,
  ((&(((retval) # struct "list") ->ₛ "next")) # Ptr |-> ((0 : Int)))
  ** ((&(((retval) # struct "list") ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&(((retval) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** (dllseg qhead (0 : Int) (0 : Int) qtail l)
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (qhead))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (qtail))
|--
  EX l0 : (List Int), EX qtailv : Int, EX qtail_2 : Int, EX qhead_2 : Int, EX qtailnext : Int, EX qtailprev : Int,
  “ (retval ≠ (0 : Int)) ” &&
  “ (qtail_2 ≠ (0 : Int)) ” &&
  “ (qhead_2 ≠ (0 : Int)) ” &&
  “ (l = (l0 ++ (qtailv :: (@List.nil Int)))) ” &&
  “ (qtailnext = (0 : Int)) ”
  &&  (dllseg qhead_2 qtail_2 (0 : Int) qtailprev l0)
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (qtail_2))
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (qhead_2))
  ** ((&(((qtail_2) # struct "list") ->ₛ "next")) # Ptr |-> (qtailnext))
  ** ((&(((qtail_2) # struct "list") ->ₛ "prev")) # Ptr |-> (qtailprev))
  ** ((&(((qtail_2) # struct "list") ->ₛ "data")) # Int |-> (qtailv))
  ** ((&(((retval) # struct "list") ->ₛ "next")) # Ptr |-> ((0 : Int)))
  ** ((&(((retval) # struct "list") ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&(((retval) # struct "list") ->ₛ "data")) # Int |-> (x))
) ∨
(
forall (l : (List Int)) (qhead : Int) (qtail : Int) (retval : Int) ,
forall (PreH1 : (qhead ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) ,
  (dllseg qhead (0 : Int) (0 : Int) qtail l)
|--
  EX l0 : (List Int), EX qtailv : Int, EX qtailprev : Int,
  “ (retval ≠ (0 : Int)) ” &&
  “ (qtail ≠ (0 : Int)) ” &&
  “ (qhead ≠ (0 : Int)) ” &&
  “ (l = (l0 ++ (qtailv :: (@List.nil Int)))) ”
  &&  (dllseg qhead qtail (0 : Int) qtailprev l0)
  ** ((&(((qtail) # struct "list") ->ₛ "next")) # Ptr |-> ((0 : Int)))
  ** ((&(((qtail) # struct "list") ->ₛ "prev")) # Ptr |-> (qtailprev))
  ** ((&(((qtail) # struct "list") ->ₛ "data")) # Int |-> (qtailv))
)

noncomputable def enqueue_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (q : Int) (x : Int) (qhead : Int) (qtail : Int) (retval : Int) ,
forall (PreH1 : (qhead = (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) ,
  ((&(((retval) # struct "list") ->ₛ "next")) # Ptr |-> ((0 : Int)))
  ** ((&(((retval) # struct "list") ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&(((retval) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** (dllseg qhead (0 : Int) (0 : Int) qtail l)
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (retval))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (retval))
|--
  (store_queue q (l ++ (x :: (@List.nil Int))))
) ∨
(
forall (l : (List Int)) (q : Int) (x : Int) (qhead : Int) (qtail : Int) (retval : Int) ,
forall (PreH1 : (x <= INT_MAX)) (PreH2 : (x >= INT_MIN)) (PreH3 : (qhead = (0 : Int))) (PreH4 : (retval ≠ (0 : Int))) ,
  ((&(((retval) # struct "list") ->ₛ "next")) # Ptr |-> ((0 : Int)))
  ** ((&(((retval) # struct "list") ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&(((retval) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** (dllseg qhead (0 : Int) (0 : Int) qtail l)
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (retval))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (retval))
|--
  (store_queue q (l ++ (x :: (@List.nil Int))))
)

noncomputable def enqueue_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (q : Int) (x : Int) (qhead : Int) (qtail : Int) (retval : Int) ,
forall (PreH1 : (x <= INT_MAX)) (PreH2 : (x >= INT_MIN)) (PreH3 : (qhead = (0 : Int))) (PreH4 : (retval ≠ (0 : Int))) ,
  ((&(((retval) # struct "list") ->ₛ "next")) # Ptr |-> ((0 : Int)))
  ** ((&(((retval) # struct "list") ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&(((retval) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** (dllseg qhead (0 : Int) (0 : Int) qtail l)
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (retval))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (retval))
|--
  (store_queue q (l ++ (x :: (@List.nil Int))))

noncomputable def enqueue_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (q : Int) (x : Int) (l0 : (List Int)) (qtailv : Int) (qtail : Int) (qhead : Int) (qtailnext : Int) (qtailprev : Int) (p : Int) ,
forall (PreH1 : (p ≠ (0 : Int))) (PreH2 : (qtail ≠ (0 : Int))) (PreH3 : (qhead ≠ (0 : Int))) (PreH4 : (l = (l0 ++ (qtailv :: (@List.nil Int))))) (PreH5 : (qtailnext = (0 : Int))) ,
  (dllseg qhead qtail (0 : Int) qtailprev l0)
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (p))
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (qhead))
  ** ((&(((qtail) # struct "list") ->ₛ "next")) # Ptr |-> (p))
  ** ((&(((qtail) # struct "list") ->ₛ "prev")) # Ptr |-> (qtailprev))
  ** ((&(((qtail) # struct "list") ->ₛ "data")) # Int |-> (qtailv))
  ** ((&(((p) # struct "list") ->ₛ "next")) # Ptr |-> ((0 : Int)))
  ** ((&(((p) # struct "list") ->ₛ "prev")) # Ptr |-> (qtail))
  ** ((&(((p) # struct "list") ->ₛ "data")) # Int |-> (x))
|--
  (store_queue q (l ++ (x :: (@List.nil Int))))
) ∨
(
forall (l : (List Int)) (q : Int) (x : Int) (l0 : (List Int)) (qtailv : Int) (qtail : Int) (qhead : Int) (qtailnext : Int) (qtailprev : Int) (p : Int) ,
forall (PreH1 : (x <= INT_MAX)) (PreH2 : (qtailv <= INT_MAX)) (PreH3 : (x >= INT_MIN)) (PreH4 : (qtailv >= INT_MIN)) (PreH5 : (p ≠ (0 : Int))) (PreH6 : (qtail ≠ (0 : Int))) (PreH7 : (qhead ≠ (0 : Int))) (PreH8 : (l = (l0 ++ (qtailv :: (@List.nil Int))))) (PreH9 : (qtailnext = (0 : Int))) ,
  (dllseg qhead qtail (0 : Int) qtailprev l0)
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (p))
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (qhead))
  ** ((&(((qtail) # struct "list") ->ₛ "next")) # Ptr |-> (p))
  ** ((&(((qtail) # struct "list") ->ₛ "prev")) # Ptr |-> (qtailprev))
  ** ((&(((qtail) # struct "list") ->ₛ "data")) # Int |-> (qtailv))
  ** ((&(((p) # struct "list") ->ₛ "next")) # Ptr |-> ((0 : Int)))
  ** ((&(((p) # struct "list") ->ₛ "prev")) # Ptr |-> (qtail))
  ** ((&(((p) # struct "list") ->ₛ "data")) # Int |-> (x))
|--
  (store_queue q (l ++ (x :: (@List.nil Int))))
)

noncomputable def enqueue_return_wit_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (q : Int) (x : Int) (l0 : (List Int)) (qtailv : Int) (qtail : Int) (qhead : Int) (qtailnext : Int) (qtailprev : Int) (p : Int) ,
forall (PreH1 : (x <= INT_MAX)) (PreH2 : (qtailv <= INT_MAX)) (PreH3 : (x >= INT_MIN)) (PreH4 : (qtailv >= INT_MIN)) (PreH5 : (p ≠ (0 : Int))) (PreH6 : (qtail ≠ (0 : Int))) (PreH7 : (qhead ≠ (0 : Int))) (PreH8 : (l = (l0 ++ (qtailv :: (@List.nil Int))))) (PreH9 : (qtailnext = (0 : Int))) ,
  (dllseg qhead qtail (0 : Int) qtailprev l0)
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (p))
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (qhead))
  ** ((&(((qtail) # struct "list") ->ₛ "next")) # Ptr |-> (p))
  ** ((&(((qtail) # struct "list") ->ₛ "prev")) # Ptr |-> (qtailprev))
  ** ((&(((qtail) # struct "list") ->ₛ "data")) # Int |-> (qtailv))
  ** ((&(((p) # struct "list") ->ₛ "next")) # Ptr |-> ((0 : Int)))
  ** ((&(((p) # struct "list") ->ₛ "prev")) # Ptr |-> (qtail))
  ** ((&(((p) # struct "list") ->ₛ "data")) # Int |-> (x))
|--
  (store_queue q (l ++ (x :: (@List.nil Int))))

noncomputable def enqueue_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (q : Int) (qhead : Int) (qtail : Int) ,
  (dllseg qhead (0 : Int) (0 : Int) qtail l)
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (qhead))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (qtail))
|--
  (dllseg qhead (0 : Int) (0 : Int) qtail l)
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (qhead))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (qtail))

noncomputable def dequeue_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (l : (List Int)) (q : Int) (qhead : Int) (qtail : Int) (qheadnext : Int) ,
forall (PreH1 : (qhead ≠ (0 : Int))) ,
  ((( &( "x0" ) )) # Int |-> (x))
  ** ((( &( "p" ) )) # Ptr |-> (qhead))
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** (dllseg qheadnext (0 : Int) qhead qtail l)
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (qheadnext))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (qtail))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def dequeue_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (l : (List Int)) (q : Int) (qhead : Int) (qtail : Int) (qheadnext : Int) ,
forall (PreH1 : (qheadnext = (0 : Int))) (PreH2 : (qhead ≠ (0 : Int))) ,
  ((( &( "x0" ) )) # Int |-> (x))
  ** ((( &( "p" ) )) # Ptr |-> (qhead))
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** (dllseg qheadnext (0 : Int) qhead qtail l)
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (qheadnext))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (qtail))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def dequeue_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (l : (List Int)) (q : Int) (qhead : Int) (qtail : Int) (headv : Int) (qheadnext : Int) (l0 : (List Int)) (p : Int) ,
forall (PreH1 : (qhead ≠ (0 : Int))) (PreH2 : (l = (headv :: l0))) ,
  ((( &( "q" ) )) # Ptr |-> (q))
  ** ((( &( "x0" ) )) # Int |-> (x))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((&(((qhead) # struct "list") ->ₛ "prev")) # Ptr |-> (p))
  ** ((&(((qhead) # struct "list") ->ₛ "data")) # Int |-> (headv))
  ** ((&(((qhead) # struct "list") ->ₛ "next")) # Ptr |-> (qheadnext))
  ** (dllseg qheadnext (0 : Int) qhead qtail l0)
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (qhead))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (qtail))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def dequeue_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x : Int) (l : (List Int)) (q : Int) ,
  (store_queue q (x :: l))
|--
  EX qhead : Int, EX qtail : Int, EX qheadnext : Int,
  “ (qhead ≠ (0 : Int)) ”
  &&  ((&(((qhead) # struct "list") ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&(((qhead) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** ((&(((qhead) # struct "list") ->ₛ "next")) # Ptr |-> (qheadnext))
  ** (dllseg qheadnext (0 : Int) qhead qtail l)
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (qhead))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (qtail))
) ∨
(
forall (x : Int) (l : (List Int)) (q : Int) ,
  (store_queue q (x :: l))
|--
  EX qhead : Int, EX qtail : Int, EX qheadnext : Int,
  “ (qhead ≠ (0 : Int)) ”
  &&  ((&(((qhead) # struct "list") ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&(((qhead) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** ((&(((qhead) # struct "list") ->ₛ "next")) # Ptr |-> (qheadnext))
  ** (dllseg qheadnext (0 : Int) qhead qtail l)
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (qhead))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (qtail))
)

noncomputable def dequeue_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (q : Int) (qhead : Int) (qtail : Int) (qheadnext : Int) ,
forall (PreH1 : (qheadnext ≠ (0 : Int))) (PreH2 : (qhead ≠ (0 : Int))) ,
  (dllseg qheadnext (0 : Int) qhead qtail l)
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (qheadnext))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (qtail))
|--
  EX qhead_2 : Int, EX qtail_2 : Int, EX headv : Int, EX qheadnext_2 : Int, EX l0 : (List Int),
  “ (qhead_2 ≠ (0 : Int)) ” &&
  “ (l = (headv :: l0)) ”
  &&  ((&(((qhead_2) # struct "list") ->ₛ "prev")) # Ptr |-> (qhead))
  ** ((&(((qhead_2) # struct "list") ->ₛ "data")) # Int |-> (headv))
  ** ((&(((qhead_2) # struct "list") ->ₛ "next")) # Ptr |-> (qheadnext_2))
  ** (dllseg qheadnext_2 (0 : Int) qhead_2 qtail_2 l0)
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (qhead_2))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (qtail_2))
) ∨
(
forall (l : (List Int)) (qhead : Int) (qtail : Int) (qheadnext : Int) ,
forall (PreH1 : (qheadnext ≠ (0 : Int))) (PreH2 : (qhead ≠ (0 : Int))) ,
  (dllseg qheadnext (0 : Int) qhead qtail l)
|--
  EX headv : Int, EX qheadnext_2 : Int, EX l0 : (List Int),
  “ (qheadnext ≠ (0 : Int)) ” &&
  “ (l = (headv :: l0)) ”
  &&  ((&(((qheadnext) # struct "list") ->ₛ "prev")) # Ptr |-> (qhead))
  ** ((&(((qheadnext) # struct "list") ->ₛ "data")) # Int |-> (headv))
  ** ((&(((qheadnext) # struct "list") ->ₛ "next")) # Ptr |-> (qheadnext_2))
  ** (dllseg qheadnext_2 (0 : Int) qheadnext qtail l0)
)

noncomputable def dequeue_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x : Int) (l : (List Int)) (q : Int) (qhead : Int) (qtail : Int) (qheadnext : Int) ,
forall (PreH1 : (qheadnext = (0 : Int))) (PreH2 : (qhead ≠ (0 : Int))) ,
  (dllseg qheadnext (0 : Int) qhead qtail l)
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (qheadnext))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> ((0 : Int)))
|--
  “ (x = x) ”
  &&  (store_queue q l)
) ∨
(
forall (l : (List Int)) (q : Int) (qhead : Int) (qtail : Int) (qheadnext : Int) ,
forall (PreH1 : (qheadnext = (0 : Int))) (PreH2 : (qhead ≠ (0 : Int))) ,
  (dllseg qheadnext (0 : Int) qhead qtail l)
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (qheadnext))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> ((0 : Int)))
|--
  (store_queue q l)
)

noncomputable def dequeue_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (q : Int) (qhead : Int) (qtail : Int) (qheadnext : Int) ,
forall (PreH1 : (qheadnext = (0 : Int))) (PreH2 : (qhead ≠ (0 : Int))) ,
  (dllseg qheadnext (0 : Int) qhead qtail l)
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (qheadnext))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> ((0 : Int)))
|--
  (store_queue q l)

noncomputable def dequeue_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x : Int) (l : (List Int)) (q : Int) (qhead : Int) (qtail : Int) (headv : Int) (qheadnext : Int) (l0 : (List Int)) ,
forall (PreH1 : (qhead ≠ (0 : Int))) (PreH2 : (l = (headv :: l0))) ,
  ((&(((qhead) # struct "list") ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&(((qhead) # struct "list") ->ₛ "data")) # Int |-> (headv))
  ** ((&(((qhead) # struct "list") ->ₛ "next")) # Ptr |-> (qheadnext))
  ** (dllseg qheadnext (0 : Int) qhead qtail l0)
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (qhead))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (qtail))
|--
  “ (x = x) ”
  &&  (store_queue q l)
) ∨
(
forall (l : (List Int)) (q : Int) (qhead : Int) (qtail : Int) (headv : Int) (qheadnext : Int) (l0 : (List Int)) ,
forall (PreH1 : (headv <= INT_MAX)) (PreH2 : (headv >= INT_MIN)) (PreH3 : (qhead ≠ (0 : Int))) (PreH4 : (l = (headv :: l0))) ,
  ((&(((qhead) # struct "list") ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&(((qhead) # struct "list") ->ₛ "data")) # Int |-> (headv))
  ** ((&(((qhead) # struct "list") ->ₛ "next")) # Ptr |-> (qheadnext))
  ** (dllseg qheadnext (0 : Int) qhead qtail l0)
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (qhead))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (qtail))
|--
  (store_queue q l)
)

noncomputable def dequeue_return_wit_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (q : Int) (qhead : Int) (qtail : Int) (headv : Int) (qheadnext : Int) (l0 : (List Int)) ,
forall (PreH1 : (headv <= INT_MAX)) (PreH2 : (headv >= INT_MIN)) (PreH3 : (qhead ≠ (0 : Int))) (PreH4 : (l = (headv :: l0))) ,
  ((&(((qhead) # struct "list") ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&(((qhead) # struct "list") ->ₛ "data")) # Int |-> (headv))
  ** ((&(((qhead) # struct "list") ->ₛ "next")) # Ptr |-> (qheadnext))
  ** (dllseg qheadnext (0 : Int) qhead qtail l0)
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (qhead))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (qtail))
|--
  (store_queue q l)

noncomputable def dequeue_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.dll_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (l : (List Int)) (q : Int) (qhead : Int) (qtail : Int) (qheadnext : Int) ,
forall (PreH1 : (qhead ≠ (0 : Int))) ,
  ((&(((qhead) # struct "list") ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&(((qhead) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** ((&(((qhead) # struct "list") ->ₛ "next")) # Ptr |-> (qheadnext))
  ** (dllseg qheadnext (0 : Int) qhead qtail l)
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (qheadnext))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (qtail))
|--
  “ (qhead ≠ (0 : Int)) ”
  &&  ((&(((qhead) # struct "list") ->ₛ "next")) # Ptr |-> (qheadnext))
  ** ((&(((qhead) # struct "list") ->ₛ "prev")) # Ptr |-> ((0 : Int)))
  ** ((&(((qhead) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** (dllseg qheadnext (0 : Int) qhead qtail l)
  ** ((&(((q) # struct "queue") ->ₛ "head")) # Ptr |-> (qheadnext))
  ** ((&(((q) # struct "queue") ->ₛ "tail")) # Ptr |-> (qtail))


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_enqueue_safety_wit_1 : enqueue_safety_wit_1 (programVariables := programVariables)
  proof_of_enqueue_safety_wit_2 : enqueue_safety_wit_2 (programVariables := programVariables)
  proof_of_enqueue_safety_wit_3 : enqueue_safety_wit_3 (programVariables := programVariables)
  proof_of_enqueue_safety_wit_4 : enqueue_safety_wit_4 (programVariables := programVariables)
  proof_of_enqueue_partial_solve_wit_1 : enqueue_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_dequeue_safety_wit_1 : dequeue_safety_wit_1 (programVariables := programVariables)
  proof_of_dequeue_safety_wit_2 : dequeue_safety_wit_2 (programVariables := programVariables)
  proof_of_dequeue_safety_wit_3 : dequeue_safety_wit_3 (programVariables := programVariables)
  proof_of_dequeue_partial_solve_wit_1 : dequeue_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_enqueue_entail_wit_1 : enqueue_entail_wit_1 (programVariables := programVariables)
  proof_of_enqueue_entail_wit_2 : enqueue_entail_wit_2 (programVariables := programVariables)
  proof_of_enqueue_return_wit_1 : enqueue_return_wit_1 (programVariables := programVariables)
  proof_of_enqueue_return_wit_2 : enqueue_return_wit_2 (programVariables := programVariables)
  proof_of_dequeue_entail_wit_1 : dequeue_entail_wit_1 (programVariables := programVariables)
  proof_of_dequeue_entail_wit_2 : dequeue_entail_wit_2 (programVariables := programVariables)
  proof_of_dequeue_return_wit_1 : dequeue_return_wit_1 (programVariables := programVariables)
  proof_of_dequeue_return_wit_2 : dequeue_return_wit_2 (programVariables := programVariables)

end SimpleC.EE.QCP_demos_LLM.generated.dll_queue_goal
