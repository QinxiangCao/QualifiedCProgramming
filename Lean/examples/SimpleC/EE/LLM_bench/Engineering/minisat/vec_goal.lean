import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program
import SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program_spec
import SimpleC.EE.LLM_bench.Engineering.minisat.vec_h_program
import SimpleC.EE.LLM_bench.Engineering.minisat.vec_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Engineering.minisat.vec_goal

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

local instance vec_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def veci_new_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (v : Int) ,
forall (PreH1 : (v ≠ (0 : Int))) ,
  ((( &( "v" ) )) # Ptr |-> (v))
  ** ((&(((v) # struct "veci_t") ->ₛ "size")) # Int |->_)
  ** ((&(((v) # struct "veci_t") ->ₛ "cap")) # Int |->_)
  ** ((&(((v) # struct "veci_t") ->ₛ "ptr")) # Ptr |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def veci_new_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (v : Int) ,
forall (PreH1 : (v ≠ (0 : Int))) ,
  ((( &( "v" ) )) # Ptr |-> (v))
  ** ((&(((v) # struct "veci_t") ->ₛ "size")) # Int |-> ((0 : Int)))
  ** ((&(((v) # struct "veci_t") ->ₛ "cap")) # Int |->_)
  ** ((&(((v) # struct "veci_t") ->ₛ "ptr")) # Ptr |->_)
|--
  “ (4 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 4) ”

noncomputable def veci_new_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (v : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (vec_alloc_ok sizeof(INT) 4)) (PreH3 : (v ≠ (0 : Int))) ,
  (intArray.undef_full retval 4)
  ** ((&(((v) # struct "veci_t") ->ₛ "size")) # Int |-> ((0 : Int)))
  ** ((&(((v) # struct "veci_t") ->ₛ "cap")) # Int |-> (4))
  ** ((&(((v) # struct "veci_t") ->ₛ "ptr")) # Ptr |-> (retval))
|--
  EX buf : Int,
  (veci_raw v buf 4 (@List.nil Int))
) ∨
(
forall (v : Int) (retval : Int) ,
forall (PreH1 : (4 <= INT_MAX)) (PreH2 : ((0 : Int) <= INT_MAX)) (PreH3 : (4 >= INT_MIN)) (PreH4 : ((0 : Int) >= INT_MIN)) (PreH5 : (retval ≠ (0 : Int))) (PreH6 : (vec_alloc_ok sizeof(INT) 4)) (PreH7 : (v ≠ (0 : Int))) ,
  (intArray.undef_full retval 4)
  ** ((&(((v) # struct "veci_t") ->ₛ "size")) # Int |-> ((0 : Int)))
  ** ((&(((v) # struct "veci_t") ->ₛ "cap")) # Int |-> (4))
  ** ((&(((v) # struct "veci_t") ->ₛ "ptr")) # Ptr |-> (retval))
|--
  EX buf : Int,
  (veci_raw v buf 4 (@List.nil Int))
)

noncomputable def veci_new_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (v : Int) ,
  (veci_shell v)
|--
  (veci_shell v)

noncomputable def veci_new_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (v : Int) ,
forall (PreH1 : (v ≠ (0 : Int))) ,
  ((&(((v) # struct "veci_t") ->ₛ "size")) # Int |-> ((0 : Int)))
  ** ((&(((v) # struct "veci_t") ->ₛ "cap")) # Int |-> (4))
  ** ((&(((v) # struct "veci_t") ->ₛ "ptr")) # Ptr |->_)
|--
  “ ((0 : Int) <= 4) ” &&
  “ ((4 * sizeof(INT)) <= UINT_MAX) ” &&
  “ ((sizeof(INT) * 4) = (4 * sizeof(INT))) ” &&
  “ (v ≠ (0 : Int)) ”
  &&  ((&(((v) # struct "veci_t") ->ₛ "size")) # Int |-> ((0 : Int)))
  ** ((&(((v) # struct "veci_t") ->ₛ "cap")) # Int |-> (4))
  ** ((&(((v) # struct "veci_t") ->ₛ "ptr")) # Ptr |->_)

noncomputable def veci_new_which_implies_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (v : Int) ,
  (veci_shell v)
|--
  “ (v ≠ (0 : Int)) ”
  &&  ((&(((v) # struct "veci_t") ->ₛ "size")) # Int |->_)
  ** ((&(((v) # struct "veci_t") ->ₛ "cap")) # Int |->_)
  ** ((&(((v) # struct "veci_t") ->ₛ "ptr")) # Ptr |->_)
) ∨
(
forall (v : Int) ,
  (veci_shell v)
|--
  EX x : Int, EX x_2 : Int, EX x_3 : Int,
  “ (v ≠ (0 : Int)) ”
  &&  ((&(((v) # struct "veci_t") ->ₛ "ptr")) # Ptr |-> (x_3))
  ** ((&(((v) # struct "veci_t") ->ₛ "cap")) # Int |-> (x_2))
  ** ((&(((v) # struct "veci_t") ->ₛ "size")) # Int |-> (x))
)

noncomputable def veci_delete_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (v : Int) (buf : Int) (cap : Int) ,
forall (PreH1 : (v ≠ (0 : Int))) (PreH2 : (buf ≠ (0 : Int))) (PreH3 : ((0 : Int) <= ((@Zlength Int) (xs)))) (PreH4 : (((@Zlength Int) (xs)) <= cap)) (PreH5 : (4 <= cap)) (PreH6 : (cap <= INT_MAX)) (PreH7 : (vec_alloc_ok sizeof(INT) cap)) ,
  ((&(((v) # struct "veci_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "veci_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "veci_t") ->ₛ "ptr")) # Ptr |-> (buf))
|--
  (veci_shell v)
) ∨
(
forall (xs : (List Int)) (v : Int) (buf : Int) (cap : Int) ,
forall (PreH1 : (cap <= INT_MAX)) (PreH2 : (((@Zlength Int) (xs)) <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (((@Zlength Int) (xs)) >= INT_MIN)) (PreH5 : (v ≠ (0 : Int))) (PreH6 : (buf ≠ (0 : Int))) (PreH7 : ((0 : Int) <= ((@Zlength Int) (xs)))) (PreH8 : (((@Zlength Int) (xs)) <= cap)) (PreH9 : (4 <= cap)) (PreH10 : (cap <= INT_MAX)) (PreH11 : (vec_alloc_ok sizeof(INT) cap)) ,
  ((&(((v) # struct "veci_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "veci_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "veci_t") ->ₛ "ptr")) # Ptr |-> (buf))
|--
  (veci_shell v)
)

noncomputable def veci_delete_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (v : Int) (buf : Int) (cap : Int) ,
forall (PreH1 : (cap <= INT_MAX)) (PreH2 : (((@Zlength Int) (xs)) <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (((@Zlength Int) (xs)) >= INT_MIN)) (PreH5 : (v ≠ (0 : Int))) (PreH6 : (buf ≠ (0 : Int))) (PreH7 : ((0 : Int) <= ((@Zlength Int) (xs)))) (PreH8 : (((@Zlength Int) (xs)) <= cap)) (PreH9 : (4 <= cap)) (PreH10 : (cap <= INT_MAX)) (PreH11 : (vec_alloc_ok sizeof(INT) cap)) ,
  ((&(((v) # struct "veci_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "veci_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "veci_t") ->ₛ "ptr")) # Ptr |-> (buf))
|--
  (veci_shell v)

noncomputable def veci_delete_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (v : Int) ,
  (store_veci v xs)
|--
  (store_veci v xs)

noncomputable def veci_delete_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (v : Int) (buf : Int) (cap : Int) ,
forall (PreH1 : (v ≠ (0 : Int))) (PreH2 : (buf ≠ (0 : Int))) (PreH3 : ((0 : Int) <= ((@Zlength Int) (xs)))) (PreH4 : (((@Zlength Int) (xs)) <= cap)) (PreH5 : (4 <= cap)) (PreH6 : (cap <= INT_MAX)) (PreH7 : (vec_alloc_ok sizeof(INT) cap)) ,
  ((&(((v) # struct "veci_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "veci_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "veci_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (intArray.full buf ((@Zlength Int) (xs)) xs)
  ** (intArray.undef_seg buf ((@Zlength Int) (xs)) cap)
|--
  “ ((0 : Int) <= ((@Zlength Int) (xs))) ” &&
  “ (((@Zlength Int) (xs)) <= cap) ” &&
  “ (v ≠ (0 : Int)) ” &&
  “ (buf ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (xs))) ” &&
  “ (((@Zlength Int) (xs)) <= cap) ” &&
  “ (4 <= cap) ” &&
  “ (cap <= INT_MAX) ” &&
  “ (vec_alloc_ok sizeof(INT) cap) ”
  &&  (intArray.full buf ((@Zlength Int) (xs)) xs)
  ** (intArray.undef_seg buf ((@Zlength Int) (xs)) cap)
  ** ((&(((v) # struct "veci_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "veci_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "veci_t") ->ₛ "ptr")) # Ptr |-> (buf))

noncomputable def veci_delete_which_implies_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (v : Int) ,
  (store_veci v xs)
|--
  EX buf : Int, EX cap : Int,
  “ (v ≠ (0 : Int)) ” &&
  “ (buf ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (xs))) ” &&
  “ (((@Zlength Int) (xs)) <= cap) ” &&
  “ (4 <= cap) ” &&
  “ (cap <= INT_MAX) ” &&
  “ (vec_alloc_ok sizeof(INT) cap) ”
  &&  ((&(((v) # struct "veci_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "veci_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "veci_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (intArray.full buf ((@Zlength Int) (xs)) xs)
  ** (intArray.undef_seg buf ((@Zlength Int) (xs)) cap)
) ∨
(
forall (xs : (List Int)) (v : Int) ,
  (store_veci v xs)
|--
  EX buf : Int, EX cap : Int,
  “ (v ≠ (0 : Int)) ” &&
  “ (buf ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (xs))) ” &&
  “ (((@Zlength Int) (xs)) <= cap) ” &&
  “ (4 <= cap) ” &&
  “ (cap <= INT_MAX) ” &&
  “ (vec_alloc_ok sizeof(INT) cap) ”
  &&  ((&(((v) # struct "veci_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "veci_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "veci_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (intArray.full buf ((@Zlength Int) (xs)) xs)
  ** (intArray.undef_seg buf ((@Zlength Int) (xs)) cap)
)

noncomputable def veci_begin_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (v : Int) (buf : Int) (cap : Int) ,
forall (PreH1 : (v ≠ (0 : Int))) (PreH2 : (buf ≠ (0 : Int))) (PreH3 : ((0 : Int) <= ((@Zlength Int) (xs)))) (PreH4 : (((@Zlength Int) (xs)) <= cap)) (PreH5 : (4 <= cap)) (PreH6 : (cap <= INT_MAX)) (PreH7 : (vec_alloc_ok sizeof(INT) cap)) ,
  ((&(((v) # struct "veci_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "veci_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "veci_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (intArray.full buf ((@Zlength Int) (xs)) xs)
  ** (intArray.undef_seg buf ((@Zlength Int) (xs)) cap)
|--
  EX cap_2 : Int,
  (veci_raw v buf cap_2 xs)
) ∨
(
forall (xs : (List Int)) (v : Int) (buf : Int) (cap : Int) ,
forall (PreH1 : (cap <= INT_MAX)) (PreH2 : (((@Zlength Int) (xs)) <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (((@Zlength Int) (xs)) >= INT_MIN)) (PreH5 : (v ≠ (0 : Int))) (PreH6 : (buf ≠ (0 : Int))) (PreH7 : ((0 : Int) <= ((@Zlength Int) (xs)))) (PreH8 : (((@Zlength Int) (xs)) <= cap)) (PreH9 : (4 <= cap)) (PreH10 : (cap <= INT_MAX)) (PreH11 : (vec_alloc_ok sizeof(INT) cap)) ,
  ((&(((v) # struct "veci_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "veci_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "veci_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (intArray.full buf ((@Zlength Int) (xs)) xs)
  ** (intArray.undef_seg buf ((@Zlength Int) (xs)) cap)
|--
  EX cap_2 : Int,
  (veci_raw v buf cap_2 xs)
)

noncomputable def veci_begin_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (v : Int) ,
  (store_veci v xs)
|--
  (store_veci v xs)

noncomputable def veci_begin_which_implies_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (v : Int) ,
  (store_veci v xs)
|--
  EX buf : Int, EX cap : Int,
  “ (v ≠ (0 : Int)) ” &&
  “ (buf ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (xs))) ” &&
  “ (((@Zlength Int) (xs)) <= cap) ” &&
  “ (4 <= cap) ” &&
  “ (cap <= INT_MAX) ” &&
  “ (vec_alloc_ok sizeof(INT) cap) ”
  &&  ((&(((v) # struct "veci_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "veci_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "veci_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (intArray.full buf ((@Zlength Int) (xs)) xs)
  ** (intArray.undef_seg buf ((@Zlength Int) (xs)) cap)
) ∨
(
forall (xs : (List Int)) (v : Int) ,
  (store_veci v xs)
|--
  EX buf : Int, EX cap : Int,
  “ (v ≠ (0 : Int)) ” &&
  “ (buf ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (xs))) ” &&
  “ (((@Zlength Int) (xs)) <= cap) ” &&
  “ (4 <= cap) ” &&
  “ (cap <= INT_MAX) ” &&
  “ (vec_alloc_ok sizeof(INT) cap) ”
  &&  ((&(((v) # struct "veci_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "veci_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "veci_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (intArray.full buf ((@Zlength Int) (xs)) xs)
  ** (intArray.undef_seg buf ((@Zlength Int) (xs)) cap)
)

noncomputable def veci_size_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (v : Int) (buf : Int) (cap : Int) ,
forall (PreH1 : (v ≠ (0 : Int))) (PreH2 : (buf ≠ (0 : Int))) (PreH3 : ((0 : Int) <= ((@Zlength Int) (xs)))) (PreH4 : (((@Zlength Int) (xs)) <= cap)) (PreH5 : (4 <= cap)) (PreH6 : (cap <= INT_MAX)) (PreH7 : (vec_alloc_ok sizeof(INT) cap)) ,
  ((&(((v) # struct "veci_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "veci_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "veci_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (intArray.full buf ((@Zlength Int) (xs)) xs)
  ** (intArray.undef_seg buf ((@Zlength Int) (xs)) cap)
|--
  “ (((@Zlength Int) (xs)) = ((@Zlength Int) (xs))) ”
  &&  (store_veci v xs)
) ∨
(
forall (xs : (List Int)) (v : Int) (buf : Int) (cap : Int) ,
forall (PreH1 : (cap <= INT_MAX)) (PreH2 : (((@Zlength Int) (xs)) <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (((@Zlength Int) (xs)) >= INT_MIN)) (PreH5 : (v ≠ (0 : Int))) (PreH6 : (buf ≠ (0 : Int))) (PreH7 : ((0 : Int) <= ((@Zlength Int) (xs)))) (PreH8 : (((@Zlength Int) (xs)) <= cap)) (PreH9 : (4 <= cap)) (PreH10 : (cap <= INT_MAX)) (PreH11 : (vec_alloc_ok sizeof(INT) cap)) ,
  ((&(((v) # struct "veci_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "veci_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "veci_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (intArray.full buf ((@Zlength Int) (xs)) xs)
  ** (intArray.undef_seg buf ((@Zlength Int) (xs)) cap)
|--
  (store_veci v xs)
)

noncomputable def veci_size_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (v : Int) (buf : Int) (cap : Int) ,
forall (PreH1 : (cap <= INT_MAX)) (PreH2 : (((@Zlength Int) (xs)) <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (((@Zlength Int) (xs)) >= INT_MIN)) (PreH5 : (v ≠ (0 : Int))) (PreH6 : (buf ≠ (0 : Int))) (PreH7 : ((0 : Int) <= ((@Zlength Int) (xs)))) (PreH8 : (((@Zlength Int) (xs)) <= cap)) (PreH9 : (4 <= cap)) (PreH10 : (cap <= INT_MAX)) (PreH11 : (vec_alloc_ok sizeof(INT) cap)) ,
  ((&(((v) # struct "veci_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "veci_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "veci_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (intArray.full buf ((@Zlength Int) (xs)) xs)
  ** (intArray.undef_seg buf ((@Zlength Int) (xs)) cap)
|--
  (store_veci v xs)

noncomputable def veci_size_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (v : Int) ,
  (store_veci v xs)
|--
  (store_veci v xs)

noncomputable def veci_size_which_implies_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (v : Int) ,
  (store_veci v xs)
|--
  EX buf : Int, EX cap : Int,
  “ (v ≠ (0 : Int)) ” &&
  “ (buf ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (xs))) ” &&
  “ (((@Zlength Int) (xs)) <= cap) ” &&
  “ (4 <= cap) ” &&
  “ (cap <= INT_MAX) ” &&
  “ (vec_alloc_ok sizeof(INT) cap) ”
  &&  ((&(((v) # struct "veci_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "veci_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "veci_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (intArray.full buf ((@Zlength Int) (xs)) xs)
  ** (intArray.undef_seg buf ((@Zlength Int) (xs)) cap)
) ∨
(
forall (xs : (List Int)) (v : Int) ,
  (store_veci v xs)
|--
  EX buf : Int, EX cap : Int,
  “ (v ≠ (0 : Int)) ” &&
  “ (buf ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (xs))) ” &&
  “ (((@Zlength Int) (xs)) <= cap) ” &&
  “ (4 <= cap) ” &&
  “ (cap <= INT_MAX) ” &&
  “ (vec_alloc_ok sizeof(INT) cap) ”
  &&  ((&(((v) # struct "veci_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "veci_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "veci_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (intArray.full buf ((@Zlength Int) (xs)) xs)
  ** (intArray.undef_seg buf ((@Zlength Int) (xs)) cap)
)

noncomputable def veci_resize_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) (k : Int) ,
forall (PreH1 : (v ≠ (0 : Int))) (PreH2 : (buf ≠ (0 : Int))) (PreH3 : ((0 : Int) <= ((@Zlength Int) (xs)))) (PreH4 : (((@Zlength Int) (xs)) <= cap)) (PreH5 : (4 <= cap)) (PreH6 : (cap <= INT_MAX)) (PreH7 : (vec_alloc_ok sizeof(INT) cap)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= ((@Zlength Int) (xs)))) ,
  ((&(((v) # struct "veci_t") ->ₛ "size")) # Int |-> (k))
  ** ((&(((v) # struct "veci_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "veci_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (intArray.full buf ((@Zlength Int) (xs)) xs)
  ** (intArray.undef_seg buf ((@Zlength Int) (xs)) cap)
|--
  (veci_raw v buf cap ((@sublist Int) ((0 : Int)) (k) (xs)))
) ∨
(
forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) (k : Int) ,
forall (PreH1 : (cap <= INT_MAX)) (PreH2 : (k <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (k >= INT_MIN)) (PreH5 : (v ≠ (0 : Int))) (PreH6 : (buf ≠ (0 : Int))) (PreH7 : ((0 : Int) <= ((@Zlength Int) (xs)))) (PreH8 : (((@Zlength Int) (xs)) <= cap)) (PreH9 : (4 <= cap)) (PreH10 : (cap <= INT_MAX)) (PreH11 : (vec_alloc_ok sizeof(INT) cap)) (PreH12 : ((0 : Int) <= k)) (PreH13 : (k <= ((@Zlength Int) (xs)))) ,
  ((&(((v) # struct "veci_t") ->ₛ "size")) # Int |-> (k))
  ** ((&(((v) # struct "veci_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "veci_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (intArray.full buf ((@Zlength Int) (xs)) xs)
  ** (intArray.undef_seg buf ((@Zlength Int) (xs)) cap)
|--
  (veci_raw v buf cap ((@sublist Int) ((0 : Int)) (k) (xs)))
)

noncomputable def veci_resize_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) (k : Int) ,
forall (PreH1 : (cap <= INT_MAX)) (PreH2 : (k <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (k >= INT_MIN)) (PreH5 : (v ≠ (0 : Int))) (PreH6 : (buf ≠ (0 : Int))) (PreH7 : ((0 : Int) <= ((@Zlength Int) (xs)))) (PreH8 : (((@Zlength Int) (xs)) <= cap)) (PreH9 : (4 <= cap)) (PreH10 : (cap <= INT_MAX)) (PreH11 : (vec_alloc_ok sizeof(INT) cap)) (PreH12 : ((0 : Int) <= k)) (PreH13 : (k <= ((@Zlength Int) (xs)))) ,
  ((&(((v) # struct "veci_t") ->ₛ "size")) # Int |-> (k))
  ** ((&(((v) # struct "veci_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "veci_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (intArray.full buf ((@Zlength Int) (xs)) xs)
  ** (intArray.undef_seg buf ((@Zlength Int) (xs)) cap)
|--
  (veci_raw v buf cap ((@sublist Int) ((0 : Int)) (k) (xs)))

noncomputable def veci_resize_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) (k : Int) ,
forall (PreH1 : ((0 : Int) <= k)) (PreH2 : (k <= ((@Zlength Int) (xs)))) ,
  (veci_raw v buf cap xs)
|--
  “ ((0 : Int) <= k) ” &&
  “ (k <= ((@Zlength Int) (xs))) ”
  &&  (veci_raw v buf cap xs)

noncomputable def veci_resize_which_implies_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) ,
  (veci_raw v buf cap xs)
|--
  “ (v ≠ (0 : Int)) ” &&
  “ (buf ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (xs))) ” &&
  “ (((@Zlength Int) (xs)) <= cap) ” &&
  “ (4 <= cap) ” &&
  “ (cap <= INT_MAX) ” &&
  “ (vec_alloc_ok sizeof(INT) cap) ”
  &&  ((&(((v) # struct "veci_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "veci_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "veci_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (intArray.full buf ((@Zlength Int) (xs)) xs)
  ** (intArray.undef_seg buf ((@Zlength Int) (xs)) cap)
) ∨
(
forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) ,
  (veci_raw v buf cap xs)
|--
  “ (vec_alloc_ok sizeof(INT) cap) ” &&
  “ (cap <= INT_MAX) ” &&
  “ (4 <= cap) ” &&
  “ (((@Zlength Int) (xs)) <= cap) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (xs))) ” &&
  “ (buf ≠ (0 : Int)) ” &&
  “ (v ≠ (0 : Int)) ”
  &&  ((&(((v) # struct "veci_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "veci_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "veci_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (intArray.full buf ((@Zlength Int) (xs)) xs)
  ** (intArray.undef_seg buf ((@Zlength Int) (xs)) cap)
)

noncomputable def veci_resize_which_implies_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) ,
  (veci_raw v buf cap xs)
|--
  “ (vec_alloc_ok sizeof(INT) cap) ”

noncomputable def veci_resize_which_implies_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) ,
  (veci_raw v buf cap xs)
|--
  “ (cap <= INT_MAX) ”

noncomputable def veci_resize_which_implies_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) ,
  (veci_raw v buf cap xs)
|--
  “ (4 <= cap) ”

noncomputable def veci_resize_which_implies_wit_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) ,
  (veci_raw v buf cap xs)
|--
  “ (((@Zlength Int) (xs)) <= cap) ”

noncomputable def veci_resize_which_implies_wit_1_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) ,
  (veci_raw v buf cap xs)
|--
  “ ((0 : Int) <= ((@Zlength Int) (xs))) ”

noncomputable def veci_resize_which_implies_wit_1_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) ,
  (veci_raw v buf cap xs)
|--
  “ (buf ≠ (0 : Int)) ”

noncomputable def veci_resize_which_implies_wit_1_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) ,
  (veci_raw v buf cap xs)
|--
  “ (v ≠ (0 : Int)) ”

noncomputable def veci_resize_which_implies_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) ,
  (veci_raw v buf cap xs)
|--
  ((&(((v) # struct "veci_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "veci_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "veci_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (intArray.full buf ((@Zlength Int) (xs)) xs)
  ** (intArray.undef_seg buf ((@Zlength Int) (xs)) cap)

noncomputable def veci_push_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) (e : Int) ,
forall (PreH1 : (((@Zlength Int) (xs)) = cap)) (PreH2 : (v ≠ (0 : Int))) (PreH3 : (buf ≠ (0 : Int))) (PreH4 : ((0 : Int) <= ((@Zlength Int) (xs)))) (PreH5 : (((@Zlength Int) (xs)) <= cap)) (PreH6 : (4 <= cap)) (PreH7 : (cap <= INT_MAX)) (PreH8 : (vec_alloc_ok sizeof(INT) cap)) (PreH9 : (((@Zlength Int) (xs)) <= cap)) (PreH10 : ((((@Zlength Int) (xs)) = cap) -> (((vec_growth_ok sizeof(INT) cap) ∧ (cap <= 1073741823)) ∧ ((((2 * cap) + 1) * sizeof(INT)) <= UINT_MAX)))) ,
  ((( &( "newsize" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((&(((v) # struct "veci_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "veci_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "veci_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (intArray.full buf ((@Zlength Int) (xs)) xs)
  ** (intArray.undef_seg buf ((@Zlength Int) (xs)) cap)
  ** ((( &( "e" ) )) # Int |-> (e))
|--
  “ (((cap * 2) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((cap * 2) + 1)) ”

noncomputable def veci_push_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) (e : Int) ,
forall (PreH1 : (((@Zlength Int) (xs)) = cap)) (PreH2 : (v ≠ (0 : Int))) (PreH3 : (buf ≠ (0 : Int))) (PreH4 : ((0 : Int) <= ((@Zlength Int) (xs)))) (PreH5 : (((@Zlength Int) (xs)) <= cap)) (PreH6 : (4 <= cap)) (PreH7 : (cap <= INT_MAX)) (PreH8 : (vec_alloc_ok sizeof(INT) cap)) (PreH9 : (((@Zlength Int) (xs)) <= cap)) (PreH10 : ((((@Zlength Int) (xs)) = cap) -> (((vec_growth_ok sizeof(INT) cap) ∧ (cap <= 1073741823)) ∧ ((((2 * cap) + 1) * sizeof(INT)) <= UINT_MAX)))) ,
  ((( &( "newsize" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((&(((v) # struct "veci_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "veci_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "veci_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (intArray.full buf ((@Zlength Int) (xs)) xs)
  ** (intArray.undef_seg buf ((@Zlength Int) (xs)) cap)
  ** ((( &( "e" ) )) # Int |-> (e))
|--
  “ ((cap * 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (cap * 2)) ”

noncomputable def veci_push_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) (e : Int) ,
forall (PreH1 : (((@Zlength Int) (xs)) = cap)) (PreH2 : (v ≠ (0 : Int))) (PreH3 : (buf ≠ (0 : Int))) (PreH4 : ((0 : Int) <= ((@Zlength Int) (xs)))) (PreH5 : (((@Zlength Int) (xs)) <= cap)) (PreH6 : (4 <= cap)) (PreH7 : (cap <= INT_MAX)) (PreH8 : (vec_alloc_ok sizeof(INT) cap)) (PreH9 : (((@Zlength Int) (xs)) <= cap)) (PreH10 : ((((@Zlength Int) (xs)) = cap) -> (((vec_growth_ok sizeof(INT) cap) ∧ (cap <= 1073741823)) ∧ ((((2 * cap) + 1) * sizeof(INT)) <= UINT_MAX)))) ,
  ((( &( "newsize" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((&(((v) # struct "veci_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "veci_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "veci_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (intArray.full buf ((@Zlength Int) (xs)) xs)
  ** (intArray.undef_seg buf ((@Zlength Int) (xs)) cap)
  ** ((( &( "e" ) )) # Int |-> (e))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def veci_push_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) (e : Int) ,
forall (PreH1 : (((@Zlength Int) (xs)) = cap)) (PreH2 : (v ≠ (0 : Int))) (PreH3 : (buf ≠ (0 : Int))) (PreH4 : ((0 : Int) <= ((@Zlength Int) (xs)))) (PreH5 : (((@Zlength Int) (xs)) <= cap)) (PreH6 : (4 <= cap)) (PreH7 : (cap <= INT_MAX)) (PreH8 : (vec_alloc_ok sizeof(INT) cap)) (PreH9 : (((@Zlength Int) (xs)) <= cap)) (PreH10 : ((((@Zlength Int) (xs)) = cap) -> (((vec_growth_ok sizeof(INT) cap) ∧ (cap <= 1073741823)) ∧ ((((2 * cap) + 1) * sizeof(INT)) <= UINT_MAX)))) ,
  ((( &( "newsize" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((&(((v) # struct "veci_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "veci_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "veci_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (intArray.full buf ((@Zlength Int) (xs)) xs)
  ** (intArray.undef_seg buf ((@Zlength Int) (xs)) cap)
  ** ((( &( "e" ) )) # Int |-> (e))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def veci_push_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) (e : Int) (curbuf : Int) (curcap : Int) ,
forall (PreH1 : (v ≠ (0 : Int))) (PreH2 : (curbuf ≠ (0 : Int))) (PreH3 : (4 <= curcap)) (PreH4 : (curcap <= INT_MAX)) (PreH5 : (vec_alloc_ok sizeof(INT) curcap)) (PreH6 : (((@Zlength Int) (xs)) <= cap)) (PreH7 : (((@Zlength Int) (xs)) < curcap)) (PreH8 : ((((@Zlength Int) (xs)) < cap) -> ((curbuf = buf) ∧ (curcap = cap)))) (PreH9 : ((((@Zlength Int) (xs)) = cap) -> (curcap = ((2 * cap) + 1)))) ,
  (intArray.full curbuf (((@Zlength Int) (xs)) + 1) (xs ++ (e :: (@List.nil Int))))
  ** (intArray.undef_seg curbuf (((@Zlength Int) (xs)) + 1) curcap)
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((&(((v) # struct "veci_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "veci_t") ->ₛ "cap")) # Int |-> (curcap))
  ** ((&(((v) # struct "veci_t") ->ₛ "ptr")) # Ptr |-> (curbuf))
  ** ((( &( "e" ) )) # Int |-> (e))
|--
  “ ((((@Zlength Int) (xs)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((@Zlength Int) (xs)) + 1)) ”

noncomputable def veci_push_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) (e : Int) (curbuf : Int) (curcap : Int) ,
forall (PreH1 : (v ≠ (0 : Int))) (PreH2 : (curbuf ≠ (0 : Int))) (PreH3 : (4 <= curcap)) (PreH4 : (curcap <= INT_MAX)) (PreH5 : (vec_alloc_ok sizeof(INT) curcap)) (PreH6 : (((@Zlength Int) (xs)) <= cap)) (PreH7 : (((@Zlength Int) (xs)) < curcap)) (PreH8 : ((((@Zlength Int) (xs)) < cap) -> ((curbuf = buf) ∧ (curcap = cap)))) (PreH9 : ((((@Zlength Int) (xs)) = cap) -> (curcap = ((2 * cap) + 1)))) ,
  (intArray.full curbuf (((@Zlength Int) (xs)) + 1) (xs ++ (e :: (@List.nil Int))))
  ** (intArray.undef_seg curbuf (((@Zlength Int) (xs)) + 1) curcap)
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((&(((v) # struct "veci_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "veci_t") ->ₛ "cap")) # Int |-> (curcap))
  ** ((&(((v) # struct "veci_t") ->ₛ "ptr")) # Ptr |-> (curbuf))
  ** ((( &( "e" ) )) # Int |-> (e))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def veci_push_entail_wit_1_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (vec_alloc_ok sizeof(INT) ((cap * 2) + 1))) (PreH3 : (((@Zlength Int) (xs)) = cap)) (PreH4 : (v ≠ (0 : Int))) (PreH5 : (buf ≠ (0 : Int))) (PreH6 : ((0 : Int) <= ((@Zlength Int) (xs)))) (PreH7 : (((@Zlength Int) (xs)) <= cap)) (PreH8 : (4 <= cap)) (PreH9 : (cap <= INT_MAX)) (PreH10 : (vec_alloc_ok sizeof(INT) cap)) (PreH11 : (((@Zlength Int) (xs)) <= cap)) (PreH12 : ((((@Zlength Int) (xs)) = cap) -> (((vec_growth_ok sizeof(INT) cap) ∧ (cap <= 1073741823)) ∧ ((((2 * cap) + 1) * sizeof(INT)) <= UINT_MAX)))) ,
  (intArray.full retval ((@Zlength Int) (xs)) xs)
  ** (intArray.undef_seg retval ((@Zlength Int) (xs)) ((cap * 2) + 1))
  ** ((&(((v) # struct "veci_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "veci_t") ->ₛ "cap")) # Int |-> (((cap * 2) + 1)))
  ** ((&(((v) # struct "veci_t") ->ₛ "ptr")) # Ptr |-> (retval))
|--
  EX curbuf : Int, EX curcap : Int,
  “ (v ≠ (0 : Int)) ” &&
  “ (curbuf ≠ (0 : Int)) ” &&
  “ (4 <= curcap) ” &&
  “ (curcap <= INT_MAX) ” &&
  “ (vec_alloc_ok sizeof(INT) curcap) ” &&
  “ (((@Zlength Int) (xs)) <= cap) ” &&
  “ (((@Zlength Int) (xs)) < curcap) ” &&
  “ ((((@Zlength Int) (xs)) < cap) -> ((curbuf = buf) ∧ (curcap = cap))) ” &&
  “ ((((@Zlength Int) (xs)) = cap) -> (curcap = ((2 * cap) + 1))) ”
  &&  ((&(((v) # struct "veci_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "veci_t") ->ₛ "cap")) # Int |-> (curcap))
  ** ((&(((v) # struct "veci_t") ->ₛ "ptr")) # Ptr |-> (curbuf))
  ** (intArray.full curbuf ((@Zlength Int) (xs)) xs)
  ** (intArray.undef_seg curbuf ((@Zlength Int) (xs)) curcap)

noncomputable def veci_push_entail_wit_1_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) ,
forall (PreH1 : (((@Zlength Int) (xs)) ≠ cap)) (PreH2 : (v ≠ (0 : Int))) (PreH3 : (buf ≠ (0 : Int))) (PreH4 : ((0 : Int) <= ((@Zlength Int) (xs)))) (PreH5 : (((@Zlength Int) (xs)) <= cap)) (PreH6 : (4 <= cap)) (PreH7 : (cap <= INT_MAX)) (PreH8 : (vec_alloc_ok sizeof(INT) cap)) (PreH9 : (((@Zlength Int) (xs)) <= cap)) (PreH10 : ((((@Zlength Int) (xs)) = cap) -> (((vec_growth_ok sizeof(INT) cap) ∧ (cap <= 1073741823)) ∧ ((((2 * cap) + 1) * sizeof(INT)) <= UINT_MAX)))) ,
  ((&(((v) # struct "veci_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "veci_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "veci_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (intArray.full buf ((@Zlength Int) (xs)) xs)
  ** (intArray.undef_seg buf ((@Zlength Int) (xs)) cap)
|--
  EX curbuf : Int, EX curcap : Int,
  “ (v ≠ (0 : Int)) ” &&
  “ (curbuf ≠ (0 : Int)) ” &&
  “ (4 <= curcap) ” &&
  “ (curcap <= INT_MAX) ” &&
  “ (vec_alloc_ok sizeof(INT) curcap) ” &&
  “ (((@Zlength Int) (xs)) <= cap) ” &&
  “ (((@Zlength Int) (xs)) < curcap) ” &&
  “ ((((@Zlength Int) (xs)) < cap) -> ((curbuf = buf) ∧ (curcap = cap))) ” &&
  “ ((((@Zlength Int) (xs)) = cap) -> (curcap = ((2 * cap) + 1))) ”
  &&  ((&(((v) # struct "veci_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "veci_t") ->ₛ "cap")) # Int |-> (curcap))
  ** ((&(((v) # struct "veci_t") ->ₛ "ptr")) # Ptr |-> (curbuf))
  ** (intArray.full curbuf ((@Zlength Int) (xs)) xs)
  ** (intArray.undef_seg curbuf ((@Zlength Int) (xs)) curcap)
) ∨
(
forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) ,
forall (PreH1 : (((@Zlength Int) (xs)) ≠ cap)) (PreH2 : (v ≠ (0 : Int))) (PreH3 : (buf ≠ (0 : Int))) (PreH4 : ((0 : Int) <= ((@Zlength Int) (xs)))) (PreH5 : (((@Zlength Int) (xs)) <= cap)) (PreH6 : (4 <= cap)) (PreH7 : (cap <= INT_MAX)) (PreH8 : (vec_alloc_ok sizeof(INT) cap)) (PreH9 : (((@Zlength Int) (xs)) <= cap)) (PreH10 : ((((@Zlength Int) (xs)) = cap) -> (((vec_growth_ok sizeof(INT) cap) ∧ (cap <= 1073741823)) ∧ ((((2 * cap) + 1) * sizeof(INT)) <= UINT_MAX)))) ,
  TT && emp 
|--
  “ ((((@Zlength Int) (xs)) < cap) -> ((buf = buf) ∧ (cap = cap))) ” &&
  “ (((@Zlength Int) (xs)) < cap) ”
  &&  emp
)

noncomputable def veci_push_entail_wit_1_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) ,
forall (PreH1 : (((@Zlength Int) (xs)) ≠ cap)) (PreH2 : (v ≠ (0 : Int))) (PreH3 : (buf ≠ (0 : Int))) (PreH4 : ((0 : Int) <= ((@Zlength Int) (xs)))) (PreH5 : (((@Zlength Int) (xs)) <= cap)) (PreH6 : (4 <= cap)) (PreH7 : (cap <= INT_MAX)) (PreH8 : (vec_alloc_ok sizeof(INT) cap)) (PreH9 : (((@Zlength Int) (xs)) <= cap)) (PreH10 : ((((@Zlength Int) (xs)) = cap) -> (((vec_growth_ok sizeof(INT) cap) ∧ (cap <= 1073741823)) ∧ ((((2 * cap) + 1) * sizeof(INT)) <= UINT_MAX)))) ,
  ((((@Zlength Int) (xs)) < cap) -> ((buf = buf) ∧ (cap = cap)))

noncomputable def veci_push_entail_wit_1_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) ,
forall (PreH1 : (((@Zlength Int) (xs)) ≠ cap)) (PreH2 : (v ≠ (0 : Int))) (PreH3 : (buf ≠ (0 : Int))) (PreH4 : ((0 : Int) <= ((@Zlength Int) (xs)))) (PreH5 : (((@Zlength Int) (xs)) <= cap)) (PreH6 : (4 <= cap)) (PreH7 : (cap <= INT_MAX)) (PreH8 : (vec_alloc_ok sizeof(INT) cap)) (PreH9 : (((@Zlength Int) (xs)) <= cap)) (PreH10 : ((((@Zlength Int) (xs)) = cap) -> (((vec_growth_ok sizeof(INT) cap) ∧ (cap <= 1073741823)) ∧ ((((2 * cap) + 1) * sizeof(INT)) <= UINT_MAX)))) ,
  (((@Zlength Int) (xs)) < cap)

noncomputable def veci_push_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) (e : Int) (curbuf : Int) (curcap : Int) (curbuf_2 : Int) (curcap_2 : Int) ,
forall (PreH1 : (vec_push_result ((@Zlength Int) (xs)) buf cap curbuf_2 curcap_2)) (PreH2 : (v ≠ (0 : Int))) (PreH3 : (curbuf ≠ (0 : Int))) (PreH4 : (4 <= curcap)) (PreH5 : (curcap <= INT_MAX)) (PreH6 : (vec_alloc_ok sizeof(INT) curcap)) (PreH7 : (((@Zlength Int) (xs)) <= cap)) (PreH8 : (((@Zlength Int) (xs)) < curcap)) (PreH9 : ((((@Zlength Int) (xs)) < cap) -> ((curbuf = buf) ∧ (curcap = cap)))) (PreH10 : ((((@Zlength Int) (xs)) = cap) -> (curcap = ((2 * cap) + 1)))) ,
  (veci_raw v curbuf_2 curcap_2 (xs ++ (e :: (@List.nil Int))))
|--
  EX buf2 : Int, EX cap2 : Int,
  “ (vec_push_result ((@Zlength Int) (xs)) buf cap buf2 cap2) ”
  &&  (veci_raw v buf2 cap2 (xs ++ (e :: (@List.nil Int))))

noncomputable def veci_push_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) ,
forall (PreH1 : (((@Zlength Int) (xs)) <= cap)) (PreH2 : ((((@Zlength Int) (xs)) = cap) -> (((vec_growth_ok sizeof(INT) cap) ∧ (cap <= 1073741823)) ∧ ((((2 * cap) + 1) * sizeof(INT)) <= UINT_MAX)))) ,
  (veci_raw v buf cap xs)
|--
  “ (((@Zlength Int) (xs)) <= cap) ” &&
  “ ((((@Zlength Int) (xs)) = cap) -> (((vec_growth_ok sizeof(INT) cap) ∧ (cap <= 1073741823)) ∧ ((((2 * cap) + 1) * sizeof(INT)) <= UINT_MAX))) ”
  &&  (veci_raw v buf cap xs)

noncomputable def veci_push_partial_solve_wit_2_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) (e : Int) ,
forall (PreH1 : (((@Zlength Int) (xs)) = cap)) (PreH2 : (v ≠ (0 : Int))) (PreH3 : (buf ≠ (0 : Int))) (PreH4 : ((0 : Int) <= ((@Zlength Int) (xs)))) (PreH5 : (((@Zlength Int) (xs)) <= cap)) (PreH6 : (4 <= cap)) (PreH7 : (cap <= INT_MAX)) (PreH8 : (vec_alloc_ok sizeof(INT) cap)) (PreH9 : (((@Zlength Int) (xs)) <= cap)) (PreH10 : ((((@Zlength Int) (xs)) = cap) -> (((vec_growth_ok sizeof(INT) cap) ∧ (cap <= 1073741823)) ∧ ((((2 * cap) + 1) * sizeof(INT)) <= UINT_MAX)))) ,
  ((( &( "newsize" ) )) # Int |-> (((cap * 2) + 1)))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((&(((v) # struct "veci_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "veci_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "veci_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (intArray.full buf ((@Zlength Int) (xs)) xs)
  ** (intArray.undef_seg buf ((@Zlength Int) (xs)) cap)
  ** ((( &( "e" ) )) # Int |-> (e))
|--
  “ (vec_alloc_ok sizeof(INT) ((cap * 2) + 1)) ”
) ∨
(
forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) (e : Int) ,
forall (PreH1 : (e <= INT_MAX)) (PreH2 : (cap <= INT_MAX)) (PreH3 : (((@Zlength Int) (xs)) <= INT_MAX)) (PreH4 : (((cap * 2) + 1) <= INT_MAX)) (PreH5 : (e >= INT_MIN)) (PreH6 : (cap >= INT_MIN)) (PreH7 : (((@Zlength Int) (xs)) >= INT_MIN)) (PreH8 : (((cap * 2) + 1) >= INT_MIN)) (PreH9 : (((@Zlength Int) (xs)) = cap)) (PreH10 : (v ≠ (0 : Int))) (PreH11 : (buf ≠ (0 : Int))) (PreH12 : ((0 : Int) <= ((@Zlength Int) (xs)))) (PreH13 : (((@Zlength Int) (xs)) <= cap)) (PreH14 : (4 <= cap)) (PreH15 : (cap <= INT_MAX)) (PreH16 : (vec_alloc_ok sizeof(INT) cap)) (PreH17 : (((@Zlength Int) (xs)) <= cap)) (PreH18 : ((((@Zlength Int) (xs)) = cap) -> (((vec_growth_ok sizeof(INT) cap) ∧ (cap <= 1073741823)) ∧ ((((2 * cap) + 1) * sizeof(INT)) <= UINT_MAX)))) ,
  ((( &( "newsize" ) )) # Int |-> (((cap * 2) + 1)))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((&(((v) # struct "veci_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "veci_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "veci_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (intArray.full buf ((@Zlength Int) (xs)) xs)
  ** ((( &( "e" ) )) # Int |-> (e))
|--
  “ (vec_alloc_ok sizeof(INT) ((cap * 2) + 1)) ”
)

noncomputable def veci_push_partial_solve_wit_2_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) (e : Int) ,
forall (PreH1 : (e <= INT_MAX)) (PreH2 : (cap <= INT_MAX)) (PreH3 : (((@Zlength Int) (xs)) <= INT_MAX)) (PreH4 : (((cap * 2) + 1) <= INT_MAX)) (PreH5 : (e >= INT_MIN)) (PreH6 : (cap >= INT_MIN)) (PreH7 : (((@Zlength Int) (xs)) >= INT_MIN)) (PreH8 : (((cap * 2) + 1) >= INT_MIN)) (PreH9 : (((@Zlength Int) (xs)) = cap)) (PreH10 : (v ≠ (0 : Int))) (PreH11 : (buf ≠ (0 : Int))) (PreH12 : ((0 : Int) <= ((@Zlength Int) (xs)))) (PreH13 : (((@Zlength Int) (xs)) <= cap)) (PreH14 : (4 <= cap)) (PreH15 : (cap <= INT_MAX)) (PreH16 : (vec_alloc_ok sizeof(INT) cap)) (PreH17 : (((@Zlength Int) (xs)) <= cap)) (PreH18 : ((((@Zlength Int) (xs)) = cap) -> (((vec_growth_ok sizeof(INT) cap) ∧ (cap <= 1073741823)) ∧ ((((2 * cap) + 1) * sizeof(INT)) <= UINT_MAX)))) ,
  ((( &( "newsize" ) )) # Int |-> (((cap * 2) + 1)))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((&(((v) # struct "veci_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "veci_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "veci_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (intArray.full buf ((@Zlength Int) (xs)) xs)
  ** ((( &( "e" ) )) # Int |-> (e))
|--
  “ (vec_alloc_ok sizeof(INT) ((cap * 2) + 1)) ”

noncomputable def veci_push_partial_solve_wit_2_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) ,
forall (PreH1 : (((@Zlength Int) (xs)) = cap)) (PreH2 : (v ≠ (0 : Int))) (PreH3 : (buf ≠ (0 : Int))) (PreH4 : ((0 : Int) <= ((@Zlength Int) (xs)))) (PreH5 : (((@Zlength Int) (xs)) <= cap)) (PreH6 : (4 <= cap)) (PreH7 : (cap <= INT_MAX)) (PreH8 : (vec_alloc_ok sizeof(INT) cap)) (PreH9 : (((@Zlength Int) (xs)) <= cap)) (PreH10 : ((((@Zlength Int) (xs)) = cap) -> (((vec_growth_ok sizeof(INT) cap) ∧ (cap <= 1073741823)) ∧ ((((2 * cap) + 1) * sizeof(INT)) <= UINT_MAX)))) ,
  ((&(((v) # struct "veci_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "veci_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "veci_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (intArray.full buf ((@Zlength Int) (xs)) xs)
  ** (intArray.undef_seg buf ((@Zlength Int) (xs)) cap)
|--
  “ ((0 : Int) <= ((@Zlength Int) (xs))) ” &&
  “ (((@Zlength Int) (xs)) <= cap) ” &&
  “ (cap <= ((cap * 2) + 1)) ” &&
  “ ((((cap * 2) + 1) * sizeof(INT)) <= UINT_MAX) ” &&
  “ ((sizeof(INT) * ((cap * 2) + 1)) = (((cap * 2) + 1) * sizeof(INT))) ” &&
  “ (vec_alloc_ok sizeof(INT) ((cap * 2) + 1)) ” &&
  “ (((@Zlength Int) (xs)) = cap) ” &&
  “ (v ≠ (0 : Int)) ” &&
  “ (buf ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (xs))) ” &&
  “ (((@Zlength Int) (xs)) <= cap) ” &&
  “ (4 <= cap) ” &&
  “ (cap <= INT_MAX) ” &&
  “ (vec_alloc_ok sizeof(INT) cap) ” &&
  “ (((@Zlength Int) (xs)) <= cap) ” &&
  “ ((((@Zlength Int) (xs)) = cap) -> (((vec_growth_ok sizeof(INT) cap) ∧ (cap <= 1073741823)) ∧ ((((2 * cap) + 1) * sizeof(INT)) <= UINT_MAX))) ”
  &&  (intArray.full buf ((@Zlength Int) (xs)) xs)
  ** (intArray.undef_seg buf ((@Zlength Int) (xs)) cap)
  ** ((&(((v) # struct "veci_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "veci_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "veci_t") ->ₛ "ptr")) # Ptr |-> (buf))

noncomputable def veci_push_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  veci_push_partial_solve_wit_2_pure (programVariables := programVariables) -> veci_push_partial_solve_wit_2_aux (programVariables := programVariables)

noncomputable def veci_push_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) (curbuf : Int) (curcap : Int) ,
forall (PreH1 : (v ≠ (0 : Int))) (PreH2 : (curbuf ≠ (0 : Int))) (PreH3 : (4 <= curcap)) (PreH4 : (curcap <= INT_MAX)) (PreH5 : (vec_alloc_ok sizeof(INT) curcap)) (PreH6 : (((@Zlength Int) (xs)) <= cap)) (PreH7 : (((@Zlength Int) (xs)) < curcap)) (PreH8 : ((((@Zlength Int) (xs)) < cap) -> ((curbuf = buf) ∧ (curcap = cap)))) (PreH9 : ((((@Zlength Int) (xs)) = cap) -> (curcap = ((2 * cap) + 1)))) ,
  ((&(((v) # struct "veci_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "veci_t") ->ₛ "cap")) # Int |-> (curcap))
  ** ((&(((v) # struct "veci_t") ->ₛ "ptr")) # Ptr |-> (curbuf))
  ** (intArray.full curbuf ((@Zlength Int) (xs)) xs)
  ** (intArray.undef_seg curbuf ((@Zlength Int) (xs)) curcap)
|--
  “ (v ≠ (0 : Int)) ” &&
  “ (curbuf ≠ (0 : Int)) ” &&
  “ (4 <= curcap) ” &&
  “ (curcap <= INT_MAX) ” &&
  “ (vec_alloc_ok sizeof(INT) curcap) ” &&
  “ (((@Zlength Int) (xs)) <= cap) ” &&
  “ (((@Zlength Int) (xs)) < curcap) ” &&
  “ ((((@Zlength Int) (xs)) < cap) -> ((curbuf = buf) ∧ (curcap = cap))) ” &&
  “ ((((@Zlength Int) (xs)) = cap) -> (curcap = ((2 * cap) + 1))) ”
  &&  (((curbuf + (((@Zlength Int) (xs)) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg curbuf (((@Zlength Int) (xs)) + 1) curcap)
  ** ((&(((v) # struct "veci_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "veci_t") ->ₛ "cap")) # Int |-> (curcap))
  ** ((&(((v) # struct "veci_t") ->ₛ "ptr")) # Ptr |-> (curbuf))
  ** (intArray.full curbuf ((@Zlength Int) (xs)) xs)

noncomputable def veci_push_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) (e : Int) (curbuf : Int) (curcap : Int) ,
forall (PreH1 : (v ≠ (0 : Int))) (PreH2 : (curbuf ≠ (0 : Int))) (PreH3 : (4 <= curcap)) (PreH4 : (curcap <= INT_MAX)) (PreH5 : (vec_alloc_ok sizeof(INT) curcap)) (PreH6 : (((@Zlength Int) (xs)) <= cap)) (PreH7 : (((@Zlength Int) (xs)) < curcap)) (PreH8 : ((((@Zlength Int) (xs)) < cap) -> ((curbuf = buf) ∧ (curcap = cap)))) (PreH9 : ((((@Zlength Int) (xs)) = cap) -> (curcap = ((2 * cap) + 1)))) ,
  (intArray.full curbuf (((@Zlength Int) (xs)) + 1) (xs ++ (e :: (@List.nil Int))))
  ** (intArray.undef_seg curbuf (((@Zlength Int) (xs)) + 1) curcap)
  ** ((&(((v) # struct "veci_t") ->ₛ "size")) # Int |-> ((((@Zlength Int) (xs)) + 1)))
  ** ((&(((v) # struct "veci_t") ->ₛ "cap")) # Int |-> (curcap))
  ** ((&(((v) # struct "veci_t") ->ₛ "ptr")) # Ptr |-> (curbuf))
|--
  “ (v ≠ (0 : Int)) ” &&
  “ (curbuf ≠ (0 : Int)) ” &&
  “ (4 <= curcap) ” &&
  “ (curcap <= INT_MAX) ” &&
  “ (vec_alloc_ok sizeof(INT) curcap) ” &&
  “ (((@Zlength Int) (xs)) <= cap) ” &&
  “ (((@Zlength Int) (xs)) < curcap) ” &&
  “ ((((@Zlength Int) (xs)) < cap) -> ((curbuf = buf) ∧ (curcap = cap))) ” &&
  “ ((((@Zlength Int) (xs)) = cap) -> (curcap = ((2 * cap) + 1))) ” &&
  “ (v ≠ (0 : Int)) ” &&
  “ (curbuf ≠ (0 : Int)) ” &&
  “ (4 <= curcap) ” &&
  “ (curcap <= INT_MAX) ” &&
  “ (vec_alloc_ok sizeof(INT) curcap) ” &&
  “ (((@Zlength Int) (xs)) <= cap) ” &&
  “ (((@Zlength Int) (xs)) < curcap) ” &&
  “ ((((@Zlength Int) (xs)) < cap) -> ((curbuf = buf) ∧ (curcap = cap))) ” &&
  “ ((((@Zlength Int) (xs)) = cap) -> (curcap = ((2 * cap) + 1))) ”
  &&  ((&(((v) # struct "veci_t") ->ₛ "size")) # Int |-> ((((@Zlength Int) (xs)) + 1)))
  ** ((&(((v) # struct "veci_t") ->ₛ "cap")) # Int |-> (curcap))
  ** ((&(((v) # struct "veci_t") ->ₛ "ptr")) # Ptr |-> (curbuf))
  ** (intArray.full curbuf (((@Zlength Int) (xs)) + 1) (xs ++ (e :: (@List.nil Int))))
  ** (intArray.undef_seg curbuf (((@Zlength Int) (xs)) + 1) curcap)

noncomputable def veci_push_which_implies_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) ,
  (veci_raw v buf cap xs)
|--
  “ (v ≠ (0 : Int)) ” &&
  “ (buf ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (xs))) ” &&
  “ (((@Zlength Int) (xs)) <= cap) ” &&
  “ (4 <= cap) ” &&
  “ (cap <= INT_MAX) ” &&
  “ (vec_alloc_ok sizeof(INT) cap) ”
  &&  ((&(((v) # struct "veci_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "veci_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "veci_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (intArray.full buf ((@Zlength Int) (xs)) xs)
  ** (intArray.undef_seg buf ((@Zlength Int) (xs)) cap)
) ∨
(
forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) ,
  (veci_raw v buf cap xs)
|--
  “ (vec_alloc_ok sizeof(INT) cap) ” &&
  “ (cap <= INT_MAX) ” &&
  “ (4 <= cap) ” &&
  “ (((@Zlength Int) (xs)) <= cap) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (xs))) ” &&
  “ (buf ≠ (0 : Int)) ” &&
  “ (v ≠ (0 : Int)) ”
  &&  ((&(((v) # struct "veci_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "veci_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "veci_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (intArray.full buf ((@Zlength Int) (xs)) xs)
  ** (intArray.undef_seg buf ((@Zlength Int) (xs)) cap)
)

noncomputable def veci_push_which_implies_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) ,
  (veci_raw v buf cap xs)
|--
  “ (vec_alloc_ok sizeof(INT) cap) ”

noncomputable def veci_push_which_implies_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) ,
  (veci_raw v buf cap xs)
|--
  “ (cap <= INT_MAX) ”

noncomputable def veci_push_which_implies_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) ,
  (veci_raw v buf cap xs)
|--
  “ (4 <= cap) ”

noncomputable def veci_push_which_implies_wit_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) ,
  (veci_raw v buf cap xs)
|--
  “ (((@Zlength Int) (xs)) <= cap) ”

noncomputable def veci_push_which_implies_wit_1_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) ,
  (veci_raw v buf cap xs)
|--
  “ ((0 : Int) <= ((@Zlength Int) (xs))) ”

noncomputable def veci_push_which_implies_wit_1_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) ,
  (veci_raw v buf cap xs)
|--
  “ (buf ≠ (0 : Int)) ”

noncomputable def veci_push_which_implies_wit_1_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) ,
  (veci_raw v buf cap xs)
|--
  “ (v ≠ (0 : Int)) ”

noncomputable def veci_push_which_implies_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) ,
  (veci_raw v buf cap xs)
|--
  ((&(((v) # struct "veci_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "veci_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "veci_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (intArray.full buf ((@Zlength Int) (xs)) xs)
  ** (intArray.undef_seg buf ((@Zlength Int) (xs)) cap)

noncomputable def veci_push_which_implies_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) (curbuf : Int) (curcap : Int) (e : Int) ,
forall (PreH1 : (v ≠ (0 : Int))) (PreH2 : (curbuf ≠ (0 : Int))) (PreH3 : (4 <= curcap)) (PreH4 : (curcap <= INT_MAX)) (PreH5 : (vec_alloc_ok sizeof(INT) curcap)) (PreH6 : (((@Zlength Int) (xs)) <= cap)) (PreH7 : (((@Zlength Int) (xs)) < curcap)) (PreH8 : ((((@Zlength Int) (xs)) < cap) -> ((curbuf = buf) ∧ (curcap = cap)))) (PreH9 : ((((@Zlength Int) (xs)) = cap) -> (curcap = ((2 * cap) + 1)))) ,
  ((&(((v) # struct "veci_t") ->ₛ "size")) # Int |-> ((((@Zlength Int) (xs)) + 1)))
  ** ((&(((v) # struct "veci_t") ->ₛ "cap")) # Int |-> (curcap))
  ** ((&(((v) # struct "veci_t") ->ₛ "ptr")) # Ptr |-> (curbuf))
  ** (intArray.full curbuf (((@Zlength Int) (xs)) + 1) (xs ++ (e :: (@List.nil Int))))
  ** (intArray.undef_seg curbuf (((@Zlength Int) (xs)) + 1) curcap)
|--
  EX curbuf_2 : Int, EX curcap_2 : Int,
  “ (vec_push_result ((@Zlength Int) (xs)) buf cap curbuf_2 curcap_2) ”
  &&  (veci_raw v curbuf_2 curcap_2 (xs ++ (e :: (@List.nil Int))))
) ∨
(
forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) (curbuf : Int) (curcap : Int) (e : Int) ,
forall (PreH1 : (curcap <= INT_MAX)) (PreH2 : ((((@Zlength Int) (xs)) + 1) <= INT_MAX)) (PreH3 : (curcap >= INT_MIN)) (PreH4 : ((((@Zlength Int) (xs)) + 1) >= INT_MIN)) (PreH5 : (v ≠ (0 : Int))) (PreH6 : (curbuf ≠ (0 : Int))) (PreH7 : (4 <= curcap)) (PreH8 : (curcap <= INT_MAX)) (PreH9 : (vec_alloc_ok sizeof(INT) curcap)) (PreH10 : (((@Zlength Int) (xs)) <= cap)) (PreH11 : (((@Zlength Int) (xs)) < curcap)) (PreH12 : ((((@Zlength Int) (xs)) < cap) -> ((curbuf = buf) ∧ (curcap = cap)))) (PreH13 : ((((@Zlength Int) (xs)) = cap) -> (curcap = ((2 * cap) + 1)))) ,
  ((&(((v) # struct "veci_t") ->ₛ "size")) # Int |-> ((((@Zlength Int) (xs)) + 1)))
  ** ((&(((v) # struct "veci_t") ->ₛ "cap")) # Int |-> (curcap))
  ** ((&(((v) # struct "veci_t") ->ₛ "ptr")) # Ptr |-> (curbuf))
  ** (intArray.full curbuf (((@Zlength Int) (xs)) + 1) (xs ++ (e :: (@List.nil Int))))
  ** (intArray.undef_seg curbuf (((@Zlength Int) (xs)) + 1) curcap)
|--
  EX curbuf_2 : Int, EX curcap_2 : Int,
  “ (vec_push_result ((@Zlength Int) (xs)) buf cap curbuf_2 curcap_2) ”
  &&  (veci_raw v curbuf_2 curcap_2 (xs ++ (e :: (@List.nil Int))))
)

noncomputable def vecp_new_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (v : Int) ,
forall (PreH1 : (v ≠ (0 : Int))) ,
  ((( &( "v" ) )) # Ptr |-> (v))
  ** ((&(((v) # struct "vecp_t") ->ₛ "size")) # Int |->_)
  ** ((&(((v) # struct "vecp_t") ->ₛ "cap")) # Int |->_)
  ** ((&(((v) # struct "vecp_t") ->ₛ "ptr")) # Ptr |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def vecp_new_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (v : Int) ,
forall (PreH1 : (v ≠ (0 : Int))) ,
  ((( &( "v" ) )) # Ptr |-> (v))
  ** ((&(((v) # struct "vecp_t") ->ₛ "size")) # Int |-> ((0 : Int)))
  ** ((&(((v) # struct "vecp_t") ->ₛ "cap")) # Int |->_)
  ** ((&(((v) # struct "vecp_t") ->ₛ "ptr")) # Ptr |->_)
|--
  “ (4 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 4) ”

noncomputable def vecp_new_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (v : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (vec_alloc_ok sizeof(PTR) 4)) (PreH3 : (v ≠ (0 : Int))) ,
  (ptrArray.undef_full retval 4)
  ** ((&(((v) # struct "vecp_t") ->ₛ "size")) # Int |-> ((0 : Int)))
  ** ((&(((v) # struct "vecp_t") ->ₛ "cap")) # Int |-> (4))
  ** ((&(((v) # struct "vecp_t") ->ₛ "ptr")) # Ptr |-> (retval))
|--
  EX buf : Int,
  (vecp_raw v buf 4 (@List.nil Int))
) ∨
(
forall (v : Int) (retval : Int) ,
forall (PreH1 : (4 <= INT_MAX)) (PreH2 : ((0 : Int) <= INT_MAX)) (PreH3 : (4 >= INT_MIN)) (PreH4 : ((0 : Int) >= INT_MIN)) (PreH5 : (retval ≠ (0 : Int))) (PreH6 : (vec_alloc_ok sizeof(PTR) 4)) (PreH7 : (v ≠ (0 : Int))) ,
  (ptrArray.undef_full retval 4)
  ** ((&(((v) # struct "vecp_t") ->ₛ "size")) # Int |-> ((0 : Int)))
  ** ((&(((v) # struct "vecp_t") ->ₛ "cap")) # Int |-> (4))
  ** ((&(((v) # struct "vecp_t") ->ₛ "ptr")) # Ptr |-> (retval))
|--
  EX buf : Int,
  (vecp_raw v buf 4 (@List.nil Int))
)

noncomputable def vecp_new_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (v : Int) ,
  (vecp_shell v)
|--
  (vecp_shell v)

noncomputable def vecp_new_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (v : Int) ,
forall (PreH1 : (v ≠ (0 : Int))) ,
  ((&(((v) # struct "vecp_t") ->ₛ "size")) # Int |-> ((0 : Int)))
  ** ((&(((v) # struct "vecp_t") ->ₛ "cap")) # Int |-> (4))
  ** ((&(((v) # struct "vecp_t") ->ₛ "ptr")) # Ptr |->_)
|--
  “ ((0 : Int) <= 4) ” &&
  “ ((4 * sizeof(PTR)) <= UINT_MAX) ” &&
  “ ((sizeof(PTR) * 4) = (4 * sizeof(PTR))) ” &&
  “ (v ≠ (0 : Int)) ”
  &&  ((&(((v) # struct "vecp_t") ->ₛ "size")) # Int |-> ((0 : Int)))
  ** ((&(((v) # struct "vecp_t") ->ₛ "cap")) # Int |-> (4))
  ** ((&(((v) # struct "vecp_t") ->ₛ "ptr")) # Ptr |->_)

noncomputable def vecp_new_which_implies_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (v : Int) ,
  (vecp_shell v)
|--
  “ (v ≠ (0 : Int)) ”
  &&  ((&(((v) # struct "vecp_t") ->ₛ "size")) # Int |->_)
  ** ((&(((v) # struct "vecp_t") ->ₛ "cap")) # Int |->_)
  ** ((&(((v) # struct "vecp_t") ->ₛ "ptr")) # Ptr |->_)
) ∨
(
forall (v : Int) ,
  (vecp_shell v)
|--
  EX x : Int, EX x_2 : Int, EX x_3 : Int,
  “ (v ≠ (0 : Int)) ”
  &&  ((&(((v) # struct "vecp_t") ->ₛ "ptr")) # Ptr |-> (x_3))
  ** ((&(((v) # struct "vecp_t") ->ₛ "cap")) # Int |-> (x_2))
  ** ((&(((v) # struct "vecp_t") ->ₛ "size")) # Int |-> (x))
)

noncomputable def vecp_delete_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (v : Int) (buf : Int) (cap : Int) ,
forall (PreH1 : (v ≠ (0 : Int))) (PreH2 : (buf ≠ (0 : Int))) (PreH3 : ((0 : Int) <= ((@Zlength Int) (xs)))) (PreH4 : (((@Zlength Int) (xs)) <= cap)) (PreH5 : (4 <= cap)) (PreH6 : (cap <= INT_MAX)) (PreH7 : (vec_alloc_ok sizeof(PTR) cap)) ,
  ((&(((v) # struct "vecp_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "vecp_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "vecp_t") ->ₛ "ptr")) # Ptr |-> (buf))
|--
  (vecp_shell v)
) ∨
(
forall (xs : (List Int)) (v : Int) (buf : Int) (cap : Int) ,
forall (PreH1 : (cap <= INT_MAX)) (PreH2 : (((@Zlength Int) (xs)) <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (((@Zlength Int) (xs)) >= INT_MIN)) (PreH5 : (v ≠ (0 : Int))) (PreH6 : (buf ≠ (0 : Int))) (PreH7 : ((0 : Int) <= ((@Zlength Int) (xs)))) (PreH8 : (((@Zlength Int) (xs)) <= cap)) (PreH9 : (4 <= cap)) (PreH10 : (cap <= INT_MAX)) (PreH11 : (vec_alloc_ok sizeof(PTR) cap)) ,
  ((&(((v) # struct "vecp_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "vecp_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "vecp_t") ->ₛ "ptr")) # Ptr |-> (buf))
|--
  (vecp_shell v)
)

noncomputable def vecp_delete_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (v : Int) (buf : Int) (cap : Int) ,
forall (PreH1 : (cap <= INT_MAX)) (PreH2 : (((@Zlength Int) (xs)) <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (((@Zlength Int) (xs)) >= INT_MIN)) (PreH5 : (v ≠ (0 : Int))) (PreH6 : (buf ≠ (0 : Int))) (PreH7 : ((0 : Int) <= ((@Zlength Int) (xs)))) (PreH8 : (((@Zlength Int) (xs)) <= cap)) (PreH9 : (4 <= cap)) (PreH10 : (cap <= INT_MAX)) (PreH11 : (vec_alloc_ok sizeof(PTR) cap)) ,
  ((&(((v) # struct "vecp_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "vecp_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "vecp_t") ->ₛ "ptr")) # Ptr |-> (buf))
|--
  (vecp_shell v)

noncomputable def vecp_delete_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (v : Int) ,
  (store_vecp v xs)
|--
  (store_vecp v xs)

noncomputable def vecp_delete_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (v : Int) (buf : Int) (cap : Int) ,
forall (PreH1 : (v ≠ (0 : Int))) (PreH2 : (buf ≠ (0 : Int))) (PreH3 : ((0 : Int) <= ((@Zlength Int) (xs)))) (PreH4 : (((@Zlength Int) (xs)) <= cap)) (PreH5 : (4 <= cap)) (PreH6 : (cap <= INT_MAX)) (PreH7 : (vec_alloc_ok sizeof(PTR) cap)) ,
  ((&(((v) # struct "vecp_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "vecp_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "vecp_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (ptrArray.full buf ((@Zlength Int) (xs)) xs)
  ** (ptrArray.undef_seg buf ((@Zlength Int) (xs)) cap)
|--
  “ ((0 : Int) <= ((@Zlength Int) (xs))) ” &&
  “ (((@Zlength Int) (xs)) <= cap) ” &&
  “ (v ≠ (0 : Int)) ” &&
  “ (buf ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (xs))) ” &&
  “ (((@Zlength Int) (xs)) <= cap) ” &&
  “ (4 <= cap) ” &&
  “ (cap <= INT_MAX) ” &&
  “ (vec_alloc_ok sizeof(PTR) cap) ”
  &&  (ptrArray.full buf ((@Zlength Int) (xs)) xs)
  ** (ptrArray.undef_seg buf ((@Zlength Int) (xs)) cap)
  ** ((&(((v) # struct "vecp_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "vecp_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "vecp_t") ->ₛ "ptr")) # Ptr |-> (buf))

noncomputable def vecp_delete_which_implies_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (v : Int) ,
  (store_vecp v xs)
|--
  EX buf : Int, EX cap : Int,
  “ (v ≠ (0 : Int)) ” &&
  “ (buf ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (xs))) ” &&
  “ (((@Zlength Int) (xs)) <= cap) ” &&
  “ (4 <= cap) ” &&
  “ (cap <= INT_MAX) ” &&
  “ (vec_alloc_ok sizeof(PTR) cap) ”
  &&  ((&(((v) # struct "vecp_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "vecp_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "vecp_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (ptrArray.full buf ((@Zlength Int) (xs)) xs)
  ** (ptrArray.undef_seg buf ((@Zlength Int) (xs)) cap)
) ∨
(
forall (xs : (List Int)) (v : Int) ,
  (store_vecp v xs)
|--
  EX buf : Int, EX cap : Int,
  “ (v ≠ (0 : Int)) ” &&
  “ (buf ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (xs))) ” &&
  “ (((@Zlength Int) (xs)) <= cap) ” &&
  “ (4 <= cap) ” &&
  “ (cap <= INT_MAX) ” &&
  “ (vec_alloc_ok sizeof(PTR) cap) ”
  &&  ((&(((v) # struct "vecp_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "vecp_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "vecp_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (ptrArray.full buf ((@Zlength Int) (xs)) xs)
  ** (ptrArray.undef_seg buf ((@Zlength Int) (xs)) cap)
)

noncomputable def vecp_begin_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (v : Int) (buf : Int) (cap : Int) ,
forall (PreH1 : (v ≠ (0 : Int))) (PreH2 : (buf ≠ (0 : Int))) (PreH3 : ((0 : Int) <= ((@Zlength Int) (xs)))) (PreH4 : (((@Zlength Int) (xs)) <= cap)) (PreH5 : (4 <= cap)) (PreH6 : (cap <= INT_MAX)) (PreH7 : (vec_alloc_ok sizeof(PTR) cap)) ,
  ((&(((v) # struct "vecp_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "vecp_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "vecp_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (ptrArray.full buf ((@Zlength Int) (xs)) xs)
  ** (ptrArray.undef_seg buf ((@Zlength Int) (xs)) cap)
|--
  EX cap_2 : Int,
  (vecp_raw v buf cap_2 xs)
) ∨
(
forall (xs : (List Int)) (v : Int) (buf : Int) (cap : Int) ,
forall (PreH1 : (cap <= INT_MAX)) (PreH2 : (((@Zlength Int) (xs)) <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (((@Zlength Int) (xs)) >= INT_MIN)) (PreH5 : (v ≠ (0 : Int))) (PreH6 : (buf ≠ (0 : Int))) (PreH7 : ((0 : Int) <= ((@Zlength Int) (xs)))) (PreH8 : (((@Zlength Int) (xs)) <= cap)) (PreH9 : (4 <= cap)) (PreH10 : (cap <= INT_MAX)) (PreH11 : (vec_alloc_ok sizeof(PTR) cap)) ,
  ((&(((v) # struct "vecp_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "vecp_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "vecp_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (ptrArray.full buf ((@Zlength Int) (xs)) xs)
  ** (ptrArray.undef_seg buf ((@Zlength Int) (xs)) cap)
|--
  EX cap_2 : Int,
  (vecp_raw v buf cap_2 xs)
)

noncomputable def vecp_begin_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (v : Int) ,
  (store_vecp v xs)
|--
  (store_vecp v xs)

noncomputable def vecp_begin_which_implies_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (v : Int) ,
  (store_vecp v xs)
|--
  EX buf : Int, EX cap : Int,
  “ (v ≠ (0 : Int)) ” &&
  “ (buf ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (xs))) ” &&
  “ (((@Zlength Int) (xs)) <= cap) ” &&
  “ (4 <= cap) ” &&
  “ (cap <= INT_MAX) ” &&
  “ (vec_alloc_ok sizeof(PTR) cap) ”
  &&  ((&(((v) # struct "vecp_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "vecp_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "vecp_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (ptrArray.full buf ((@Zlength Int) (xs)) xs)
  ** (ptrArray.undef_seg buf ((@Zlength Int) (xs)) cap)
) ∨
(
forall (xs : (List Int)) (v : Int) ,
  (store_vecp v xs)
|--
  EX buf : Int, EX cap : Int,
  “ (v ≠ (0 : Int)) ” &&
  “ (buf ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (xs))) ” &&
  “ (((@Zlength Int) (xs)) <= cap) ” &&
  “ (4 <= cap) ” &&
  “ (cap <= INT_MAX) ” &&
  “ (vec_alloc_ok sizeof(PTR) cap) ”
  &&  ((&(((v) # struct "vecp_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "vecp_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "vecp_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (ptrArray.full buf ((@Zlength Int) (xs)) xs)
  ** (ptrArray.undef_seg buf ((@Zlength Int) (xs)) cap)
)

noncomputable def vecp_size_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (v : Int) (buf : Int) (cap : Int) ,
forall (PreH1 : (v ≠ (0 : Int))) (PreH2 : (buf ≠ (0 : Int))) (PreH3 : ((0 : Int) <= ((@Zlength Int) (xs)))) (PreH4 : (((@Zlength Int) (xs)) <= cap)) (PreH5 : (4 <= cap)) (PreH6 : (cap <= INT_MAX)) (PreH7 : (vec_alloc_ok sizeof(PTR) cap)) ,
  ((&(((v) # struct "vecp_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "vecp_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "vecp_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (ptrArray.full buf ((@Zlength Int) (xs)) xs)
  ** (ptrArray.undef_seg buf ((@Zlength Int) (xs)) cap)
|--
  “ (((@Zlength Int) (xs)) = ((@Zlength Int) (xs))) ”
  &&  (store_vecp v xs)
) ∨
(
forall (xs : (List Int)) (v : Int) (buf : Int) (cap : Int) ,
forall (PreH1 : (cap <= INT_MAX)) (PreH2 : (((@Zlength Int) (xs)) <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (((@Zlength Int) (xs)) >= INT_MIN)) (PreH5 : (v ≠ (0 : Int))) (PreH6 : (buf ≠ (0 : Int))) (PreH7 : ((0 : Int) <= ((@Zlength Int) (xs)))) (PreH8 : (((@Zlength Int) (xs)) <= cap)) (PreH9 : (4 <= cap)) (PreH10 : (cap <= INT_MAX)) (PreH11 : (vec_alloc_ok sizeof(PTR) cap)) ,
  ((&(((v) # struct "vecp_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "vecp_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "vecp_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (ptrArray.full buf ((@Zlength Int) (xs)) xs)
  ** (ptrArray.undef_seg buf ((@Zlength Int) (xs)) cap)
|--
  (store_vecp v xs)
)

noncomputable def vecp_size_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (v : Int) (buf : Int) (cap : Int) ,
forall (PreH1 : (cap <= INT_MAX)) (PreH2 : (((@Zlength Int) (xs)) <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (((@Zlength Int) (xs)) >= INT_MIN)) (PreH5 : (v ≠ (0 : Int))) (PreH6 : (buf ≠ (0 : Int))) (PreH7 : ((0 : Int) <= ((@Zlength Int) (xs)))) (PreH8 : (((@Zlength Int) (xs)) <= cap)) (PreH9 : (4 <= cap)) (PreH10 : (cap <= INT_MAX)) (PreH11 : (vec_alloc_ok sizeof(PTR) cap)) ,
  ((&(((v) # struct "vecp_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "vecp_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "vecp_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (ptrArray.full buf ((@Zlength Int) (xs)) xs)
  ** (ptrArray.undef_seg buf ((@Zlength Int) (xs)) cap)
|--
  (store_vecp v xs)

noncomputable def vecp_size_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (v : Int) ,
  (store_vecp v xs)
|--
  (store_vecp v xs)

noncomputable def vecp_size_which_implies_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (v : Int) ,
  (store_vecp v xs)
|--
  EX buf : Int, EX cap : Int,
  “ (v ≠ (0 : Int)) ” &&
  “ (buf ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (xs))) ” &&
  “ (((@Zlength Int) (xs)) <= cap) ” &&
  “ (4 <= cap) ” &&
  “ (cap <= INT_MAX) ” &&
  “ (vec_alloc_ok sizeof(PTR) cap) ”
  &&  ((&(((v) # struct "vecp_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "vecp_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "vecp_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (ptrArray.full buf ((@Zlength Int) (xs)) xs)
  ** (ptrArray.undef_seg buf ((@Zlength Int) (xs)) cap)
) ∨
(
forall (xs : (List Int)) (v : Int) ,
  (store_vecp v xs)
|--
  EX buf : Int, EX cap : Int,
  “ (v ≠ (0 : Int)) ” &&
  “ (buf ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (xs))) ” &&
  “ (((@Zlength Int) (xs)) <= cap) ” &&
  “ (4 <= cap) ” &&
  “ (cap <= INT_MAX) ” &&
  “ (vec_alloc_ok sizeof(PTR) cap) ”
  &&  ((&(((v) # struct "vecp_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "vecp_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "vecp_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (ptrArray.full buf ((@Zlength Int) (xs)) xs)
  ** (ptrArray.undef_seg buf ((@Zlength Int) (xs)) cap)
)

noncomputable def vecp_resize_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) (k : Int) ,
forall (PreH1 : (v ≠ (0 : Int))) (PreH2 : (buf ≠ (0 : Int))) (PreH3 : ((0 : Int) <= ((@Zlength Int) (xs)))) (PreH4 : (((@Zlength Int) (xs)) <= cap)) (PreH5 : (4 <= cap)) (PreH6 : (cap <= INT_MAX)) (PreH7 : (vec_alloc_ok sizeof(PTR) cap)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= ((@Zlength Int) (xs)))) ,
  ((&(((v) # struct "vecp_t") ->ₛ "size")) # Int |-> (k))
  ** ((&(((v) # struct "vecp_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "vecp_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (ptrArray.full buf ((@Zlength Int) (xs)) xs)
  ** (ptrArray.undef_seg buf ((@Zlength Int) (xs)) cap)
|--
  (vecp_raw v buf cap ((@sublist Int) ((0 : Int)) (k) (xs)))
) ∨
(
forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) (k : Int) ,
forall (PreH1 : (cap <= INT_MAX)) (PreH2 : (k <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (k >= INT_MIN)) (PreH5 : (v ≠ (0 : Int))) (PreH6 : (buf ≠ (0 : Int))) (PreH7 : ((0 : Int) <= ((@Zlength Int) (xs)))) (PreH8 : (((@Zlength Int) (xs)) <= cap)) (PreH9 : (4 <= cap)) (PreH10 : (cap <= INT_MAX)) (PreH11 : (vec_alloc_ok sizeof(PTR) cap)) (PreH12 : ((0 : Int) <= k)) (PreH13 : (k <= ((@Zlength Int) (xs)))) ,
  ((&(((v) # struct "vecp_t") ->ₛ "size")) # Int |-> (k))
  ** ((&(((v) # struct "vecp_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "vecp_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (ptrArray.full buf ((@Zlength Int) (xs)) xs)
  ** (ptrArray.undef_seg buf ((@Zlength Int) (xs)) cap)
|--
  (vecp_raw v buf cap ((@sublist Int) ((0 : Int)) (k) (xs)))
)

noncomputable def vecp_resize_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) (k : Int) ,
forall (PreH1 : (cap <= INT_MAX)) (PreH2 : (k <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (k >= INT_MIN)) (PreH5 : (v ≠ (0 : Int))) (PreH6 : (buf ≠ (0 : Int))) (PreH7 : ((0 : Int) <= ((@Zlength Int) (xs)))) (PreH8 : (((@Zlength Int) (xs)) <= cap)) (PreH9 : (4 <= cap)) (PreH10 : (cap <= INT_MAX)) (PreH11 : (vec_alloc_ok sizeof(PTR) cap)) (PreH12 : ((0 : Int) <= k)) (PreH13 : (k <= ((@Zlength Int) (xs)))) ,
  ((&(((v) # struct "vecp_t") ->ₛ "size")) # Int |-> (k))
  ** ((&(((v) # struct "vecp_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "vecp_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (ptrArray.full buf ((@Zlength Int) (xs)) xs)
  ** (ptrArray.undef_seg buf ((@Zlength Int) (xs)) cap)
|--
  (vecp_raw v buf cap ((@sublist Int) ((0 : Int)) (k) (xs)))

noncomputable def vecp_resize_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) (k : Int) ,
forall (PreH1 : ((0 : Int) <= k)) (PreH2 : (k <= ((@Zlength Int) (xs)))) ,
  (vecp_raw v buf cap xs)
|--
  “ ((0 : Int) <= k) ” &&
  “ (k <= ((@Zlength Int) (xs))) ”
  &&  (vecp_raw v buf cap xs)

noncomputable def vecp_resize_which_implies_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) ,
  (vecp_raw v buf cap xs)
|--
  “ (v ≠ (0 : Int)) ” &&
  “ (buf ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (xs))) ” &&
  “ (((@Zlength Int) (xs)) <= cap) ” &&
  “ (4 <= cap) ” &&
  “ (cap <= INT_MAX) ” &&
  “ (vec_alloc_ok sizeof(PTR) cap) ”
  &&  ((&(((v) # struct "vecp_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "vecp_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "vecp_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (ptrArray.full buf ((@Zlength Int) (xs)) xs)
  ** (ptrArray.undef_seg buf ((@Zlength Int) (xs)) cap)
) ∨
(
forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) ,
  (vecp_raw v buf cap xs)
|--
  “ (vec_alloc_ok sizeof(PTR) cap) ” &&
  “ (cap <= INT_MAX) ” &&
  “ (4 <= cap) ” &&
  “ (((@Zlength Int) (xs)) <= cap) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (xs))) ” &&
  “ (buf ≠ (0 : Int)) ” &&
  “ (v ≠ (0 : Int)) ”
  &&  ((&(((v) # struct "vecp_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "vecp_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "vecp_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (ptrArray.full buf ((@Zlength Int) (xs)) xs)
  ** (ptrArray.undef_seg buf ((@Zlength Int) (xs)) cap)
)

noncomputable def vecp_resize_which_implies_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) ,
  (vecp_raw v buf cap xs)
|--
  “ (vec_alloc_ok sizeof(PTR) cap) ”

noncomputable def vecp_resize_which_implies_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) ,
  (vecp_raw v buf cap xs)
|--
  “ (cap <= INT_MAX) ”

noncomputable def vecp_resize_which_implies_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) ,
  (vecp_raw v buf cap xs)
|--
  “ (4 <= cap) ”

noncomputable def vecp_resize_which_implies_wit_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) ,
  (vecp_raw v buf cap xs)
|--
  “ (((@Zlength Int) (xs)) <= cap) ”

noncomputable def vecp_resize_which_implies_wit_1_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) ,
  (vecp_raw v buf cap xs)
|--
  “ ((0 : Int) <= ((@Zlength Int) (xs))) ”

noncomputable def vecp_resize_which_implies_wit_1_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) ,
  (vecp_raw v buf cap xs)
|--
  “ (buf ≠ (0 : Int)) ”

noncomputable def vecp_resize_which_implies_wit_1_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) ,
  (vecp_raw v buf cap xs)
|--
  “ (v ≠ (0 : Int)) ”

noncomputable def vecp_resize_which_implies_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) ,
  (vecp_raw v buf cap xs)
|--
  ((&(((v) # struct "vecp_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "vecp_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "vecp_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (ptrArray.full buf ((@Zlength Int) (xs)) xs)
  ** (ptrArray.undef_seg buf ((@Zlength Int) (xs)) cap)

noncomputable def vecp_push_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) (e : Int) ,
forall (PreH1 : (((@Zlength Int) (xs)) = cap)) (PreH2 : (v ≠ (0 : Int))) (PreH3 : (buf ≠ (0 : Int))) (PreH4 : ((0 : Int) <= ((@Zlength Int) (xs)))) (PreH5 : (((@Zlength Int) (xs)) <= cap)) (PreH6 : (4 <= cap)) (PreH7 : (cap <= INT_MAX)) (PreH8 : (vec_alloc_ok sizeof(PTR) cap)) (PreH9 : (((@Zlength Int) (xs)) <= cap)) (PreH10 : ((((@Zlength Int) (xs)) = cap) -> (((vec_growth_ok sizeof(PTR) cap) ∧ (cap <= 1073741823)) ∧ ((((2 * cap) + 1) * sizeof(PTR)) <= UINT_MAX)))) ,
  ((( &( "newsize" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((&(((v) # struct "vecp_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "vecp_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "vecp_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (ptrArray.full buf ((@Zlength Int) (xs)) xs)
  ** (ptrArray.undef_seg buf ((@Zlength Int) (xs)) cap)
  ** ((( &( "e" ) )) # Ptr |-> (e))
|--
  “ (((cap * 2) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((cap * 2) + 1)) ”

noncomputable def vecp_push_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) (e : Int) ,
forall (PreH1 : (((@Zlength Int) (xs)) = cap)) (PreH2 : (v ≠ (0 : Int))) (PreH3 : (buf ≠ (0 : Int))) (PreH4 : ((0 : Int) <= ((@Zlength Int) (xs)))) (PreH5 : (((@Zlength Int) (xs)) <= cap)) (PreH6 : (4 <= cap)) (PreH7 : (cap <= INT_MAX)) (PreH8 : (vec_alloc_ok sizeof(PTR) cap)) (PreH9 : (((@Zlength Int) (xs)) <= cap)) (PreH10 : ((((@Zlength Int) (xs)) = cap) -> (((vec_growth_ok sizeof(PTR) cap) ∧ (cap <= 1073741823)) ∧ ((((2 * cap) + 1) * sizeof(PTR)) <= UINT_MAX)))) ,
  ((( &( "newsize" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((&(((v) # struct "vecp_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "vecp_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "vecp_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (ptrArray.full buf ((@Zlength Int) (xs)) xs)
  ** (ptrArray.undef_seg buf ((@Zlength Int) (xs)) cap)
  ** ((( &( "e" ) )) # Ptr |-> (e))
|--
  “ ((cap * 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (cap * 2)) ”

noncomputable def vecp_push_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) (e : Int) ,
forall (PreH1 : (((@Zlength Int) (xs)) = cap)) (PreH2 : (v ≠ (0 : Int))) (PreH3 : (buf ≠ (0 : Int))) (PreH4 : ((0 : Int) <= ((@Zlength Int) (xs)))) (PreH5 : (((@Zlength Int) (xs)) <= cap)) (PreH6 : (4 <= cap)) (PreH7 : (cap <= INT_MAX)) (PreH8 : (vec_alloc_ok sizeof(PTR) cap)) (PreH9 : (((@Zlength Int) (xs)) <= cap)) (PreH10 : ((((@Zlength Int) (xs)) = cap) -> (((vec_growth_ok sizeof(PTR) cap) ∧ (cap <= 1073741823)) ∧ ((((2 * cap) + 1) * sizeof(PTR)) <= UINT_MAX)))) ,
  ((( &( "newsize" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((&(((v) # struct "vecp_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "vecp_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "vecp_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (ptrArray.full buf ((@Zlength Int) (xs)) xs)
  ** (ptrArray.undef_seg buf ((@Zlength Int) (xs)) cap)
  ** ((( &( "e" ) )) # Ptr |-> (e))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def vecp_push_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) (e : Int) ,
forall (PreH1 : (((@Zlength Int) (xs)) = cap)) (PreH2 : (v ≠ (0 : Int))) (PreH3 : (buf ≠ (0 : Int))) (PreH4 : ((0 : Int) <= ((@Zlength Int) (xs)))) (PreH5 : (((@Zlength Int) (xs)) <= cap)) (PreH6 : (4 <= cap)) (PreH7 : (cap <= INT_MAX)) (PreH8 : (vec_alloc_ok sizeof(PTR) cap)) (PreH9 : (((@Zlength Int) (xs)) <= cap)) (PreH10 : ((((@Zlength Int) (xs)) = cap) -> (((vec_growth_ok sizeof(PTR) cap) ∧ (cap <= 1073741823)) ∧ ((((2 * cap) + 1) * sizeof(PTR)) <= UINT_MAX)))) ,
  ((( &( "newsize" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((&(((v) # struct "vecp_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "vecp_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "vecp_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (ptrArray.full buf ((@Zlength Int) (xs)) xs)
  ** (ptrArray.undef_seg buf ((@Zlength Int) (xs)) cap)
  ** ((( &( "e" ) )) # Ptr |-> (e))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def vecp_push_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) (e : Int) (curbuf : Int) (curcap : Int) ,
forall (PreH1 : (v ≠ (0 : Int))) (PreH2 : (curbuf ≠ (0 : Int))) (PreH3 : (4 <= curcap)) (PreH4 : (curcap <= INT_MAX)) (PreH5 : (vec_alloc_ok sizeof(PTR) curcap)) (PreH6 : (((@Zlength Int) (xs)) <= cap)) (PreH7 : (((@Zlength Int) (xs)) < curcap)) (PreH8 : ((((@Zlength Int) (xs)) < cap) -> ((curbuf = buf) ∧ (curcap = cap)))) (PreH9 : ((((@Zlength Int) (xs)) = cap) -> (curcap = ((2 * cap) + 1)))) ,
  (ptrArray.full curbuf (((@Zlength Int) (xs)) + 1) (xs ++ (e :: (@List.nil Int))))
  ** (ptrArray.undef_seg curbuf (((@Zlength Int) (xs)) + 1) curcap)
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((&(((v) # struct "vecp_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "vecp_t") ->ₛ "cap")) # Int |-> (curcap))
  ** ((&(((v) # struct "vecp_t") ->ₛ "ptr")) # Ptr |-> (curbuf))
  ** ((( &( "e" ) )) # Ptr |-> (e))
|--
  “ ((((@Zlength Int) (xs)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((@Zlength Int) (xs)) + 1)) ”

noncomputable def vecp_push_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) (e : Int) (curbuf : Int) (curcap : Int) ,
forall (PreH1 : (v ≠ (0 : Int))) (PreH2 : (curbuf ≠ (0 : Int))) (PreH3 : (4 <= curcap)) (PreH4 : (curcap <= INT_MAX)) (PreH5 : (vec_alloc_ok sizeof(PTR) curcap)) (PreH6 : (((@Zlength Int) (xs)) <= cap)) (PreH7 : (((@Zlength Int) (xs)) < curcap)) (PreH8 : ((((@Zlength Int) (xs)) < cap) -> ((curbuf = buf) ∧ (curcap = cap)))) (PreH9 : ((((@Zlength Int) (xs)) = cap) -> (curcap = ((2 * cap) + 1)))) ,
  (ptrArray.full curbuf (((@Zlength Int) (xs)) + 1) (xs ++ (e :: (@List.nil Int))))
  ** (ptrArray.undef_seg curbuf (((@Zlength Int) (xs)) + 1) curcap)
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((&(((v) # struct "vecp_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "vecp_t") ->ₛ "cap")) # Int |-> (curcap))
  ** ((&(((v) # struct "vecp_t") ->ₛ "ptr")) # Ptr |-> (curbuf))
  ** ((( &( "e" ) )) # Ptr |-> (e))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def vecp_push_entail_wit_1_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (vec_alloc_ok sizeof(PTR) ((cap * 2) + 1))) (PreH3 : (((@Zlength Int) (xs)) = cap)) (PreH4 : (v ≠ (0 : Int))) (PreH5 : (buf ≠ (0 : Int))) (PreH6 : ((0 : Int) <= ((@Zlength Int) (xs)))) (PreH7 : (((@Zlength Int) (xs)) <= cap)) (PreH8 : (4 <= cap)) (PreH9 : (cap <= INT_MAX)) (PreH10 : (vec_alloc_ok sizeof(PTR) cap)) (PreH11 : (((@Zlength Int) (xs)) <= cap)) (PreH12 : ((((@Zlength Int) (xs)) = cap) -> (((vec_growth_ok sizeof(PTR) cap) ∧ (cap <= 1073741823)) ∧ ((((2 * cap) + 1) * sizeof(PTR)) <= UINT_MAX)))) ,
  (ptrArray.full retval ((@Zlength Int) (xs)) xs)
  ** (ptrArray.undef_seg retval ((@Zlength Int) (xs)) ((cap * 2) + 1))
  ** ((&(((v) # struct "vecp_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "vecp_t") ->ₛ "cap")) # Int |-> (((cap * 2) + 1)))
  ** ((&(((v) # struct "vecp_t") ->ₛ "ptr")) # Ptr |-> (retval))
|--
  EX curbuf : Int, EX curcap : Int,
  “ (v ≠ (0 : Int)) ” &&
  “ (curbuf ≠ (0 : Int)) ” &&
  “ (4 <= curcap) ” &&
  “ (curcap <= INT_MAX) ” &&
  “ (vec_alloc_ok sizeof(PTR) curcap) ” &&
  “ (((@Zlength Int) (xs)) <= cap) ” &&
  “ (((@Zlength Int) (xs)) < curcap) ” &&
  “ ((((@Zlength Int) (xs)) < cap) -> ((curbuf = buf) ∧ (curcap = cap))) ” &&
  “ ((((@Zlength Int) (xs)) = cap) -> (curcap = ((2 * cap) + 1))) ”
  &&  ((&(((v) # struct "vecp_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "vecp_t") ->ₛ "cap")) # Int |-> (curcap))
  ** ((&(((v) # struct "vecp_t") ->ₛ "ptr")) # Ptr |-> (curbuf))
  ** (ptrArray.full curbuf ((@Zlength Int) (xs)) xs)
  ** (ptrArray.undef_seg curbuf ((@Zlength Int) (xs)) curcap)

noncomputable def vecp_push_entail_wit_1_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) ,
forall (PreH1 : (((@Zlength Int) (xs)) ≠ cap)) (PreH2 : (v ≠ (0 : Int))) (PreH3 : (buf ≠ (0 : Int))) (PreH4 : ((0 : Int) <= ((@Zlength Int) (xs)))) (PreH5 : (((@Zlength Int) (xs)) <= cap)) (PreH6 : (4 <= cap)) (PreH7 : (cap <= INT_MAX)) (PreH8 : (vec_alloc_ok sizeof(PTR) cap)) (PreH9 : (((@Zlength Int) (xs)) <= cap)) (PreH10 : ((((@Zlength Int) (xs)) = cap) -> (((vec_growth_ok sizeof(PTR) cap) ∧ (cap <= 1073741823)) ∧ ((((2 * cap) + 1) * sizeof(PTR)) <= UINT_MAX)))) ,
  ((&(((v) # struct "vecp_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "vecp_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "vecp_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (ptrArray.full buf ((@Zlength Int) (xs)) xs)
  ** (ptrArray.undef_seg buf ((@Zlength Int) (xs)) cap)
|--
  EX curbuf : Int, EX curcap : Int,
  “ (v ≠ (0 : Int)) ” &&
  “ (curbuf ≠ (0 : Int)) ” &&
  “ (4 <= curcap) ” &&
  “ (curcap <= INT_MAX) ” &&
  “ (vec_alloc_ok sizeof(PTR) curcap) ” &&
  “ (((@Zlength Int) (xs)) <= cap) ” &&
  “ (((@Zlength Int) (xs)) < curcap) ” &&
  “ ((((@Zlength Int) (xs)) < cap) -> ((curbuf = buf) ∧ (curcap = cap))) ” &&
  “ ((((@Zlength Int) (xs)) = cap) -> (curcap = ((2 * cap) + 1))) ”
  &&  ((&(((v) # struct "vecp_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "vecp_t") ->ₛ "cap")) # Int |-> (curcap))
  ** ((&(((v) # struct "vecp_t") ->ₛ "ptr")) # Ptr |-> (curbuf))
  ** (ptrArray.full curbuf ((@Zlength Int) (xs)) xs)
  ** (ptrArray.undef_seg curbuf ((@Zlength Int) (xs)) curcap)
) ∨
(
forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) ,
forall (PreH1 : (((@Zlength Int) (xs)) ≠ cap)) (PreH2 : (v ≠ (0 : Int))) (PreH3 : (buf ≠ (0 : Int))) (PreH4 : ((0 : Int) <= ((@Zlength Int) (xs)))) (PreH5 : (((@Zlength Int) (xs)) <= cap)) (PreH6 : (4 <= cap)) (PreH7 : (cap <= INT_MAX)) (PreH8 : (vec_alloc_ok sizeof(PTR) cap)) (PreH9 : (((@Zlength Int) (xs)) <= cap)) (PreH10 : ((((@Zlength Int) (xs)) = cap) -> (((vec_growth_ok sizeof(PTR) cap) ∧ (cap <= 1073741823)) ∧ ((((2 * cap) + 1) * sizeof(PTR)) <= UINT_MAX)))) ,
  TT && emp 
|--
  “ ((((@Zlength Int) (xs)) < cap) -> ((buf = buf) ∧ (cap = cap))) ” &&
  “ (((@Zlength Int) (xs)) < cap) ”
  &&  emp
)

noncomputable def vecp_push_entail_wit_1_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) ,
forall (PreH1 : (((@Zlength Int) (xs)) ≠ cap)) (PreH2 : (v ≠ (0 : Int))) (PreH3 : (buf ≠ (0 : Int))) (PreH4 : ((0 : Int) <= ((@Zlength Int) (xs)))) (PreH5 : (((@Zlength Int) (xs)) <= cap)) (PreH6 : (4 <= cap)) (PreH7 : (cap <= INT_MAX)) (PreH8 : (vec_alloc_ok sizeof(PTR) cap)) (PreH9 : (((@Zlength Int) (xs)) <= cap)) (PreH10 : ((((@Zlength Int) (xs)) = cap) -> (((vec_growth_ok sizeof(PTR) cap) ∧ (cap <= 1073741823)) ∧ ((((2 * cap) + 1) * sizeof(PTR)) <= UINT_MAX)))) ,
  ((((@Zlength Int) (xs)) < cap) -> ((buf = buf) ∧ (cap = cap)))

noncomputable def vecp_push_entail_wit_1_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) ,
forall (PreH1 : (((@Zlength Int) (xs)) ≠ cap)) (PreH2 : (v ≠ (0 : Int))) (PreH3 : (buf ≠ (0 : Int))) (PreH4 : ((0 : Int) <= ((@Zlength Int) (xs)))) (PreH5 : (((@Zlength Int) (xs)) <= cap)) (PreH6 : (4 <= cap)) (PreH7 : (cap <= INT_MAX)) (PreH8 : (vec_alloc_ok sizeof(PTR) cap)) (PreH9 : (((@Zlength Int) (xs)) <= cap)) (PreH10 : ((((@Zlength Int) (xs)) = cap) -> (((vec_growth_ok sizeof(PTR) cap) ∧ (cap <= 1073741823)) ∧ ((((2 * cap) + 1) * sizeof(PTR)) <= UINT_MAX)))) ,
  (((@Zlength Int) (xs)) < cap)

noncomputable def vecp_push_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) (e : Int) (curbuf : Int) (curcap : Int) (curbuf_2 : Int) (curcap_2 : Int) ,
forall (PreH1 : (vec_push_result ((@Zlength Int) (xs)) buf cap curbuf_2 curcap_2)) (PreH2 : (v ≠ (0 : Int))) (PreH3 : (curbuf ≠ (0 : Int))) (PreH4 : (4 <= curcap)) (PreH5 : (curcap <= INT_MAX)) (PreH6 : (vec_alloc_ok sizeof(PTR) curcap)) (PreH7 : (((@Zlength Int) (xs)) <= cap)) (PreH8 : (((@Zlength Int) (xs)) < curcap)) (PreH9 : ((((@Zlength Int) (xs)) < cap) -> ((curbuf = buf) ∧ (curcap = cap)))) (PreH10 : ((((@Zlength Int) (xs)) = cap) -> (curcap = ((2 * cap) + 1)))) ,
  (vecp_raw v curbuf_2 curcap_2 (xs ++ (e :: (@List.nil Int))))
|--
  EX buf2 : Int, EX cap2 : Int,
  “ (vec_push_result ((@Zlength Int) (xs)) buf cap buf2 cap2) ”
  &&  (vecp_raw v buf2 cap2 (xs ++ (e :: (@List.nil Int))))

noncomputable def vecp_push_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) ,
forall (PreH1 : (((@Zlength Int) (xs)) <= cap)) (PreH2 : ((((@Zlength Int) (xs)) = cap) -> (((vec_growth_ok sizeof(PTR) cap) ∧ (cap <= 1073741823)) ∧ ((((2 * cap) + 1) * sizeof(PTR)) <= UINT_MAX)))) ,
  (vecp_raw v buf cap xs)
|--
  “ (((@Zlength Int) (xs)) <= cap) ” &&
  “ ((((@Zlength Int) (xs)) = cap) -> (((vec_growth_ok sizeof(PTR) cap) ∧ (cap <= 1073741823)) ∧ ((((2 * cap) + 1) * sizeof(PTR)) <= UINT_MAX))) ”
  &&  (vecp_raw v buf cap xs)

noncomputable def vecp_push_partial_solve_wit_2_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) (e : Int) ,
forall (PreH1 : (((@Zlength Int) (xs)) = cap)) (PreH2 : (v ≠ (0 : Int))) (PreH3 : (buf ≠ (0 : Int))) (PreH4 : ((0 : Int) <= ((@Zlength Int) (xs)))) (PreH5 : (((@Zlength Int) (xs)) <= cap)) (PreH6 : (4 <= cap)) (PreH7 : (cap <= INT_MAX)) (PreH8 : (vec_alloc_ok sizeof(PTR) cap)) (PreH9 : (((@Zlength Int) (xs)) <= cap)) (PreH10 : ((((@Zlength Int) (xs)) = cap) -> (((vec_growth_ok sizeof(PTR) cap) ∧ (cap <= 1073741823)) ∧ ((((2 * cap) + 1) * sizeof(PTR)) <= UINT_MAX)))) ,
  ((( &( "newsize" ) )) # Int |-> (((cap * 2) + 1)))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((&(((v) # struct "vecp_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "vecp_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "vecp_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (ptrArray.full buf ((@Zlength Int) (xs)) xs)
  ** (ptrArray.undef_seg buf ((@Zlength Int) (xs)) cap)
  ** ((( &( "e" ) )) # Ptr |-> (e))
|--
  “ (vec_alloc_ok sizeof(PTR) ((cap * 2) + 1)) ”
) ∨
(
forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) (e : Int) ,
forall (PreH1 : (cap <= INT_MAX)) (PreH2 : (((@Zlength Int) (xs)) <= INT_MAX)) (PreH3 : (((cap * 2) + 1) <= INT_MAX)) (PreH4 : (cap >= INT_MIN)) (PreH5 : (((@Zlength Int) (xs)) >= INT_MIN)) (PreH6 : (((cap * 2) + 1) >= INT_MIN)) (PreH7 : (((@Zlength Int) (xs)) = cap)) (PreH8 : (v ≠ (0 : Int))) (PreH9 : (buf ≠ (0 : Int))) (PreH10 : ((0 : Int) <= ((@Zlength Int) (xs)))) (PreH11 : (((@Zlength Int) (xs)) <= cap)) (PreH12 : (4 <= cap)) (PreH13 : (cap <= INT_MAX)) (PreH14 : (vec_alloc_ok sizeof(PTR) cap)) (PreH15 : (((@Zlength Int) (xs)) <= cap)) (PreH16 : ((((@Zlength Int) (xs)) = cap) -> (((vec_growth_ok sizeof(PTR) cap) ∧ (cap <= 1073741823)) ∧ ((((2 * cap) + 1) * sizeof(PTR)) <= UINT_MAX)))) ,
  ((( &( "newsize" ) )) # Int |-> (((cap * 2) + 1)))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((&(((v) # struct "vecp_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "vecp_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "vecp_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (ptrArray.full buf ((@Zlength Int) (xs)) xs)
  ** ((( &( "e" ) )) # Ptr |-> (e))
|--
  “ (vec_alloc_ok sizeof(PTR) ((cap * 2) + 1)) ”
)

noncomputable def vecp_push_partial_solve_wit_2_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) (e : Int) ,
forall (PreH1 : (cap <= INT_MAX)) (PreH2 : (((@Zlength Int) (xs)) <= INT_MAX)) (PreH3 : (((cap * 2) + 1) <= INT_MAX)) (PreH4 : (cap >= INT_MIN)) (PreH5 : (((@Zlength Int) (xs)) >= INT_MIN)) (PreH6 : (((cap * 2) + 1) >= INT_MIN)) (PreH7 : (((@Zlength Int) (xs)) = cap)) (PreH8 : (v ≠ (0 : Int))) (PreH9 : (buf ≠ (0 : Int))) (PreH10 : ((0 : Int) <= ((@Zlength Int) (xs)))) (PreH11 : (((@Zlength Int) (xs)) <= cap)) (PreH12 : (4 <= cap)) (PreH13 : (cap <= INT_MAX)) (PreH14 : (vec_alloc_ok sizeof(PTR) cap)) (PreH15 : (((@Zlength Int) (xs)) <= cap)) (PreH16 : ((((@Zlength Int) (xs)) = cap) -> (((vec_growth_ok sizeof(PTR) cap) ∧ (cap <= 1073741823)) ∧ ((((2 * cap) + 1) * sizeof(PTR)) <= UINT_MAX)))) ,
  ((( &( "newsize" ) )) # Int |-> (((cap * 2) + 1)))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((&(((v) # struct "vecp_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "vecp_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "vecp_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (ptrArray.full buf ((@Zlength Int) (xs)) xs)
  ** ((( &( "e" ) )) # Ptr |-> (e))
|--
  “ (vec_alloc_ok sizeof(PTR) ((cap * 2) + 1)) ”

noncomputable def vecp_push_partial_solve_wit_2_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) ,
forall (PreH1 : (((@Zlength Int) (xs)) = cap)) (PreH2 : (v ≠ (0 : Int))) (PreH3 : (buf ≠ (0 : Int))) (PreH4 : ((0 : Int) <= ((@Zlength Int) (xs)))) (PreH5 : (((@Zlength Int) (xs)) <= cap)) (PreH6 : (4 <= cap)) (PreH7 : (cap <= INT_MAX)) (PreH8 : (vec_alloc_ok sizeof(PTR) cap)) (PreH9 : (((@Zlength Int) (xs)) <= cap)) (PreH10 : ((((@Zlength Int) (xs)) = cap) -> (((vec_growth_ok sizeof(PTR) cap) ∧ (cap <= 1073741823)) ∧ ((((2 * cap) + 1) * sizeof(PTR)) <= UINT_MAX)))) ,
  ((&(((v) # struct "vecp_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "vecp_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "vecp_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (ptrArray.full buf ((@Zlength Int) (xs)) xs)
  ** (ptrArray.undef_seg buf ((@Zlength Int) (xs)) cap)
|--
  “ ((0 : Int) <= ((@Zlength Int) (xs))) ” &&
  “ (((@Zlength Int) (xs)) <= cap) ” &&
  “ (cap <= ((cap * 2) + 1)) ” &&
  “ ((((cap * 2) + 1) * sizeof(PTR)) <= UINT_MAX) ” &&
  “ ((sizeof(PTR) * ((cap * 2) + 1)) = (((cap * 2) + 1) * sizeof(PTR))) ” &&
  “ (vec_alloc_ok sizeof(PTR) ((cap * 2) + 1)) ” &&
  “ (((@Zlength Int) (xs)) = cap) ” &&
  “ (v ≠ (0 : Int)) ” &&
  “ (buf ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (xs))) ” &&
  “ (((@Zlength Int) (xs)) <= cap) ” &&
  “ (4 <= cap) ” &&
  “ (cap <= INT_MAX) ” &&
  “ (vec_alloc_ok sizeof(PTR) cap) ” &&
  “ (((@Zlength Int) (xs)) <= cap) ” &&
  “ ((((@Zlength Int) (xs)) = cap) -> (((vec_growth_ok sizeof(PTR) cap) ∧ (cap <= 1073741823)) ∧ ((((2 * cap) + 1) * sizeof(PTR)) <= UINT_MAX))) ”
  &&  (ptrArray.full buf ((@Zlength Int) (xs)) xs)
  ** (ptrArray.undef_seg buf ((@Zlength Int) (xs)) cap)
  ** ((&(((v) # struct "vecp_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "vecp_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "vecp_t") ->ₛ "ptr")) # Ptr |-> (buf))

noncomputable def vecp_push_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  vecp_push_partial_solve_wit_2_pure (programVariables := programVariables) -> vecp_push_partial_solve_wit_2_aux (programVariables := programVariables)

noncomputable def vecp_push_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) (curbuf : Int) (curcap : Int) ,
forall (PreH1 : (v ≠ (0 : Int))) (PreH2 : (curbuf ≠ (0 : Int))) (PreH3 : (4 <= curcap)) (PreH4 : (curcap <= INT_MAX)) (PreH5 : (vec_alloc_ok sizeof(PTR) curcap)) (PreH6 : (((@Zlength Int) (xs)) <= cap)) (PreH7 : (((@Zlength Int) (xs)) < curcap)) (PreH8 : ((((@Zlength Int) (xs)) < cap) -> ((curbuf = buf) ∧ (curcap = cap)))) (PreH9 : ((((@Zlength Int) (xs)) = cap) -> (curcap = ((2 * cap) + 1)))) ,
  ((&(((v) # struct "vecp_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "vecp_t") ->ₛ "cap")) # Int |-> (curcap))
  ** ((&(((v) # struct "vecp_t") ->ₛ "ptr")) # Ptr |-> (curbuf))
  ** (ptrArray.full curbuf ((@Zlength Int) (xs)) xs)
  ** (ptrArray.undef_seg curbuf ((@Zlength Int) (xs)) curcap)
|--
  “ (v ≠ (0 : Int)) ” &&
  “ (curbuf ≠ (0 : Int)) ” &&
  “ (4 <= curcap) ” &&
  “ (curcap <= INT_MAX) ” &&
  “ (vec_alloc_ok sizeof(PTR) curcap) ” &&
  “ (((@Zlength Int) (xs)) <= cap) ” &&
  “ (((@Zlength Int) (xs)) < curcap) ” &&
  “ ((((@Zlength Int) (xs)) < cap) -> ((curbuf = buf) ∧ (curcap = cap))) ” &&
  “ ((((@Zlength Int) (xs)) = cap) -> (curcap = ((2 * cap) + 1))) ”
  &&  (((curbuf + (((@Zlength Int) (xs)) * sizeof(PTR)))) # Ptr |->_)
  ** (ptrArray.undef_seg curbuf (((@Zlength Int) (xs)) + 1) curcap)
  ** ((&(((v) # struct "vecp_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "vecp_t") ->ₛ "cap")) # Int |-> (curcap))
  ** ((&(((v) # struct "vecp_t") ->ₛ "ptr")) # Ptr |-> (curbuf))
  ** (ptrArray.full curbuf ((@Zlength Int) (xs)) xs)

noncomputable def vecp_push_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) (e : Int) (curbuf : Int) (curcap : Int) ,
forall (PreH1 : (v ≠ (0 : Int))) (PreH2 : (curbuf ≠ (0 : Int))) (PreH3 : (4 <= curcap)) (PreH4 : (curcap <= INT_MAX)) (PreH5 : (vec_alloc_ok sizeof(PTR) curcap)) (PreH6 : (((@Zlength Int) (xs)) <= cap)) (PreH7 : (((@Zlength Int) (xs)) < curcap)) (PreH8 : ((((@Zlength Int) (xs)) < cap) -> ((curbuf = buf) ∧ (curcap = cap)))) (PreH9 : ((((@Zlength Int) (xs)) = cap) -> (curcap = ((2 * cap) + 1)))) ,
  (ptrArray.full curbuf (((@Zlength Int) (xs)) + 1) (xs ++ (e :: (@List.nil Int))))
  ** (ptrArray.undef_seg curbuf (((@Zlength Int) (xs)) + 1) curcap)
  ** ((&(((v) # struct "vecp_t") ->ₛ "size")) # Int |-> ((((@Zlength Int) (xs)) + 1)))
  ** ((&(((v) # struct "vecp_t") ->ₛ "cap")) # Int |-> (curcap))
  ** ((&(((v) # struct "vecp_t") ->ₛ "ptr")) # Ptr |-> (curbuf))
|--
  “ (v ≠ (0 : Int)) ” &&
  “ (curbuf ≠ (0 : Int)) ” &&
  “ (4 <= curcap) ” &&
  “ (curcap <= INT_MAX) ” &&
  “ (vec_alloc_ok sizeof(PTR) curcap) ” &&
  “ (((@Zlength Int) (xs)) <= cap) ” &&
  “ (((@Zlength Int) (xs)) < curcap) ” &&
  “ ((((@Zlength Int) (xs)) < cap) -> ((curbuf = buf) ∧ (curcap = cap))) ” &&
  “ ((((@Zlength Int) (xs)) = cap) -> (curcap = ((2 * cap) + 1))) ” &&
  “ (v ≠ (0 : Int)) ” &&
  “ (curbuf ≠ (0 : Int)) ” &&
  “ (4 <= curcap) ” &&
  “ (curcap <= INT_MAX) ” &&
  “ (vec_alloc_ok sizeof(PTR) curcap) ” &&
  “ (((@Zlength Int) (xs)) <= cap) ” &&
  “ (((@Zlength Int) (xs)) < curcap) ” &&
  “ ((((@Zlength Int) (xs)) < cap) -> ((curbuf = buf) ∧ (curcap = cap))) ” &&
  “ ((((@Zlength Int) (xs)) = cap) -> (curcap = ((2 * cap) + 1))) ”
  &&  ((&(((v) # struct "vecp_t") ->ₛ "size")) # Int |-> ((((@Zlength Int) (xs)) + 1)))
  ** ((&(((v) # struct "vecp_t") ->ₛ "cap")) # Int |-> (curcap))
  ** ((&(((v) # struct "vecp_t") ->ₛ "ptr")) # Ptr |-> (curbuf))
  ** (ptrArray.full curbuf (((@Zlength Int) (xs)) + 1) (xs ++ (e :: (@List.nil Int))))
  ** (ptrArray.undef_seg curbuf (((@Zlength Int) (xs)) + 1) curcap)

noncomputable def vecp_push_which_implies_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) ,
  (vecp_raw v buf cap xs)
|--
  “ (v ≠ (0 : Int)) ” &&
  “ (buf ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (xs))) ” &&
  “ (((@Zlength Int) (xs)) <= cap) ” &&
  “ (4 <= cap) ” &&
  “ (cap <= INT_MAX) ” &&
  “ (vec_alloc_ok sizeof(PTR) cap) ”
  &&  ((&(((v) # struct "vecp_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "vecp_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "vecp_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (ptrArray.full buf ((@Zlength Int) (xs)) xs)
  ** (ptrArray.undef_seg buf ((@Zlength Int) (xs)) cap)
) ∨
(
forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) ,
  (vecp_raw v buf cap xs)
|--
  “ (vec_alloc_ok sizeof(PTR) cap) ” &&
  “ (cap <= INT_MAX) ” &&
  “ (4 <= cap) ” &&
  “ (((@Zlength Int) (xs)) <= cap) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (xs))) ” &&
  “ (buf ≠ (0 : Int)) ” &&
  “ (v ≠ (0 : Int)) ”
  &&  ((&(((v) # struct "vecp_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "vecp_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "vecp_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (ptrArray.full buf ((@Zlength Int) (xs)) xs)
  ** (ptrArray.undef_seg buf ((@Zlength Int) (xs)) cap)
)

noncomputable def vecp_push_which_implies_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) ,
  (vecp_raw v buf cap xs)
|--
  “ (vec_alloc_ok sizeof(PTR) cap) ”

noncomputable def vecp_push_which_implies_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) ,
  (vecp_raw v buf cap xs)
|--
  “ (cap <= INT_MAX) ”

noncomputable def vecp_push_which_implies_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) ,
  (vecp_raw v buf cap xs)
|--
  “ (4 <= cap) ”

noncomputable def vecp_push_which_implies_wit_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) ,
  (vecp_raw v buf cap xs)
|--
  “ (((@Zlength Int) (xs)) <= cap) ”

noncomputable def vecp_push_which_implies_wit_1_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) ,
  (vecp_raw v buf cap xs)
|--
  “ ((0 : Int) <= ((@Zlength Int) (xs))) ”

noncomputable def vecp_push_which_implies_wit_1_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) ,
  (vecp_raw v buf cap xs)
|--
  “ (buf ≠ (0 : Int)) ”

noncomputable def vecp_push_which_implies_wit_1_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) ,
  (vecp_raw v buf cap xs)
|--
  “ (v ≠ (0 : Int)) ”

noncomputable def vecp_push_which_implies_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) ,
  (vecp_raw v buf cap xs)
|--
  ((&(((v) # struct "vecp_t") ->ₛ "size")) # Int |-> (((@Zlength Int) (xs))))
  ** ((&(((v) # struct "vecp_t") ->ₛ "cap")) # Int |-> (cap))
  ** ((&(((v) # struct "vecp_t") ->ₛ "ptr")) # Ptr |-> (buf))
  ** (ptrArray.full buf ((@Zlength Int) (xs)) xs)
  ** (ptrArray.undef_seg buf ((@Zlength Int) (xs)) cap)

noncomputable def vecp_push_which_implies_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) (curbuf : Int) (curcap : Int) (e : Int) ,
forall (PreH1 : (v ≠ (0 : Int))) (PreH2 : (curbuf ≠ (0 : Int))) (PreH3 : (4 <= curcap)) (PreH4 : (curcap <= INT_MAX)) (PreH5 : (vec_alloc_ok sizeof(PTR) curcap)) (PreH6 : (((@Zlength Int) (xs)) <= cap)) (PreH7 : (((@Zlength Int) (xs)) < curcap)) (PreH8 : ((((@Zlength Int) (xs)) < cap) -> ((curbuf = buf) ∧ (curcap = cap)))) (PreH9 : ((((@Zlength Int) (xs)) = cap) -> (curcap = ((2 * cap) + 1)))) ,
  ((&(((v) # struct "vecp_t") ->ₛ "size")) # Int |-> ((((@Zlength Int) (xs)) + 1)))
  ** ((&(((v) # struct "vecp_t") ->ₛ "cap")) # Int |-> (curcap))
  ** ((&(((v) # struct "vecp_t") ->ₛ "ptr")) # Ptr |-> (curbuf))
  ** (ptrArray.full curbuf (((@Zlength Int) (xs)) + 1) (xs ++ (e :: (@List.nil Int))))
  ** (ptrArray.undef_seg curbuf (((@Zlength Int) (xs)) + 1) curcap)
|--
  EX curbuf_2 : Int, EX curcap_2 : Int,
  “ (vec_push_result ((@Zlength Int) (xs)) buf cap curbuf_2 curcap_2) ”
  &&  (vecp_raw v curbuf_2 curcap_2 (xs ++ (e :: (@List.nil Int))))
) ∨
(
forall (xs : (List Int)) (buf : Int) (cap : Int) (v : Int) (curbuf : Int) (curcap : Int) (e : Int) ,
forall (PreH1 : (curcap <= INT_MAX)) (PreH2 : ((((@Zlength Int) (xs)) + 1) <= INT_MAX)) (PreH3 : (curcap >= INT_MIN)) (PreH4 : ((((@Zlength Int) (xs)) + 1) >= INT_MIN)) (PreH5 : (v ≠ (0 : Int))) (PreH6 : (curbuf ≠ (0 : Int))) (PreH7 : (4 <= curcap)) (PreH8 : (curcap <= INT_MAX)) (PreH9 : (vec_alloc_ok sizeof(PTR) curcap)) (PreH10 : (((@Zlength Int) (xs)) <= cap)) (PreH11 : (((@Zlength Int) (xs)) < curcap)) (PreH12 : ((((@Zlength Int) (xs)) < cap) -> ((curbuf = buf) ∧ (curcap = cap)))) (PreH13 : ((((@Zlength Int) (xs)) = cap) -> (curcap = ((2 * cap) + 1)))) ,
  ((&(((v) # struct "vecp_t") ->ₛ "size")) # Int |-> ((((@Zlength Int) (xs)) + 1)))
  ** ((&(((v) # struct "vecp_t") ->ₛ "cap")) # Int |-> (curcap))
  ** ((&(((v) # struct "vecp_t") ->ₛ "ptr")) # Ptr |-> (curbuf))
  ** (ptrArray.full curbuf (((@Zlength Int) (xs)) + 1) (xs ++ (e :: (@List.nil Int))))
  ** (ptrArray.undef_seg curbuf (((@Zlength Int) (xs)) + 1) curcap)
|--
  EX curbuf_2 : Int, EX curcap_2 : Int,
  “ (vec_push_result ((@Zlength Int) (xs)) buf cap curbuf_2 curcap_2) ”
  &&  (vecp_raw v curbuf_2 curcap_2 (xs ++ (e :: (@List.nil Int))))
)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_veci_new_safety_wit_1 : veci_new_safety_wit_1 (programVariables := programVariables)
  proof_of_veci_new_safety_wit_2 : veci_new_safety_wit_2 (programVariables := programVariables)
  proof_of_veci_new_partial_solve_wit_1 : veci_new_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_veci_new_partial_solve_wit_2 : veci_new_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_veci_delete_partial_solve_wit_1 : veci_delete_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_veci_delete_partial_solve_wit_2 : veci_delete_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_veci_begin_partial_solve_wit_1 : veci_begin_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_veci_size_partial_solve_wit_1 : veci_size_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_veci_resize_partial_solve_wit_1 : veci_resize_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_veci_push_safety_wit_1 : veci_push_safety_wit_1 (programVariables := programVariables)
  proof_of_veci_push_safety_wit_2 : veci_push_safety_wit_2 (programVariables := programVariables)
  proof_of_veci_push_safety_wit_3 : veci_push_safety_wit_3 (programVariables := programVariables)
  proof_of_veci_push_safety_wit_4 : veci_push_safety_wit_4 (programVariables := programVariables)
  proof_of_veci_push_safety_wit_5 : veci_push_safety_wit_5 (programVariables := programVariables)
  proof_of_veci_push_safety_wit_6 : veci_push_safety_wit_6 (programVariables := programVariables)
  proof_of_veci_push_entail_wit_1_1 : veci_push_entail_wit_1_1 (programVariables := programVariables)
  proof_of_veci_push_return_wit_1 : veci_push_return_wit_1 (programVariables := programVariables)
  proof_of_veci_push_partial_solve_wit_1 : veci_push_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_veci_push_partial_solve_wit_2 : veci_push_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_veci_push_partial_solve_wit_3 : veci_push_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_veci_push_partial_solve_wit_4 : veci_push_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_vecp_new_safety_wit_1 : vecp_new_safety_wit_1 (programVariables := programVariables)
  proof_of_vecp_new_safety_wit_2 : vecp_new_safety_wit_2 (programVariables := programVariables)
  proof_of_vecp_new_partial_solve_wit_1 : vecp_new_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_vecp_new_partial_solve_wit_2 : vecp_new_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_vecp_delete_partial_solve_wit_1 : vecp_delete_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_vecp_delete_partial_solve_wit_2 : vecp_delete_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_vecp_begin_partial_solve_wit_1 : vecp_begin_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_vecp_size_partial_solve_wit_1 : vecp_size_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_vecp_resize_partial_solve_wit_1 : vecp_resize_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_vecp_push_safety_wit_1 : vecp_push_safety_wit_1 (programVariables := programVariables)
  proof_of_vecp_push_safety_wit_2 : vecp_push_safety_wit_2 (programVariables := programVariables)
  proof_of_vecp_push_safety_wit_3 : vecp_push_safety_wit_3 (programVariables := programVariables)
  proof_of_vecp_push_safety_wit_4 : vecp_push_safety_wit_4 (programVariables := programVariables)
  proof_of_vecp_push_safety_wit_5 : vecp_push_safety_wit_5 (programVariables := programVariables)
  proof_of_vecp_push_safety_wit_6 : vecp_push_safety_wit_6 (programVariables := programVariables)
  proof_of_vecp_push_entail_wit_1_1 : vecp_push_entail_wit_1_1 (programVariables := programVariables)
  proof_of_vecp_push_return_wit_1 : vecp_push_return_wit_1 (programVariables := programVariables)
  proof_of_vecp_push_partial_solve_wit_1 : vecp_push_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_vecp_push_partial_solve_wit_2 : vecp_push_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_vecp_push_partial_solve_wit_3 : vecp_push_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_vecp_push_partial_solve_wit_4 : vecp_push_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_veci_new_return_wit_1 : veci_new_return_wit_1 (programVariables := programVariables)
  proof_of_veci_new_which_implies_wit_1 : veci_new_which_implies_wit_1 (programVariables := programVariables)
  proof_of_veci_delete_return_wit_1 : veci_delete_return_wit_1 (programVariables := programVariables)
  proof_of_veci_delete_which_implies_wit_1 : veci_delete_which_implies_wit_1 (programVariables := programVariables)
  proof_of_veci_begin_return_wit_1 : veci_begin_return_wit_1 (programVariables := programVariables)
  proof_of_veci_begin_which_implies_wit_1 : veci_begin_which_implies_wit_1 (programVariables := programVariables)
  proof_of_veci_size_return_wit_1 : veci_size_return_wit_1 (programVariables := programVariables)
  proof_of_veci_size_which_implies_wit_1 : veci_size_which_implies_wit_1 (programVariables := programVariables)
  proof_of_veci_resize_return_wit_1 : veci_resize_return_wit_1 (programVariables := programVariables)
  proof_of_veci_resize_which_implies_wit_1 : veci_resize_which_implies_wit_1 (programVariables := programVariables)
  proof_of_veci_push_entail_wit_1_2 : veci_push_entail_wit_1_2 (programVariables := programVariables)
  proof_of_veci_push_partial_solve_wit_2_pure : veci_push_partial_solve_wit_2_pure (programVariables := programVariables)
  proof_of_veci_push_which_implies_wit_1 : veci_push_which_implies_wit_1 (programVariables := programVariables)
  proof_of_veci_push_which_implies_wit_2 : veci_push_which_implies_wit_2 (programVariables := programVariables)
  proof_of_vecp_new_return_wit_1 : vecp_new_return_wit_1 (programVariables := programVariables)
  proof_of_vecp_new_which_implies_wit_1 : vecp_new_which_implies_wit_1 (programVariables := programVariables)
  proof_of_vecp_delete_return_wit_1 : vecp_delete_return_wit_1 (programVariables := programVariables)
  proof_of_vecp_delete_which_implies_wit_1 : vecp_delete_which_implies_wit_1 (programVariables := programVariables)
  proof_of_vecp_begin_return_wit_1 : vecp_begin_return_wit_1 (programVariables := programVariables)
  proof_of_vecp_begin_which_implies_wit_1 : vecp_begin_which_implies_wit_1 (programVariables := programVariables)
  proof_of_vecp_size_return_wit_1 : vecp_size_return_wit_1 (programVariables := programVariables)
  proof_of_vecp_size_which_implies_wit_1 : vecp_size_which_implies_wit_1 (programVariables := programVariables)
  proof_of_vecp_resize_return_wit_1 : vecp_resize_return_wit_1 (programVariables := programVariables)
  proof_of_vecp_resize_which_implies_wit_1 : vecp_resize_which_implies_wit_1 (programVariables := programVariables)
  proof_of_vecp_push_entail_wit_1_2 : vecp_push_entail_wit_1_2 (programVariables := programVariables)
  proof_of_vecp_push_partial_solve_wit_2_pure : vecp_push_partial_solve_wit_2_pure (programVariables := programVariables)
  proof_of_vecp_push_which_implies_wit_1 : vecp_push_which_implies_wit_1 (programVariables := programVariables)
  proof_of_vecp_push_which_implies_wit_2 : vecp_push_which_implies_wit_2 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Engineering.minisat.vec_goal
