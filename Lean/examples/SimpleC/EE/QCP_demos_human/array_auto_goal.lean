import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.QCP_demos_human.array_auto_c_program
import SimpleC.EE.QCP_demos_human.array_auto_c_program_spec
import SimpleC.EE.QCP_demos_human.sll_shape_def_h_program
import SimpleC.EE.QCP_demos_LLM.sll_shape_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_human.array_auto_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_human.array_auto_c_program
open SimpleC.EE.QCP_demos_human.sll_shape_def_h_program
open SimpleC.EE.QCP_demos_LLM
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance array_auto_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def arr_sum_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (a : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < INT_MAX)) ,
  ((( &( "ret" ) )) # UInt |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** (uintArray.full_shape a n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def arr_sum_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (a : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < INT_MAX)) ,
  ((( &( "ret" ) )) # UInt |-> ((0 : Int)))
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** (uintArray.full_shape a n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def arr_sum_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (a : Int) (v : Int) (i : Int) (x : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  (uintArray.full_shape a n)
  ** ((( &( "ret" ) )) # UInt |-> ((unsigned_last_nbits ((v + x)) (32))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def arr_sum_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (a : Int) (v : Int) (i : Int) (x : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  (uintArray.full_shape a n)
  ** ((( &( "ret" ) )) # UInt |-> ((unsigned_last_nbits ((v + x)) (32))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def arr_sum_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (a : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < INT_MAX)) ,
  (uintArray.full_shape a n)
|--
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (uintArray.full_shape a n)

noncomputable def arr_sum_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (a : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  (uintArray.full_shape a n)
|--
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (uintArray.full_shape a n)

noncomputable def arr_sum_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (a : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  (uintArray.full_shape a n)
|--
  (uintArray.full_shape a n)

noncomputable def arr_sum_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (a : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  (uintArray.full_shape a n)
|--
  EX x : Int,
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (((a + (i * sizeof(UINT)))) # UInt |-> (x))
  ** (uintArray.missing_i_shape a i (0 : Int) n)

noncomputable def array_copy1_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dest : Int) (src : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < INT_MAX)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.undef_full dest n)
  ** (intArray.full_shape src n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def array_copy1_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dest : Int) (src : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  (intArray.seg_shape dest (0 : Int) (i + 1))
  ** (intArray.undef_seg dest (i + 1) n)
  ** (intArray.full_shape src n)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def array_copy1_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dest : Int) (src : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  (intArray.seg_shape dest (0 : Int) (i + 1))
  ** (intArray.undef_seg dest (i + 1) n)
  ** (intArray.full_shape src n)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def array_copy1_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dest : Int) (src : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < INT_MAX)) ,
  (intArray.undef_full dest n)
  ** (intArray.full_shape src n)
|--
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (intArray.seg_shape dest (0 : Int) (0 : Int))
  ** (intArray.undef_seg dest (0 : Int) n)
  ** (intArray.full_shape src n)

noncomputable def array_copy1_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dest : Int) (src : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  (intArray.seg_shape dest (0 : Int) (i + 1))
  ** (intArray.undef_seg dest (i + 1) n)
  ** (intArray.full_shape src n)
|--
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (intArray.seg_shape dest (0 : Int) (i + 1))
  ** (intArray.undef_seg dest (i + 1) n)
  ** (intArray.full_shape src n)

noncomputable def array_copy1_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dest : Int) (src : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  (intArray.seg_shape dest (0 : Int) i)
  ** (intArray.undef_seg dest i n)
  ** (intArray.full_shape src n)
|--
  (intArray.full_shape dest n)
  ** (intArray.full_shape src n)

noncomputable def array_copy1_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dest : Int) (src : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  (intArray.seg_shape dest (0 : Int) i)
  ** (intArray.undef_seg dest i n)
  ** (intArray.full_shape src n)
|--
  EX x : Int,
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (((src + (i * sizeof(INT)))) # Int |-> (x))
  ** (intArray.missing_i_shape src i (0 : Int) n)
  ** (intArray.seg_shape dest (0 : Int) i)
  ** (intArray.undef_seg dest i n)

noncomputable def array_copy1_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dest : Int) (src : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  (intArray.full_shape src n)
  ** (intArray.seg_shape dest (0 : Int) i)
  ** (intArray.undef_seg dest i n)
|--
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (((dest + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg dest (i + 1) n)
  ** (intArray.full_shape src n)
  ** (intArray.seg_shape dest (0 : Int) i)

noncomputable def array_concat_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ret : Int) (a : Int) (n : Int) (b : Int) (m : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : ((0 : Int) <= m)) (PreH3 : ((n + m) < INT_MAX)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full_shape a n)
  ** (intArray.full_shape b m)
  ** (intArray.undef_full ret (n + m))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def array_concat_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ret : Int) (a : Int) (n : Int) (b : Int) (m : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : ((0 : Int) <= m)) (PreH6 : ((n + m) < INT_MAX)) ,
  (intArray.seg_shape ret (0 : Int) (i + 1))
  ** (intArray.undef_seg ret (i + 1) (n + m))
  ** (intArray.full_shape a n)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full_shape b m)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def array_concat_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ret : Int) (a : Int) (n : Int) (b : Int) (m : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : ((0 : Int) <= m)) (PreH6 : ((n + m) < INT_MAX)) ,
  (intArray.seg_shape ret (0 : Int) (i + 1))
  ** (intArray.undef_seg ret (i + 1) (n + m))
  ** (intArray.full_shape a n)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full_shape b m)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def array_concat_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ret : Int) (a : Int) (n : Int) (b : Int) (m : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : ((0 : Int) <= m)) (PreH6 : ((n + m) < INT_MAX)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg_shape ret (0 : Int) i)
  ** (intArray.undef_seg ret i (n + m))
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full_shape a n)
  ** (intArray.full_shape b m)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def array_concat_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ret : Int) (a : Int) (n : Int) (b : Int) (m : Int) (i : Int) (i_2 : Int) ,
forall (PreH1 : (i_2 < m)) (PreH2 : ((0 : Int) <= i_2)) (PreH3 : (i_2 <= m)) (PreH4 : (i >= n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= n)) (PreH8 : ((0 : Int) <= m)) (PreH9 : ((n + m) < INT_MAX)) ,
  ((( &( "i" ) )) # Int |-> (i_2))
  ** (intArray.seg_shape ret (0 : Int) (n + i_2))
  ** (intArray.undef_seg ret (n + i_2) (n + m))
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full_shape a n)
  ** (intArray.full_shape b m)
|--
  “ ((n + i_2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n + i_2)) ”

noncomputable def array_concat_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ret : Int) (a : Int) (n : Int) (b : Int) (m : Int) (i : Int) (i_2 : Int) ,
forall (PreH1 : (i_2 < m)) (PreH2 : ((0 : Int) <= i_2)) (PreH3 : (i_2 <= m)) (PreH4 : (i >= n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= n)) (PreH8 : ((0 : Int) <= m)) (PreH9 : ((n + m) < INT_MAX)) ,
  (intArray.seg_shape ret (0 : Int) ((n + i_2) + 1))
  ** (intArray.undef_seg ret ((n + i_2) + 1) (n + m))
  ** (intArray.full_shape b m)
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full_shape a n)
|--
  “ ((i_2 + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i_2 + 1)) ”

noncomputable def array_concat_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ret : Int) (a : Int) (n : Int) (b : Int) (m : Int) (i : Int) (i_2 : Int) ,
forall (PreH1 : (i_2 < m)) (PreH2 : ((0 : Int) <= i_2)) (PreH3 : (i_2 <= m)) (PreH4 : (i >= n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= n)) (PreH8 : ((0 : Int) <= m)) (PreH9 : ((n + m) < INT_MAX)) ,
  (intArray.seg_shape ret (0 : Int) ((n + i_2) + 1))
  ** (intArray.undef_seg ret ((n + i_2) + 1) (n + m))
  ** (intArray.full_shape b m)
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full_shape a n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def array_concat_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ret : Int) (a : Int) (n : Int) (b : Int) (m : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : ((0 : Int) <= m)) (PreH3 : ((n + m) < INT_MAX)) ,
  (intArray.full_shape a n)
  ** (intArray.full_shape b m)
  ** (intArray.undef_full ret (n + m))
|--
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= m) ” &&
  “ ((n + m) < INT_MAX) ”
  &&  (intArray.seg_shape ret (0 : Int) (0 : Int))
  ** (intArray.undef_seg ret (0 : Int) (n + m))
  ** (intArray.full_shape a n)
  ** (intArray.full_shape b m)

noncomputable def array_concat_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ret : Int) (a : Int) (n : Int) (b : Int) (m : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : ((0 : Int) <= m)) (PreH6 : ((n + m) < INT_MAX)) ,
  (intArray.seg_shape ret (0 : Int) (i + 1))
  ** (intArray.undef_seg ret (i + 1) (n + m))
  ** (intArray.full_shape a n)
  ** (intArray.full_shape b m)
|--
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= m) ” &&
  “ ((n + m) < INT_MAX) ”
  &&  (intArray.seg_shape ret (0 : Int) (i + 1))
  ** (intArray.undef_seg ret (i + 1) (n + m))
  ** (intArray.full_shape a n)
  ** (intArray.full_shape b m)

noncomputable def array_concat_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ret : Int) (a : Int) (n : Int) (b : Int) (m : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : ((0 : Int) <= m)) (PreH6 : ((n + m) < INT_MAX)) ,
  (intArray.seg_shape ret (0 : Int) i)
  ** (intArray.undef_seg ret i (n + m))
  ** (intArray.full_shape a n)
  ** (intArray.full_shape b m)
|--
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (i >= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= m) ” &&
  “ ((n + m) < INT_MAX) ”
  &&  (intArray.seg_shape ret (0 : Int) (n + (0 : Int)))
  ** (intArray.undef_seg ret (n + (0 : Int)) (n + m))
  ** (intArray.full_shape a n)
  ** (intArray.full_shape b m)

noncomputable def array_concat_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ret : Int) (a : Int) (n : Int) (b : Int) (m : Int) (i : Int) (i_2 : Int) ,
forall (PreH1 : (i_2 < m)) (PreH2 : ((0 : Int) <= i_2)) (PreH3 : (i_2 <= m)) (PreH4 : (i >= n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= n)) (PreH8 : ((0 : Int) <= m)) (PreH9 : ((n + m) < INT_MAX)) ,
  (intArray.seg_shape ret (0 : Int) ((n + i_2) + 1))
  ** (intArray.undef_seg ret ((n + i_2) + 1) (n + m))
  ** (intArray.full_shape b m)
  ** (intArray.full_shape a n)
|--
  “ ((0 : Int) <= (i_2 + 1)) ” &&
  “ ((i_2 + 1) <= m) ” &&
  “ (i >= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= m) ” &&
  “ ((n + m) < INT_MAX) ”
  &&  (intArray.seg_shape ret (0 : Int) (n + (i_2 + 1)))
  ** (intArray.undef_seg ret (n + (i_2 + 1)) (n + m))
  ** (intArray.full_shape a n)
  ** (intArray.full_shape b m)

noncomputable def array_concat_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ret : Int) (a : Int) (n : Int) (b : Int) (m : Int) (i : Int) (i_2 : Int) ,
forall (PreH1 : (i_2 >= m)) (PreH2 : ((0 : Int) <= i_2)) (PreH3 : (i_2 <= m)) (PreH4 : (i >= n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= n)) (PreH8 : ((0 : Int) <= m)) (PreH9 : ((n + m) < INT_MAX)) ,
  (intArray.seg_shape ret (0 : Int) (n + i_2))
  ** (intArray.undef_seg ret (n + i_2) (n + m))
  ** (intArray.full_shape a n)
  ** (intArray.full_shape b m)
|--
  (intArray.full_shape a n)
  ** (intArray.full_shape b m)
  ** (intArray.full_shape ret (n + m))

noncomputable def array_concat_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ret : Int) (a : Int) (n : Int) (b : Int) (m : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : ((0 : Int) <= m)) (PreH6 : ((n + m) < INT_MAX)) ,
  (intArray.seg_shape ret (0 : Int) i)
  ** (intArray.undef_seg ret i (n + m))
  ** (intArray.full_shape a n)
  ** (intArray.full_shape b m)
|--
  EX x : Int,
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= m) ” &&
  “ ((n + m) < INT_MAX) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> (x))
  ** (intArray.missing_i_shape a i (0 : Int) n)
  ** (intArray.seg_shape ret (0 : Int) i)
  ** (intArray.undef_seg ret i (n + m))
  ** (intArray.full_shape b m)

noncomputable def array_concat_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ret : Int) (a : Int) (n : Int) (b : Int) (m : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : ((0 : Int) <= m)) (PreH6 : ((n + m) < INT_MAX)) ,
  (intArray.full_shape a n)
  ** (intArray.seg_shape ret (0 : Int) i)
  ** (intArray.undef_seg ret i (n + m))
  ** (intArray.full_shape b m)
|--
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= m) ” &&
  “ ((n + m) < INT_MAX) ”
  &&  (((ret + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ret (i + 1) (n + m))
  ** (intArray.full_shape a n)
  ** (intArray.seg_shape ret (0 : Int) i)
  ** (intArray.full_shape b m)

noncomputable def array_concat_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ret : Int) (a : Int) (n : Int) (b : Int) (m : Int) (i : Int) (i_2 : Int) ,
forall (PreH1 : (i_2 < m)) (PreH2 : ((0 : Int) <= i_2)) (PreH3 : (i_2 <= m)) (PreH4 : (i >= n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= n)) (PreH8 : ((0 : Int) <= m)) (PreH9 : ((n + m) < INT_MAX)) ,
  (intArray.seg_shape ret (0 : Int) (n + i_2))
  ** (intArray.undef_seg ret (n + i_2) (n + m))
  ** (intArray.full_shape a n)
  ** (intArray.full_shape b m)
|--
  EX x : Int,
  “ (i_2 < m) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 <= m) ” &&
  “ (i >= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= m) ” &&
  “ ((n + m) < INT_MAX) ”
  &&  (((b + (i_2 * sizeof(INT)))) # Int |-> (x))
  ** (intArray.missing_i_shape b i_2 (0 : Int) m)
  ** (intArray.seg_shape ret (0 : Int) (n + i_2))
  ** (intArray.undef_seg ret (n + i_2) (n + m))
  ** (intArray.full_shape a n)

noncomputable def array_concat_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ret : Int) (a : Int) (n : Int) (b : Int) (m : Int) (i : Int) (i_2 : Int) ,
forall (PreH1 : (i_2 < m)) (PreH2 : ((0 : Int) <= i_2)) (PreH3 : (i_2 <= m)) (PreH4 : (i >= n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= n)) (PreH8 : ((0 : Int) <= m)) (PreH9 : ((n + m) < INT_MAX)) ,
  (intArray.full_shape b m)
  ** (intArray.seg_shape ret (0 : Int) (n + i_2))
  ** (intArray.undef_seg ret (n + i_2) (n + m))
  ** (intArray.full_shape a n)
|--
  “ (i_2 < m) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 <= m) ” &&
  “ (i >= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= m) ” &&
  “ ((n + m) < INT_MAX) ”
  &&  (((ret + ((n + i_2) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ret ((n + i_2) + 1) (n + m))
  ** (intArray.full_shape b m)
  ** (intArray.seg_shape ret (0 : Int) (n + i_2))
  ** (intArray.full_shape a n)

noncomputable def array_swap_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < INT_MAX)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full_shape a n)
  ** (intArray.full_shape b n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def array_swap_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  (intArray.full_shape b n)
  ** (intArray.full_shape a n)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def array_swap_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  (intArray.full_shape b n)
  ** (intArray.full_shape a n)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def array_swap_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < INT_MAX)) ,
  (intArray.full_shape a n)
  ** (intArray.full_shape b n)
|--
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (intArray.full_shape a n)
  ** (intArray.full_shape b n)

noncomputable def array_swap_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  (intArray.full_shape b n)
  ** (intArray.full_shape a n)
|--
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (intArray.full_shape a n)
  ** (intArray.full_shape b n)

noncomputable def array_swap_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  (intArray.full_shape a n)
  ** (intArray.full_shape b n)
|--
  (intArray.full_shape a n)
  ** (intArray.full_shape b n)

noncomputable def array_swap_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  (intArray.full_shape a n)
  ** (intArray.full_shape b n)
|--
  EX x : Int,
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> (x))
  ** (intArray.missing_i_shape a i (0 : Int) n)
  ** (intArray.full_shape b n)

noncomputable def array_swap_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  (intArray.full_shape a n)
  ** (intArray.full_shape b n)
|--
  EX x : Int,
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (((b + (i * sizeof(INT)))) # Int |-> (x))
  ** (intArray.missing_i_shape b i (0 : Int) n)
  ** (intArray.full_shape a n)

noncomputable def array_swap_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  (intArray.full_shape b n)
  ** (intArray.full_shape a n)
|--
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (((a + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i_shape a i (0 : Int) n)
  ** (intArray.full_shape b n)

noncomputable def array_swap_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  (intArray.full_shape a n)
  ** (intArray.full_shape b n)
|--
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (((b + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i_shape b i (0 : Int) n)
  ** (intArray.full_shape a n)

noncomputable def array_vector_sum_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ret : Int) (a : Int) (b : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < INT_MAX)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (uintArray.full_shape a n)
  ** (uintArray.full_shape b n)
  ** (uintArray.undef_full ret n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def array_vector_sum_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ret : Int) (a : Int) (b : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  (uintArray.seg_shape ret (0 : Int) (i + 1))
  ** (uintArray.undef_seg ret (i + 1) n)
  ** (uintArray.full_shape b n)
  ** (uintArray.full_shape a n)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def array_vector_sum_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ret : Int) (a : Int) (b : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  (uintArray.seg_shape ret (0 : Int) (i + 1))
  ** (uintArray.undef_seg ret (i + 1) n)
  ** (uintArray.full_shape b n)
  ** (uintArray.full_shape a n)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def array_vector_sum_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ret : Int) (a : Int) (b : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < INT_MAX)) ,
  (uintArray.full_shape a n)
  ** (uintArray.full_shape b n)
  ** (uintArray.undef_full ret n)
|--
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (uintArray.seg_shape ret (0 : Int) (0 : Int))
  ** (uintArray.undef_seg ret (0 : Int) n)
  ** (uintArray.full_shape a n)
  ** (uintArray.full_shape b n)

noncomputable def array_vector_sum_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ret : Int) (a : Int) (b : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  (uintArray.seg_shape ret (0 : Int) (i + 1))
  ** (uintArray.undef_seg ret (i + 1) n)
  ** (uintArray.full_shape b n)
  ** (uintArray.full_shape a n)
|--
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (uintArray.seg_shape ret (0 : Int) (i + 1))
  ** (uintArray.undef_seg ret (i + 1) n)
  ** (uintArray.full_shape a n)
  ** (uintArray.full_shape b n)

noncomputable def array_vector_sum_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ret : Int) (a : Int) (b : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  (uintArray.seg_shape ret (0 : Int) i)
  ** (uintArray.undef_seg ret i n)
  ** (uintArray.full_shape a n)
  ** (uintArray.full_shape b n)
|--
  (uintArray.full_shape a n)
  ** (uintArray.full_shape b n)
  ** (uintArray.full_shape ret n)

noncomputable def array_vector_sum_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ret : Int) (a : Int) (b : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  (uintArray.seg_shape ret (0 : Int) i)
  ** (uintArray.undef_seg ret i n)
  ** (uintArray.full_shape a n)
  ** (uintArray.full_shape b n)
|--
  EX x : Int,
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (((a + (i * sizeof(UINT)))) # UInt |-> (x))
  ** (uintArray.missing_i_shape a i (0 : Int) n)
  ** (uintArray.seg_shape ret (0 : Int) i)
  ** (uintArray.undef_seg ret i n)
  ** (uintArray.full_shape b n)

noncomputable def array_vector_sum_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ret : Int) (a : Int) (b : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  (uintArray.full_shape a n)
  ** (uintArray.seg_shape ret (0 : Int) i)
  ** (uintArray.undef_seg ret i n)
  ** (uintArray.full_shape b n)
|--
  EX x : Int,
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (((b + (i * sizeof(UINT)))) # UInt |-> (x))
  ** (uintArray.missing_i_shape b i (0 : Int) n)
  ** (uintArray.full_shape a n)
  ** (uintArray.seg_shape ret (0 : Int) i)
  ** (uintArray.undef_seg ret i n)

noncomputable def array_vector_sum_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ret : Int) (a : Int) (b : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  (uintArray.full_shape b n)
  ** (uintArray.full_shape a n)
  ** (uintArray.seg_shape ret (0 : Int) i)
  ** (uintArray.undef_seg ret i n)
|--
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (((ret + (i * sizeof(UINT)))) # UInt |->_)
  ** (uintArray.undef_seg ret (i + 1) n)
  ** (uintArray.full_shape b n)
  ** (uintArray.full_shape a n)
  ** (uintArray.seg_shape ret (0 : Int) i)

noncomputable def pointwise_mul_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < INT_MAX)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "c" ) )) # Ptr |-> (c))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (uintArray.full_shape a n)
  ** (uintArray.full_shape b n)
  ** (uintArray.undef_full c n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def pointwise_mul_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  (uintArray.seg_shape c (0 : Int) (i + 1))
  ** (uintArray.undef_seg c (i + 1) n)
  ** (uintArray.full_shape b n)
  ** (uintArray.full_shape a n)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "c" ) )) # Ptr |-> (c))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def pointwise_mul_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  (uintArray.seg_shape c (0 : Int) (i + 1))
  ** (uintArray.undef_seg c (i + 1) n)
  ** (uintArray.full_shape b n)
  ** (uintArray.full_shape a n)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "c" ) )) # Ptr |-> (c))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def pointwise_mul_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < INT_MAX)) ,
  (uintArray.full_shape a n)
  ** (uintArray.full_shape b n)
  ** (uintArray.undef_full c n)
|--
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (uintArray.seg_shape c (0 : Int) (0 : Int))
  ** (uintArray.undef_seg c (0 : Int) n)
  ** (uintArray.full_shape a n)
  ** (uintArray.full_shape b n)

noncomputable def pointwise_mul_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  (uintArray.seg_shape c (0 : Int) (i + 1))
  ** (uintArray.undef_seg c (i + 1) n)
  ** (uintArray.full_shape b n)
  ** (uintArray.full_shape a n)
|--
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (uintArray.seg_shape c (0 : Int) (i + 1))
  ** (uintArray.undef_seg c (i + 1) n)
  ** (uintArray.full_shape a n)
  ** (uintArray.full_shape b n)

noncomputable def pointwise_mul_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  (uintArray.seg_shape c (0 : Int) i)
  ** (uintArray.undef_seg c i n)
  ** (uintArray.full_shape a n)
  ** (uintArray.full_shape b n)
|--
  (uintArray.full_shape a n)
  ** (uintArray.full_shape b n)
  ** (uintArray.full_shape c n)

noncomputable def pointwise_mul_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  (uintArray.seg_shape c (0 : Int) i)
  ** (uintArray.undef_seg c i n)
  ** (uintArray.full_shape a n)
  ** (uintArray.full_shape b n)
|--
  EX x : Int,
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (((a + (i * sizeof(UINT)))) # UInt |-> (x))
  ** (uintArray.missing_i_shape a i (0 : Int) n)
  ** (uintArray.seg_shape c (0 : Int) i)
  ** (uintArray.undef_seg c i n)
  ** (uintArray.full_shape b n)

noncomputable def pointwise_mul_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  (uintArray.full_shape a n)
  ** (uintArray.seg_shape c (0 : Int) i)
  ** (uintArray.undef_seg c i n)
  ** (uintArray.full_shape b n)
|--
  EX x : Int,
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (((b + (i * sizeof(UINT)))) # UInt |-> (x))
  ** (uintArray.missing_i_shape b i (0 : Int) n)
  ** (uintArray.full_shape a n)
  ** (uintArray.seg_shape c (0 : Int) i)
  ** (uintArray.undef_seg c i n)

noncomputable def pointwise_mul_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  (uintArray.full_shape b n)
  ** (uintArray.full_shape a n)
  ** (uintArray.seg_shape c (0 : Int) i)
  ** (uintArray.undef_seg c i n)
|--
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (((c + (i * sizeof(UINT)))) # UInt |->_)
  ** (uintArray.undef_seg c (i + 1) n)
  ** (uintArray.full_shape b n)
  ** (uintArray.full_shape a n)
  ** (uintArray.seg_shape c (0 : Int) i)

noncomputable def array_max_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < INT_MAX)) ,
  ((( &( "max" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full_shape a n)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def array_max_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < INT_MAX)) ,
  ((( &( "max" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full_shape a n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def array_max_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < INT_MAX)) ,
  ((( &( "max" ) )) # Int |-> ((-1)))
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full_shape a n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def array_max_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (n : Int) (v : Int) (i : Int) (x : Int) (x_2 : Int) ,
forall (PreH1 : (x > v)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) ,
  (intArray.full_shape a n)
  ** ((( &( "max" ) )) # Int |-> (x_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def array_max_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (n : Int) (v : Int) (i : Int) (x : Int) (x_2 : Int) ,
forall (PreH1 : (x > v)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) ,
  (intArray.full_shape a n)
  ** ((( &( "max" ) )) # Int |-> (x_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def array_max_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (n : Int) (v : Int) (i : Int) (x : Int) ,
forall (PreH1 : (x <= v)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) ,
  (intArray.full_shape a n)
  ** ((( &( "max" ) )) # Int |-> (v))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def array_max_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (n : Int) (v : Int) (i : Int) (x : Int) ,
forall (PreH1 : (x <= v)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) ,
  (intArray.full_shape a n)
  ** ((( &( "max" ) )) # Int |-> (v))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def array_max_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < INT_MAX)) ,
  (intArray.full_shape a n)
|--
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (intArray.full_shape a n)

noncomputable def array_max_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (n : Int) (v : Int) (i : Int) (x : Int) ,
forall (PreH1 : (x > v)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) ,
  (intArray.full_shape a n)
|--
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (intArray.full_shape a n)

noncomputable def array_max_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (n : Int) (v : Int) (i : Int) (x : Int) ,
forall (PreH1 : (x <= v)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) ,
  (intArray.full_shape a n)
|--
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (intArray.full_shape a n)

noncomputable def array_max_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  (intArray.full_shape a n)
|--
  (intArray.full_shape a n)

noncomputable def array_max_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  (intArray.full_shape a n)
|--
  EX x : Int,
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> (x))
  ** (intArray.missing_i_shape a i (0 : Int) n)

noncomputable def array_max_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (n : Int) (v : Int) (i : Int) (x : Int) ,
forall (PreH1 : (x > v)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) ,
  (intArray.full_shape a n)
|--
  EX x_2 : Int,
  “ (x > v) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> (x_2))
  ** (intArray.missing_i_shape a i (0 : Int) n)

noncomputable def memset_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (n : Int) (value : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < INT_MAX)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "value" ) )) # Int |-> (value))
  ** (intArray.undef_full a n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def memset_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (n : Int) (value : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  (intArray.seg_shape a (0 : Int) (i + 1))
  ** (intArray.undef_seg a (i + 1) n)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "value" ) )) # Int |-> (value))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def memset_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (n : Int) (value : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  (intArray.seg_shape a (0 : Int) (i + 1))
  ** (intArray.undef_seg a (i + 1) n)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "value" ) )) # Int |-> (value))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def memset_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < INT_MAX)) ,
  (intArray.undef_full a n)
|--
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (intArray.seg_shape a (0 : Int) (0 : Int))
  ** (intArray.undef_seg a (0 : Int) n)

noncomputable def memset_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  (intArray.seg_shape a (0 : Int) (i + 1))
  ** (intArray.undef_seg a (i + 1) n)
|--
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (intArray.seg_shape a (0 : Int) (i + 1))
  ** (intArray.undef_seg a (i + 1) n)

noncomputable def memset_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  (intArray.seg_shape a (0 : Int) i)
  ** (intArray.undef_seg a i n)
|--
  (intArray.full_shape a n)

noncomputable def memset_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  (intArray.seg_shape a (0 : Int) i)
  ** (intArray.undef_seg a i n)
|--
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (((a + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg a (i + 1) n)
  ** (intArray.seg_shape a (0 : Int) i)

noncomputable def array_to_list_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < INT_MAX)) ,
  ((( &( "head" ) )) # Ptr |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full_shape a n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def array_to_list_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (n : Int) (retval : Int) (retval_next : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval_next = (0 : Int))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n < INT_MAX)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "tail" ) )) # Ptr |-> (retval))
  ** ((&(((retval) # struct "list") ->ₛ "data")) # Int |-> ((0 : Int)))
  ** ((&(((retval) # struct "list") ->ₛ "next")) # Ptr |-> (retval_next))
  ** ((( &( "head" ) )) # Ptr |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full_shape a n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def array_to_list_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (n : Int) (retval : Int) (retval_next : Int) (v : Int) (i : Int) (head : Int) (tail : Int) (tail_next : Int) (x : Int) (retval_2 : Int) (retval_next_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval_next_2 = (0 : Int))) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : (head ≠ (0 : Int))) (PreH7 : (tail ≠ (0 : Int))) (PreH8 : (tail_next = (0 : Int))) (PreH9 : (retval ≠ (0 : Int))) (PreH10 : (retval_next = (0 : Int))) (PreH11 : ((0 : Int) <= n)) (PreH12 : (n < INT_MAX)) ,
  ((&(((retval_2) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** ((&(((retval_2) # struct "list") ->ₛ "next")) # Ptr |-> (retval_next_2))
  ** (intArray.full_shape a n)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "tail" ) )) # Ptr |-> (retval_2))
  ** ((&(((tail) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((tail) # struct "list") ->ₛ "next")) # Ptr |-> (retval_2))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.lseg  head tail)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def array_to_list_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (n : Int) (retval : Int) (retval_next : Int) (v : Int) (i : Int) (head : Int) (tail : Int) (tail_next : Int) (x : Int) (retval_2 : Int) (retval_next_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval_next_2 = (0 : Int))) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : (head ≠ (0 : Int))) (PreH7 : (tail ≠ (0 : Int))) (PreH8 : (tail_next = (0 : Int))) (PreH9 : (retval ≠ (0 : Int))) (PreH10 : (retval_next = (0 : Int))) (PreH11 : ((0 : Int) <= n)) (PreH12 : (n < INT_MAX)) ,
  ((&(((retval_2) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** ((&(((retval_2) # struct "list") ->ₛ "next")) # Ptr |-> (retval_next_2))
  ** (intArray.full_shape a n)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "tail" ) )) # Ptr |-> (retval_2))
  ** ((&(((tail) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((tail) # struct "list") ->ₛ "next")) # Ptr |-> (retval_2))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.lseg  head tail)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def array_to_list_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (n : Int) (retval : Int) (retval_next : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval_next = (0 : Int))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n < INT_MAX)) ,
  ((&(((retval) # struct "list") ->ₛ "data")) # Int |-> ((0 : Int)))
  ** ((&(((retval) # struct "list") ->ₛ "next")) # Ptr |-> (retval_next))
  ** (intArray.full_shape a n)
|--
  EX v : Int, EX tail_next : Int,
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (tail_next = (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval_next = (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ”
  &&  ((&(((retval) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((retval) # struct "list") ->ₛ "next")) # Ptr |-> (tail_next))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.lseg  retval retval)
  ** (intArray.full_shape a n)

noncomputable def array_to_list_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (n : Int) (retval : Int) (retval_next : Int) (v : Int) (i : Int) (head : Int) (tail : Int) (tail_next : Int) (x : Int) (retval_2 : Int) (retval_next_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval_next_2 = (0 : Int))) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : (head ≠ (0 : Int))) (PreH7 : (tail ≠ (0 : Int))) (PreH8 : (tail_next = (0 : Int))) (PreH9 : (retval ≠ (0 : Int))) (PreH10 : (retval_next = (0 : Int))) (PreH11 : ((0 : Int) <= n)) (PreH12 : (n < INT_MAX)) ,
  ((&(((retval_2) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** ((&(((retval_2) # struct "list") ->ₛ "next")) # Ptr |-> (retval_next_2))
  ** (intArray.full_shape a n)
  ** ((&(((tail) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((tail) # struct "list") ->ₛ "next")) # Ptr |-> (retval_2))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.lseg  head tail)
|--
  EX v_2 : Int, EX tail_next_2 : Int,
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (head ≠ (0 : Int)) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (tail_next_2 = (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval_next = (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ”
  &&  ((&(((retval_2) # struct "list") ->ₛ "data")) # Int |-> (v_2))
  ** ((&(((retval_2) # struct "list") ->ₛ "next")) # Ptr |-> (tail_next_2))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.lseg  head retval_2)
  ** (intArray.full_shape a n)

noncomputable def array_to_list_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (n : Int) (retval : Int) (retval_next : Int) (v : Int) (i : Int) (head : Int) (tail : Int) (tail_next : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (head ≠ (0 : Int))) (PreH5 : (tail ≠ (0 : Int))) (PreH6 : (tail_next = (0 : Int))) (PreH7 : (retval ≠ (0 : Int))) (PreH8 : (retval_next = (0 : Int))) (PreH9 : ((0 : Int) <= n)) (PreH10 : (n < INT_MAX)) ,
  ((&(((tail) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((tail) # struct "list") ->ₛ "next")) # Ptr |-> (tail_next))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.lseg  head tail)
  ** (intArray.full_shape a n)
|--
  ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep  head)
  ** (intArray.full_shape a n)

noncomputable def array_to_list_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < INT_MAX)) ,
  (intArray.full_shape a n)
|--
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (intArray.full_shape a n)

noncomputable def array_to_list_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (n : Int) (retval : Int) (retval_next : Int) (v : Int) (i : Int) (head : Int) (tail : Int) (tail_next : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (head ≠ (0 : Int))) (PreH5 : (tail ≠ (0 : Int))) (PreH6 : (tail_next = (0 : Int))) (PreH7 : (retval ≠ (0 : Int))) (PreH8 : (retval_next = (0 : Int))) (PreH9 : ((0 : Int) <= n)) (PreH10 : (n < INT_MAX)) ,
  ((&(((tail) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((tail) # struct "list") ->ₛ "next")) # Ptr |-> (tail_next))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.lseg  head tail)
  ** (intArray.full_shape a n)
|--
  EX x : Int,
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (head ≠ (0 : Int)) ” &&
  “ (tail ≠ (0 : Int)) ” &&
  “ (tail_next = (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval_next = (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> (x))
  ** (intArray.missing_i_shape a i (0 : Int) n)
  ** ((&(((tail) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((tail) # struct "list") ->ₛ "next")) # Ptr |-> (tail_next))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.lseg  head tail)

noncomputable def array_to_list_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.array_auto_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (n : Int) (retval : Int) (retval_next : Int) (v : Int) (i : Int) (head : Int) (tail : Int) (tail_next : Int) (x : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (head ≠ (0 : Int))) (PreH5 : (tail ≠ (0 : Int))) (PreH6 : (tail_next = (0 : Int))) (PreH7 : (retval ≠ (0 : Int))) (PreH8 : (retval_next = (0 : Int))) (PreH9 : ((0 : Int) <= n)) (PreH10 : (n < INT_MAX)) ,
  (intArray.full_shape a n)
  ** ((&(((tail) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((tail) # struct "list") ->ₛ "next")) # Ptr |-> (tail_next))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.lseg  head tail)
|--
  “ (x = x) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (head ≠ (0 : Int)) ” &&
  “ (tail ≠ (0 : Int)) ” &&
  “ (tail_next = (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval_next = (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (intArray.full_shape a n)
  ** ((&(((tail) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((tail) # struct "list") ->ₛ "next")) # Ptr |-> (tail_next))
  ** ( SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.lseg  head tail)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_arr_sum_safety_wit_1 : arr_sum_safety_wit_1 (programVariables := programVariables)
  proof_of_arr_sum_safety_wit_2 : arr_sum_safety_wit_2 (programVariables := programVariables)
  proof_of_arr_sum_safety_wit_3 : arr_sum_safety_wit_3 (programVariables := programVariables)
  proof_of_arr_sum_safety_wit_4 : arr_sum_safety_wit_4 (programVariables := programVariables)
  proof_of_arr_sum_entail_wit_1 : arr_sum_entail_wit_1 (programVariables := programVariables)
  proof_of_arr_sum_entail_wit_2 : arr_sum_entail_wit_2 (programVariables := programVariables)
  proof_of_arr_sum_return_wit_1 : arr_sum_return_wit_1 (programVariables := programVariables)
  proof_of_arr_sum_partial_solve_wit_1 : arr_sum_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_array_copy1_safety_wit_1 : array_copy1_safety_wit_1 (programVariables := programVariables)
  proof_of_array_copy1_safety_wit_2 : array_copy1_safety_wit_2 (programVariables := programVariables)
  proof_of_array_copy1_safety_wit_3 : array_copy1_safety_wit_3 (programVariables := programVariables)
  proof_of_array_copy1_entail_wit_1 : array_copy1_entail_wit_1 (programVariables := programVariables)
  proof_of_array_copy1_entail_wit_2 : array_copy1_entail_wit_2 (programVariables := programVariables)
  proof_of_array_copy1_return_wit_1 : array_copy1_return_wit_1 (programVariables := programVariables)
  proof_of_array_copy1_partial_solve_wit_1 : array_copy1_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_array_copy1_partial_solve_wit_2 : array_copy1_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_array_concat_safety_wit_1 : array_concat_safety_wit_1 (programVariables := programVariables)
  proof_of_array_concat_safety_wit_2 : array_concat_safety_wit_2 (programVariables := programVariables)
  proof_of_array_concat_safety_wit_3 : array_concat_safety_wit_3 (programVariables := programVariables)
  proof_of_array_concat_safety_wit_4 : array_concat_safety_wit_4 (programVariables := programVariables)
  proof_of_array_concat_safety_wit_5 : array_concat_safety_wit_5 (programVariables := programVariables)
  proof_of_array_concat_safety_wit_6 : array_concat_safety_wit_6 (programVariables := programVariables)
  proof_of_array_concat_safety_wit_7 : array_concat_safety_wit_7 (programVariables := programVariables)
  proof_of_array_concat_entail_wit_1 : array_concat_entail_wit_1 (programVariables := programVariables)
  proof_of_array_concat_entail_wit_2 : array_concat_entail_wit_2 (programVariables := programVariables)
  proof_of_array_concat_entail_wit_3 : array_concat_entail_wit_3 (programVariables := programVariables)
  proof_of_array_concat_entail_wit_4 : array_concat_entail_wit_4 (programVariables := programVariables)
  proof_of_array_concat_return_wit_1 : array_concat_return_wit_1 (programVariables := programVariables)
  proof_of_array_concat_partial_solve_wit_1 : array_concat_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_array_concat_partial_solve_wit_2 : array_concat_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_array_concat_partial_solve_wit_3 : array_concat_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_array_concat_partial_solve_wit_4 : array_concat_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_array_swap_safety_wit_1 : array_swap_safety_wit_1 (programVariables := programVariables)
  proof_of_array_swap_safety_wit_2 : array_swap_safety_wit_2 (programVariables := programVariables)
  proof_of_array_swap_safety_wit_3 : array_swap_safety_wit_3 (programVariables := programVariables)
  proof_of_array_swap_entail_wit_1 : array_swap_entail_wit_1 (programVariables := programVariables)
  proof_of_array_swap_entail_wit_2 : array_swap_entail_wit_2 (programVariables := programVariables)
  proof_of_array_swap_return_wit_1 : array_swap_return_wit_1 (programVariables := programVariables)
  proof_of_array_swap_partial_solve_wit_1 : array_swap_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_array_swap_partial_solve_wit_2 : array_swap_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_array_swap_partial_solve_wit_3 : array_swap_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_array_swap_partial_solve_wit_4 : array_swap_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_array_vector_sum_safety_wit_1 : array_vector_sum_safety_wit_1 (programVariables := programVariables)
  proof_of_array_vector_sum_safety_wit_2 : array_vector_sum_safety_wit_2 (programVariables := programVariables)
  proof_of_array_vector_sum_safety_wit_3 : array_vector_sum_safety_wit_3 (programVariables := programVariables)
  proof_of_array_vector_sum_entail_wit_1 : array_vector_sum_entail_wit_1 (programVariables := programVariables)
  proof_of_array_vector_sum_entail_wit_2 : array_vector_sum_entail_wit_2 (programVariables := programVariables)
  proof_of_array_vector_sum_return_wit_1 : array_vector_sum_return_wit_1 (programVariables := programVariables)
  proof_of_array_vector_sum_partial_solve_wit_1 : array_vector_sum_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_array_vector_sum_partial_solve_wit_2 : array_vector_sum_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_array_vector_sum_partial_solve_wit_3 : array_vector_sum_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_pointwise_mul_safety_wit_1 : pointwise_mul_safety_wit_1 (programVariables := programVariables)
  proof_of_pointwise_mul_safety_wit_2 : pointwise_mul_safety_wit_2 (programVariables := programVariables)
  proof_of_pointwise_mul_safety_wit_3 : pointwise_mul_safety_wit_3 (programVariables := programVariables)
  proof_of_pointwise_mul_entail_wit_1 : pointwise_mul_entail_wit_1 (programVariables := programVariables)
  proof_of_pointwise_mul_entail_wit_2 : pointwise_mul_entail_wit_2 (programVariables := programVariables)
  proof_of_pointwise_mul_return_wit_1 : pointwise_mul_return_wit_1 (programVariables := programVariables)
  proof_of_pointwise_mul_partial_solve_wit_1 : pointwise_mul_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_pointwise_mul_partial_solve_wit_2 : pointwise_mul_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_pointwise_mul_partial_solve_wit_3 : pointwise_mul_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_array_max_safety_wit_1 : array_max_safety_wit_1 (programVariables := programVariables)
  proof_of_array_max_safety_wit_2 : array_max_safety_wit_2 (programVariables := programVariables)
  proof_of_array_max_safety_wit_3 : array_max_safety_wit_3 (programVariables := programVariables)
  proof_of_array_max_safety_wit_4 : array_max_safety_wit_4 (programVariables := programVariables)
  proof_of_array_max_safety_wit_5 : array_max_safety_wit_5 (programVariables := programVariables)
  proof_of_array_max_safety_wit_6 : array_max_safety_wit_6 (programVariables := programVariables)
  proof_of_array_max_safety_wit_7 : array_max_safety_wit_7 (programVariables := programVariables)
  proof_of_array_max_entail_wit_1 : array_max_entail_wit_1 (programVariables := programVariables)
  proof_of_array_max_entail_wit_2_1 : array_max_entail_wit_2_1 (programVariables := programVariables)
  proof_of_array_max_entail_wit_2_2 : array_max_entail_wit_2_2 (programVariables := programVariables)
  proof_of_array_max_return_wit_1 : array_max_return_wit_1 (programVariables := programVariables)
  proof_of_array_max_partial_solve_wit_1 : array_max_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_array_max_partial_solve_wit_2 : array_max_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_memset_safety_wit_1 : memset_safety_wit_1 (programVariables := programVariables)
  proof_of_memset_safety_wit_2 : memset_safety_wit_2 (programVariables := programVariables)
  proof_of_memset_safety_wit_3 : memset_safety_wit_3 (programVariables := programVariables)
  proof_of_memset_entail_wit_1 : memset_entail_wit_1 (programVariables := programVariables)
  proof_of_memset_entail_wit_2 : memset_entail_wit_2 (programVariables := programVariables)
  proof_of_memset_return_wit_1 : memset_return_wit_1 (programVariables := programVariables)
  proof_of_memset_partial_solve_wit_1 : memset_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_array_to_list_safety_wit_1 : array_to_list_safety_wit_1 (programVariables := programVariables)
  proof_of_array_to_list_safety_wit_2 : array_to_list_safety_wit_2 (programVariables := programVariables)
  proof_of_array_to_list_safety_wit_3 : array_to_list_safety_wit_3 (programVariables := programVariables)
  proof_of_array_to_list_safety_wit_4 : array_to_list_safety_wit_4 (programVariables := programVariables)
  proof_of_array_to_list_entail_wit_1 : array_to_list_entail_wit_1 (programVariables := programVariables)
  proof_of_array_to_list_entail_wit_2 : array_to_list_entail_wit_2 (programVariables := programVariables)
  proof_of_array_to_list_return_wit_1 : array_to_list_return_wit_1 (programVariables := programVariables)
  proof_of_array_to_list_partial_solve_wit_1 : array_to_list_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_array_to_list_partial_solve_wit_2 : array_to_list_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_array_to_list_partial_solve_wit_3 : array_to_list_partial_solve_wit_3 (programVariables := programVariables)

end SimpleC.EE.QCP_demos_human.array_auto_goal
