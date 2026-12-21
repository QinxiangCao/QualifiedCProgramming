import SimpleC.SL.LeanPrinterPrelude
import SimpleC.stdlib.glibc.strstr_RL_c_program
import SimpleC.stdlib.glibc.strstr_RL_c_program_spec
import SimpleC.stdlib.glibc.horspool_dynamic_lib
import SimpleC.stdlib.glibc.horspool_memmem_lib
import SimpleC.stdlib.glibc.strstr_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.stdlib.glibc.strstr_RL_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.stdlib.glibc.strstr_RL_c_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance strstr_RL_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def gs_read_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (index : Int) (p : Int) ,
forall (PreH1 : (p = (base + index))) (PreH2 : ((0 : Int) <= index)) (PreH3 : (index < length)) (PreH4 : ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes)) ,
  ((( &( "p" ) )) # Ptr |-> (p))
  ** (ucharArray.seg p ((0 : Int) - index) (length - index) bytes)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def gs_read_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (index : Int) (p : Int) ,
forall (PreH1 : (p = (base + index))) (PreH2 : ((0 : Int) <= index)) (PreH3 : (index < length)) (PreH4 : ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes)) ,
  (ucharArray.full base length bytes)
|--
  “ (p = (base + index)) ” &&
  “ ((0 : Int) <= index) ” &&
  “ (index < length) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ”
  &&  (ucharArray.seg p ((0 : Int) - index) (length - index) bytes)
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (index : Int) (p : Int) ,
forall (PreH1 : (p = (base + index))) (PreH2 : ((0 : Int) <= index)) (PreH3 : (index < length)) (PreH4 : ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes)) ,
  (ucharArray.full base length bytes)
|--
  (ucharArray.seg p ((0 : Int) - index) (length - index) bytes)
)

noncomputable def gs_read_entail_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (index : Int) (p : Int) ,
forall (PreH1 : (p = (base + index))) (PreH2 : ((0 : Int) <= index)) (PreH3 : (index < length)) (PreH4 : ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes)) ,
  (ucharArray.full base length bytes)
|--
  (ucharArray.seg p ((0 : Int) - index) (length - index) bytes)

noncomputable def gs_read_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (index : Int) (p : Int) ,
forall (PreH1 : (p = (base + index))) (PreH2 : ((0 : Int) <= index)) (PreH3 : (index < length)) (PreH4 : ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes)) ,
  (ucharArray.seg p ((0 : Int) - index) (length - index) bytes)
|--
  “ ((Znth ((0 : Int) - ((0 : Int) - index)) bytes (0 : Int)) = ((@Znth Int) (index) (bytes) ((0 : Int)))) ” &&
  “ ((0 : Int) <= (Znth ((0 : Int) - ((0 : Int) - index)) bytes (0 : Int))) ” &&
  “ ((Znth ((0 : Int) - ((0 : Int) - index)) bytes (0 : Int)) < 256) ”
  &&  (ucharArray.full base length bytes)
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (index : Int) (p : Int) ,
forall (PreH1 : (p = (base + index))) (PreH2 : ((0 : Int) <= index)) (PreH3 : (index < length)) (PreH4 : ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes)) ,
  (ucharArray.seg p ((0 : Int) - index) (length - index) bytes)
|--
  “ ((Znth ((0 : Int) - ((0 : Int) - index)) bytes (0 : Int)) < 256) ” &&
  “ ((0 : Int) <= (Znth ((0 : Int) - ((0 : Int) - index)) bytes (0 : Int))) ” &&
  “ ((Znth ((0 : Int) - ((0 : Int) - index)) bytes (0 : Int)) = ((@Znth Int) (index) (bytes) ((0 : Int)))) ”
  &&  (ucharArray.full base length bytes)
)

noncomputable def gs_read_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (index : Int) (p : Int) ,
forall (PreH1 : (p = (base + index))) (PreH2 : ((0 : Int) <= index)) (PreH3 : (index < length)) (PreH4 : ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes)) ,
  (ucharArray.seg p ((0 : Int) - index) (length - index) bytes)
|--
  “ ((Znth ((0 : Int) - ((0 : Int) - index)) bytes (0 : Int)) < 256) ”

noncomputable def gs_read_return_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (index : Int) (p : Int) ,
forall (PreH1 : (p = (base + index))) (PreH2 : ((0 : Int) <= index)) (PreH3 : (index < length)) (PreH4 : ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes)) ,
  (ucharArray.seg p ((0 : Int) - index) (length - index) bytes)
|--
  “ ((0 : Int) <= (Znth ((0 : Int) - ((0 : Int) - index)) bytes (0 : Int))) ”

noncomputable def gs_read_return_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (index : Int) (p : Int) ,
forall (PreH1 : (p = (base + index))) (PreH2 : ((0 : Int) <= index)) (PreH3 : (index < length)) (PreH4 : ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes)) ,
  (ucharArray.seg p ((0 : Int) - index) (length - index) bytes)
|--
  “ ((Znth ((0 : Int) - ((0 : Int) - index)) bytes (0 : Int)) = ((@Znth Int) (index) (bytes) ((0 : Int)))) ”

noncomputable def gs_read_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (index : Int) (p : Int) ,
forall (PreH1 : (p = (base + index))) (PreH2 : ((0 : Int) <= index)) (PreH3 : (index < length)) (PreH4 : ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes)) ,
  (ucharArray.seg p ((0 : Int) - index) (length - index) bytes)
|--
  (ucharArray.full base length bytes)

noncomputable def gs_read_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (index : Int) (p : Int) ,
forall (PreH1 : (p = (base + index))) (PreH2 : ((0 : Int) <= index)) (PreH3 : (index < length)) (PreH4 : ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes)) ,
  (ucharArray.seg p ((0 : Int) - index) (length - index) bytes)
|--
  “ (p = (base + index)) ” &&
  “ ((0 : Int) <= index) ” &&
  “ (index < length) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ”
  &&  (((p + ((0 : Int) * sizeof(UCHAR)))) # UChar |-> ((Znth ((0 : Int) - ((0 : Int) - index)) bytes (0 : Int))))
  ** (ucharArray.missing_i p (0 : Int) ((0 : Int) - index) (length - index) bytes)

noncomputable def strstr2_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) ,
forall (PreH1 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 256)) (PreH4 : (hs = (base + ho))) (PreH5 : (ne = (base + no))) (PreH6 : ((0 : Int) < base)) (PreH7 : ((base + length) <= UINT_MAX)) (PreH8 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "h1" ) )) # UInt |->_)
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
|--
  “ ((Z.shiftl retval 16) <= ((Z.pow (2) (31)) - 1)) ” &&
  “ ((-(Z.pow (2) (31))) <= (Z.shiftl retval 16)) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (16 <= 31) ” &&
  “ ((0 : Int) <= 16) ”
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) ,
forall (PreH1 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 256)) (PreH4 : (hs = (base + ho))) (PreH5 : (ne = (base + no))) (PreH6 : ((0 : Int) < base)) (PreH7 : ((base + length) <= UINT_MAX)) (PreH8 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "h1" ) )) # UInt |->_)
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
|--
  “ ((Z.shiftl retval 16) <= ((Z.pow (2) (31)) - 1)) ” &&
  “ ((-(Z.pow (2) (31))) <= (Z.shiftl retval 16)) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (16 <= 31) ” &&
  “ ((0 : Int) <= 16) ”
)

noncomputable def strstr2_safety_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) ,
forall (PreH1 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 256)) (PreH4 : (hs = (base + ho))) (PreH5 : (ne = (base + no))) (PreH6 : ((0 : Int) < base)) (PreH7 : ((base + length) <= UINT_MAX)) (PreH8 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "h1" ) )) # UInt |->_)
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
|--
  “ ((Z.shiftl retval 16) <= ((Z.pow (2) (31)) - 1)) ”

noncomputable def strstr2_safety_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) ,
forall (PreH1 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 256)) (PreH4 : (hs = (base + ho))) (PreH5 : (ne = (base + no))) (PreH6 : ((0 : Int) < base)) (PreH7 : ((base + length) <= UINT_MAX)) (PreH8 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "h1" ) )) # UInt |->_)
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
|--
  “ ((-(Z.pow (2) (31))) <= (Z.shiftl retval 16)) ”

noncomputable def strstr2_safety_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) ,
forall (PreH1 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 256)) (PreH4 : (hs = (base + ho))) (PreH5 : (ne = (base + no))) (PreH6 : ((0 : Int) < base)) (PreH7 : ((base + length) <= UINT_MAX)) (PreH8 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "h1" ) )) # UInt |->_)
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
|--
  “ ((0 : Int) <= retval) ”

noncomputable def strstr2_safety_wit_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) ,
forall (PreH1 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 256)) (PreH4 : (hs = (base + ho))) (PreH5 : (ne = (base + no))) (PreH6 : ((0 : Int) < base)) (PreH7 : ((base + length) <= UINT_MAX)) (PreH8 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "h1" ) )) # UInt |->_)
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
|--
  “ (16 <= 31) ”

noncomputable def strstr2_safety_wit_1_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) ,
forall (PreH1 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 256)) (PreH4 : (hs = (base + ho))) (PreH5 : (ne = (base + no))) (PreH6 : ((0 : Int) < base)) (PreH7 : ((base + length) <= UINT_MAX)) (PreH8 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "h1" ) )) # UInt |->_)
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
|--
  “ ((0 : Int) <= 16) ”

noncomputable def strstr2_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) ,
forall (PreH1 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 256)) (PreH4 : (hs = (base + ho))) (PreH5 : (ne = (base + no))) (PreH6 : ((0 : Int) < base)) (PreH7 : ((base + length) <= UINT_MAX)) (PreH8 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "h1" ) )) # UInt |->_)
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
|--
  “ (16 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 16) ”

noncomputable def strstr2_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) ,
forall (PreH1 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 256)) (PreH4 : (hs = (base + ho))) (PreH5 : (ne = (base + no))) (PreH6 : ((0 : Int) < base)) (PreH7 : ((base + length) <= UINT_MAX)) (PreH8 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "h1" ) )) # UInt |->_)
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def strstr2_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH5 : ((0 : Int) <= retval)) (PreH6 : (retval < 256)) (PreH7 : (hs = (base + ho))) (PreH8 : (ne = (base + no))) (PreH9 : ((0 : Int) < base)) (PreH10 : ((base + length) <= UINT_MAX)) (PreH11 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2)) ,
  ((( &( "h2" ) )) # UInt |->_)
  ** (ucharArray.full base length bytes)
  ** ((( &( "h1" ) )) # UInt |-> ((Z.lor (unsigned_last_nbits ((Z.shiftl retval 16)) (32)) retval_2)))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def strstr2_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (ne : Int) (pos : Int) (hs : Int) (h2 : Int) (h1 : Int) (c : Int) ,
forall (PreH1 : (h1 ≠ h2)) (PreH2 : (ne = (base + no))) (PreH3 : (hs = ((base + ho) + pos))) (PreH4 : ((0 : Int) < base)) (PreH5 : ((base + length) <= UINT_MAX)) (PreH6 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2)) (PreH7 : ( SimpleC.stdlib.glibc.strstr_lib.gs_short  bytes ho hl no 2 pos h1 h2)) (PreH8 : ((0 : Int) <= pos)) (PreH9 : (pos <= hl)) (PreH10 : (c = ((@Znth Int) ((ho + pos)) (bytes) ((0 : Int))))) (PreH11 : ((0 : Int) <= c)) (PreH12 : (c < 256)) ,
  ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "h2" ) )) # UInt |-> (h2))
  ** ((( &( "h1" ) )) # UInt |-> (h1))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (ucharArray.full base length bytes)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def strstr2_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (ne : Int) (pos : Int) (hs : Int) (h2 : Int) (h1 : Int) (c : Int) ,
forall (PreH1 : (c ≠ (0 : Int))) (PreH2 : (h1 ≠ h2)) (PreH3 : (ne = (base + no))) (PreH4 : (hs = ((base + ho) + pos))) (PreH5 : ((0 : Int) < base)) (PreH6 : ((base + length) <= UINT_MAX)) (PreH7 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2)) (PreH8 : ( SimpleC.stdlib.glibc.strstr_lib.gs_short  bytes ho hl no 2 pos h1 h2)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos <= hl)) (PreH11 : (c = ((@Znth Int) ((ho + pos)) (bytes) ((0 : Int))))) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c < 256)) ,
  ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "h2" ) )) # UInt |-> (h2))
  ** ((( &( "h1" ) )) # UInt |-> (h1))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (ucharArray.full base length bytes)
|--
  “ (16 <= 31) ” &&
  “ ((0 : Int) <= 16) ”

noncomputable def strstr2_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (ne : Int) (pos : Int) (hs : Int) (h2 : Int) (h1 : Int) (c : Int) ,
forall (PreH1 : (c ≠ (0 : Int))) (PreH2 : (h1 ≠ h2)) (PreH3 : (ne = (base + no))) (PreH4 : (hs = ((base + ho) + pos))) (PreH5 : ((0 : Int) < base)) (PreH6 : ((base + length) <= UINT_MAX)) (PreH7 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2)) (PreH8 : ( SimpleC.stdlib.glibc.strstr_lib.gs_short  bytes ho hl no 2 pos h1 h2)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos <= hl)) (PreH11 : (c = ((@Znth Int) ((ho + pos)) (bytes) ((0 : Int))))) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c < 256)) ,
  ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "h2" ) )) # UInt |-> (h2))
  ** ((( &( "h1" ) )) # UInt |-> (h1))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (ucharArray.full base length bytes)
|--
  “ (16 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 16) ”

noncomputable def strstr2_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (ne : Int) (pos : Int) (hs : Int) (h2 : Int) (h1 : Int) (c : Int) ,
forall (PreH1 : (c ≠ (0 : Int))) (PreH2 : (h1 ≠ h2)) (PreH3 : (ne = (base + no))) (PreH4 : (hs = ((base + ho) + pos))) (PreH5 : ((0 : Int) < base)) (PreH6 : ((base + length) <= UINT_MAX)) (PreH7 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2)) (PreH8 : ( SimpleC.stdlib.glibc.strstr_lib.gs_short  bytes ho hl no 2 pos h1 h2)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos <= hl)) (PreH11 : (c = ((@Znth Int) ((ho + pos)) (bytes) ((0 : Int))))) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c < 256)) ,
  ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "h2" ) )) # UInt |-> ((Z.lor (unsigned_last_nbits ((Z.shiftl h2 16)) (32)) c)))
  ** ((( &( "h1" ) )) # UInt |-> (h1))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (ucharArray.full base length bytes)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def strstr2_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (ne : Int) (pos : Int) (hs : Int) (h2 : Int) (h1 : Int) (c : Int) ,
forall (PreH1 : (h1 ≠ h2)) (PreH2 : (h1 = h2)) (PreH3 : (ne = (base + no))) (PreH4 : (hs = ((base + ho) + pos))) (PreH5 : ((0 : Int) < base)) (PreH6 : ((base + length) <= UINT_MAX)) (PreH7 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2)) (PreH8 : ( SimpleC.stdlib.glibc.strstr_lib.gs_short  bytes ho hl no 2 pos h1 h2)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos <= hl)) (PreH11 : (c = ((@Znth Int) ((ho + pos)) (bytes) ((0 : Int))))) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c < 256)) ,
  ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "h2" ) )) # UInt |-> (h2))
  ** ((( &( "h1" ) )) # UInt |-> (h1))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (ucharArray.full base length bytes)
|--
  “ False ”

noncomputable def strstr2_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (ne : Int) (pos : Int) (hs : Int) (h2 : Int) (h1 : Int) (c : Int) ,
forall (PreH1 : (h1 = h2)) (PreH2 : (c = (0 : Int))) (PreH3 : (h1 ≠ h2)) (PreH4 : (ne = (base + no))) (PreH5 : (hs = ((base + ho) + pos))) (PreH6 : ((0 : Int) < base)) (PreH7 : ((base + length) <= UINT_MAX)) (PreH8 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2)) (PreH9 : ( SimpleC.stdlib.glibc.strstr_lib.gs_short  bytes ho hl no 2 pos h1 h2)) (PreH10 : ((0 : Int) <= pos)) (PreH11 : (pos <= hl)) (PreH12 : (c = ((@Znth Int) ((ho + pos)) (bytes) ((0 : Int))))) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c < 256)) ,
  ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "h2" ) )) # UInt |-> (h2))
  ** ((( &( "h1" ) )) # UInt |-> (h1))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (ucharArray.full base length bytes)
|--
  “ False ”

noncomputable def strstr2_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (ne : Int) (pos : Int) (hs : Int) (h2 : Int) (h1 : Int) (c : Int) ,
forall (PreH1 : (h1 = h2)) (PreH2 : (h1 = h2)) (PreH3 : (ne = (base + no))) (PreH4 : (hs = ((base + ho) + pos))) (PreH5 : ((0 : Int) < base)) (PreH6 : ((base + length) <= UINT_MAX)) (PreH7 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2)) (PreH8 : ( SimpleC.stdlib.glibc.strstr_lib.gs_short  bytes ho hl no 2 pos h1 h2)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos <= hl)) (PreH11 : (c = ((@Znth Int) ((ho + pos)) (bytes) ((0 : Int))))) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c < 256)) ,
  ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "h2" ) )) # UInt |-> (h2))
  ** ((( &( "h1" ) )) # UInt |-> (h1))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (ucharArray.full base length bytes)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def strstr2_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (ne : Int) (pos : Int) (hs : Int) (h2 : Int) (h1 : Int) (c : Int) ,
forall (PreH1 : (h1 ≠ h2)) (PreH2 : (c = (0 : Int))) (PreH3 : (h1 ≠ h2)) (PreH4 : (ne = (base + no))) (PreH5 : (hs = ((base + ho) + pos))) (PreH6 : ((0 : Int) < base)) (PreH7 : ((base + length) <= UINT_MAX)) (PreH8 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2)) (PreH9 : ( SimpleC.stdlib.glibc.strstr_lib.gs_short  bytes ho hl no 2 pos h1 h2)) (PreH10 : ((0 : Int) <= pos)) (PreH11 : (pos <= hl)) (PreH12 : (c = ((@Znth Int) ((ho + pos)) (bytes) ((0 : Int))))) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c < 256)) ,
  ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "h2" ) )) # UInt |-> (h2))
  ** ((( &( "h1" ) )) # UInt |-> (h1))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (ucharArray.full base length bytes)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def strstr2_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = ((@Znth Int) (ho) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 < 256)) (PreH4 : (retval_2 = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 < 256)) (PreH7 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval < 256)) (PreH10 : (hs = (base + ho))) (PreH11 : (ne = (base + no))) (PreH12 : ((0 : Int) < base)) (PreH13 : ((base + length) <= UINT_MAX)) (PreH14 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2)) ,
  (ucharArray.full base length bytes)
|--
  EX pos : Int,
  “ (ne = (base + no)) ” &&
  “ (hs = ((base + ho) + pos)) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_short  bytes ho hl no 2 pos (Z.lor (unsigned_last_nbits ((Z.shiftl retval 16)) (32)) retval_2) (0 : Int)) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos <= hl) ” &&
  “ (retval_3 = ((@Znth Int) ((ho + pos)) (bytes) ((0 : Int)))) ” &&
  “ ((0 : Int) <= retval_3) ” &&
  “ (retval_3 < 256) ”
  &&  (ucharArray.full base length bytes)
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = ((@Znth Int) (ho) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 < 256)) (PreH4 : (retval_2 = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 < 256)) (PreH7 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval < 256)) (PreH10 : (hs = (base + ho))) (PreH11 : (ne = (base + no))) (PreH12 : ((0 : Int) < base)) (PreH13 : ((base + length) <= UINT_MAX)) (PreH14 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2)) ,
  TT && emp 
|--
  EX pos : Int,
  “ ((base + ho) = ((base + ho) + pos)) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_short  bytes ho hl no 2 pos (Z.lor (unsigned_last_nbits ((Z.shiftl ((@Znth Int) (no) (bytes) ((0 : Int))) 16)) (32)) ((@Znth Int) ((no + 1)) (bytes) ((0 : Int)))) (0 : Int)) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos <= hl) ” &&
  “ (((@Znth Int) (ho) (bytes) ((0 : Int))) = ((@Znth Int) ((ho + pos)) (bytes) ((0 : Int)))) ”
  &&  emp
)

noncomputable def strstr2_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (ne : Int) (pos : Int) (hs : Int) (h2 : Int) (h1 : Int) (c : Int) (retval : Int) ,
forall (PreH1 : (retval = ((@Znth Int) (((hs + (1 * sizeof(UCHAR))) + ((-base) * sizeof(UCHAR)))) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 256)) (PreH4 : (c ≠ (0 : Int))) (PreH5 : (h1 ≠ h2)) (PreH6 : (ne = (base + no))) (PreH7 : (hs = ((base + ho) + pos))) (PreH8 : ((0 : Int) < base)) (PreH9 : ((base + length) <= UINT_MAX)) (PreH10 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2)) (PreH11 : ( SimpleC.stdlib.glibc.strstr_lib.gs_short  bytes ho hl no 2 pos h1 h2)) (PreH12 : ((0 : Int) <= pos)) (PreH13 : (pos <= hl)) (PreH14 : (c = ((@Znth Int) ((ho + pos)) (bytes) ((0 : Int))))) (PreH15 : ((0 : Int) <= c)) (PreH16 : (c < 256)) ,
  (ucharArray.full base length bytes)
|--
  EX pos_2 : Int,
  “ (ne = (base + no)) ” &&
  “ ((hs + (1 * sizeof(UCHAR))) = ((base + ho) + pos_2)) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_short  bytes ho hl no 2 pos_2 h1 (Z.lor (unsigned_last_nbits ((Z.shiftl h2 16)) (32)) c)) ” &&
  “ ((0 : Int) <= pos_2) ” &&
  “ (pos_2 <= hl) ” &&
  “ (retval = ((@Znth Int) ((ho + pos_2)) (bytes) ((0 : Int)))) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < 256) ”
  &&  (ucharArray.full base length bytes)
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (ne : Int) (pos : Int) (hs : Int) (h2 : Int) (h1 : Int) (c : Int) (retval : Int) ,
forall (PreH1 : (retval = ((@Znth Int) (((hs + (1 * sizeof(UCHAR))) + ((-base) * sizeof(UCHAR)))) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 256)) (PreH4 : (c ≠ (0 : Int))) (PreH5 : (h1 ≠ h2)) (PreH6 : (ne = (base + no))) (PreH7 : (hs = ((base + ho) + pos))) (PreH8 : ((0 : Int) < base)) (PreH9 : ((base + length) <= UINT_MAX)) (PreH10 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2)) (PreH11 : ( SimpleC.stdlib.glibc.strstr_lib.gs_short  bytes ho hl no 2 pos h1 h2)) (PreH12 : ((0 : Int) <= pos)) (PreH13 : (pos <= hl)) (PreH14 : (c = ((@Znth Int) ((ho + pos)) (bytes) ((0 : Int))))) (PreH15 : ((0 : Int) <= c)) (PreH16 : (c < 256)) ,
  TT && emp 
|--
  EX pos_2 : Int,
  “ ((((base + ho) + pos) + (1 * sizeof(UCHAR))) = ((base + ho) + pos_2)) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_short  bytes ho hl no 2 pos_2 h1 (Z.lor (unsigned_last_nbits ((Z.shiftl h2 16)) (32)) ((@Znth Int) ((ho + pos)) (bytes) ((0 : Int))))) ” &&
  “ ((0 : Int) <= pos_2) ” &&
  “ (pos_2 <= hl) ” &&
  “ (((@Znth Int) (((((base + ho) + pos) + (1 * sizeof(UCHAR))) + ((-base) * sizeof(UCHAR)))) (bytes) ((0 : Int))) = ((@Znth Int) ((ho + pos_2)) (bytes) ((0 : Int)))) ”
  &&  emp
)

noncomputable def strstr2_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (ne : Int) (pos : Int) (hs : Int) (h2 : Int) (h1 : Int) (c : Int) ,
forall (PreH1 : (h1 = h2)) (PreH2 : (h1 = h2)) (PreH3 : (ne = (base + no))) (PreH4 : (hs = ((base + ho) + pos))) (PreH5 : ((0 : Int) < base)) (PreH6 : ((base + length) <= UINT_MAX)) (PreH7 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2)) (PreH8 : ( SimpleC.stdlib.glibc.strstr_lib.gs_short  bytes ho hl no 2 pos h1 h2)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos <= hl)) (PreH11 : (c = ((@Znth Int) ((ho + pos)) (bytes) ((0 : Int))))) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c < 256)) ,
  (ucharArray.full base length bytes)
|--
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base ho hl no 2 (hs + ((-2) * sizeof(CHAR)))) ”
  &&  (ucharArray.full base length bytes)
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (ne : Int) (pos : Int) (hs : Int) (h2 : Int) (h1 : Int) (c : Int) ,
forall (PreH1 : (h1 = h2)) (PreH2 : (h1 = h2)) (PreH3 : (ne = (base + no))) (PreH4 : (hs = ((base + ho) + pos))) (PreH5 : ((0 : Int) < base)) (PreH6 : ((base + length) <= UINT_MAX)) (PreH7 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2)) (PreH8 : ( SimpleC.stdlib.glibc.strstr_lib.gs_short  bytes ho hl no 2 pos h1 h2)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos <= hl)) (PreH11 : (c = ((@Znth Int) ((ho + pos)) (bytes) ((0 : Int))))) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c < 256)) ,
  TT && emp 
|--
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base ho hl no 2 (((base + ho) + pos) + ((-2) * sizeof(CHAR)))) ”
  &&  emp
)

noncomputable def strstr2_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (ne : Int) (pos : Int) (hs : Int) (h2 : Int) (h1 : Int) (c : Int) ,
forall (PreH1 : (h1 = h2)) (PreH2 : (h1 = h2)) (PreH3 : (ne = (base + no))) (PreH4 : (hs = ((base + ho) + pos))) (PreH5 : ((0 : Int) < base)) (PreH6 : ((base + length) <= UINT_MAX)) (PreH7 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2)) (PreH8 : ( SimpleC.stdlib.glibc.strstr_lib.gs_short  bytes ho hl no 2 pos h1 h2)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos <= hl)) (PreH11 : (c = ((@Znth Int) ((ho + pos)) (bytes) ((0 : Int))))) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c < 256)) ,
  ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base ho hl no 2 (((base + ho) + pos) + ((-2) * sizeof(CHAR))))

noncomputable def strstr2_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (ne : Int) (pos : Int) (hs : Int) (h2 : Int) (h1 : Int) (c : Int) ,
forall (PreH1 : (h1 ≠ h2)) (PreH2 : (c = (0 : Int))) (PreH3 : (h1 ≠ h2)) (PreH4 : (ne = (base + no))) (PreH5 : (hs = ((base + ho) + pos))) (PreH6 : ((0 : Int) < base)) (PreH7 : ((base + length) <= UINT_MAX)) (PreH8 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2)) (PreH9 : ( SimpleC.stdlib.glibc.strstr_lib.gs_short  bytes ho hl no 2 pos h1 h2)) (PreH10 : ((0 : Int) <= pos)) (PreH11 : (pos <= hl)) (PreH12 : (c = ((@Znth Int) ((ho + pos)) (bytes) ((0 : Int))))) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c < 256)) ,
  (ucharArray.full base length bytes)
|--
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base ho hl no 2 (0 : Int)) ”
  &&  (ucharArray.full base length bytes)
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (ne : Int) (pos : Int) (hs : Int) (h2 : Int) (h1 : Int) (c : Int) ,
forall (PreH1 : (h1 ≠ h2)) (PreH2 : (c = (0 : Int))) (PreH3 : (h1 ≠ h2)) (PreH4 : (ne = (base + no))) (PreH5 : (hs = ((base + ho) + pos))) (PreH6 : ((0 : Int) < base)) (PreH7 : ((base + length) <= UINT_MAX)) (PreH8 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2)) (PreH9 : ( SimpleC.stdlib.glibc.strstr_lib.gs_short  bytes ho hl no 2 pos h1 h2)) (PreH10 : ((0 : Int) <= pos)) (PreH11 : (pos <= hl)) (PreH12 : (c = ((@Znth Int) ((ho + pos)) (bytes) ((0 : Int))))) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c < 256)) ,
  TT && emp 
|--
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base ho hl no 2 (0 : Int)) ”
  &&  emp
)

noncomputable def strstr2_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (ne : Int) (pos : Int) (hs : Int) (h2 : Int) (h1 : Int) (c : Int) ,
forall (PreH1 : (h1 ≠ h2)) (PreH2 : (c = (0 : Int))) (PreH3 : (h1 ≠ h2)) (PreH4 : (ne = (base + no))) (PreH5 : (hs = ((base + ho) + pos))) (PreH6 : ((0 : Int) < base)) (PreH7 : ((base + length) <= UINT_MAX)) (PreH8 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2)) (PreH9 : ( SimpleC.stdlib.glibc.strstr_lib.gs_short  bytes ho hl no 2 pos h1 h2)) (PreH10 : ((0 : Int) <= pos)) (PreH11 : (pos <= hl)) (PreH12 : (c = ((@Znth Int) ((ho + pos)) (bytes) ((0 : Int))))) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c < 256)) ,
  ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base ho hl no 2 (0 : Int))

noncomputable def strstr2_partial_solve_wit_1_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) ,
forall (PreH1 : (hs = (base + ho))) (PreH2 : (ne = (base + no))) (PreH3 : ((0 : Int) < base)) (PreH4 : ((base + length) <= UINT_MAX)) (PreH5 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2)) ,
  ((( &( "h1" ) )) # UInt |->_)
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** (ucharArray.full base length bytes)
|--
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ” &&
  “ (no < length) ” &&
  “ ((0 : Int) <= no) ”
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) ,
forall (PreH1 : (hs = (base + ho))) (PreH2 : (ne = (base + no))) (PreH3 : ((0 : Int) < base)) (PreH4 : ((base + length) <= UINT_MAX)) (PreH5 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2)) ,
  ((( &( "h1" ) )) # UInt |->_)
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** (ucharArray.full base length bytes)
|--
  “ ((0 : Int) <= no) ” &&
  “ (no < length) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ”
)

noncomputable def strstr2_partial_solve_wit_1_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) ,
forall (PreH1 : (hs = (base + ho))) (PreH2 : (ne = (base + no))) (PreH3 : ((0 : Int) < base)) (PreH4 : ((base + length) <= UINT_MAX)) (PreH5 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2)) ,
  ((( &( "h1" ) )) # UInt |->_)
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** (ucharArray.full base length bytes)
|--
  “ ((0 : Int) <= no) ”

noncomputable def strstr2_partial_solve_wit_1_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) ,
forall (PreH1 : (hs = (base + ho))) (PreH2 : (ne = (base + no))) (PreH3 : ((0 : Int) < base)) (PreH4 : ((base + length) <= UINT_MAX)) (PreH5 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2)) ,
  ((( &( "h1" ) )) # UInt |->_)
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** (ucharArray.full base length bytes)
|--
  “ (no < length) ”

noncomputable def strstr2_partial_solve_wit_1_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) ,
forall (PreH1 : (hs = (base + ho))) (PreH2 : (ne = (base + no))) (PreH3 : ((0 : Int) < base)) (PreH4 : ((base + length) <= UINT_MAX)) (PreH5 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2)) ,
  ((( &( "h1" ) )) # UInt |->_)
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** (ucharArray.full base length bytes)
|--
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ”

noncomputable def strstr2_partial_solve_wit_1_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) ,
forall (PreH1 : (hs = (base + ho))) (PreH2 : (ne = (base + no))) (PreH3 : ((0 : Int) < base)) (PreH4 : ((base + length) <= UINT_MAX)) (PreH5 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2)) ,
  (ucharArray.full base length bytes)
|--
  “ (ne = (base + no)) ” &&
  “ ((0 : Int) <= no) ” &&
  “ (no < length) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ” &&
  “ (hs = (base + ho)) ” &&
  “ (ne = (base + no)) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2) ”
  &&  (ucharArray.full base length bytes)

noncomputable def strstr2_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  strstr2_partial_solve_wit_1_pure (programVariables := programVariables) -> strstr2_partial_solve_wit_1_aux (programVariables := programVariables)

noncomputable def strstr2_partial_solve_wit_2_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) ,
forall (PreH1 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 256)) (PreH4 : (hs = (base + ho))) (PreH5 : (ne = (base + no))) (PreH6 : ((0 : Int) < base)) (PreH7 : ((base + length) <= UINT_MAX)) (PreH8 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "h1" ) )) # UInt |->_)
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
|--
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ” &&
  “ ((no + 1) < length) ” &&
  “ ((0 : Int) <= (no + 1)) ”
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) ,
forall (PreH1 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 256)) (PreH4 : (hs = (base + ho))) (PreH5 : (ne = (base + no))) (PreH6 : ((0 : Int) < base)) (PreH7 : ((base + length) <= UINT_MAX)) (PreH8 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "h1" ) )) # UInt |->_)
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
|--
  “ ((0 : Int) <= (no + 1)) ” &&
  “ ((no + 1) < length) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ”
)

noncomputable def strstr2_partial_solve_wit_2_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) ,
forall (PreH1 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 256)) (PreH4 : (hs = (base + ho))) (PreH5 : (ne = (base + no))) (PreH6 : ((0 : Int) < base)) (PreH7 : ((base + length) <= UINT_MAX)) (PreH8 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "h1" ) )) # UInt |->_)
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
|--
  “ ((0 : Int) <= (no + 1)) ”

noncomputable def strstr2_partial_solve_wit_2_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) ,
forall (PreH1 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 256)) (PreH4 : (hs = (base + ho))) (PreH5 : (ne = (base + no))) (PreH6 : ((0 : Int) < base)) (PreH7 : ((base + length) <= UINT_MAX)) (PreH8 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "h1" ) )) # UInt |->_)
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
|--
  “ ((no + 1) < length) ”

noncomputable def strstr2_partial_solve_wit_2_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) ,
forall (PreH1 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 256)) (PreH4 : (hs = (base + ho))) (PreH5 : (ne = (base + no))) (PreH6 : ((0 : Int) < base)) (PreH7 : ((base + length) <= UINT_MAX)) (PreH8 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "h1" ) )) # UInt |->_)
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
|--
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ”

noncomputable def strstr2_partial_solve_wit_2_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) ,
forall (PreH1 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 256)) (PreH4 : (hs = (base + ho))) (PreH5 : (ne = (base + no))) (PreH6 : ((0 : Int) < base)) (PreH7 : ((base + length) <= UINT_MAX)) (PreH8 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2)) ,
  (ucharArray.full base length bytes)
|--
  “ ((ne + (1 * sizeof(UCHAR))) = (base + (no + 1))) ” &&
  “ ((0 : Int) <= (no + 1)) ” &&
  “ ((no + 1) < length) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ” &&
  “ (retval = ((@Znth Int) (no) (bytes) ((0 : Int)))) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < 256) ” &&
  “ (hs = (base + ho)) ” &&
  “ (ne = (base + no)) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2) ”
  &&  (ucharArray.full base length bytes)

noncomputable def strstr2_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  strstr2_partial_solve_wit_2_pure (programVariables := programVariables) -> strstr2_partial_solve_wit_2_aux (programVariables := programVariables)

noncomputable def strstr2_partial_solve_wit_3_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH5 : ((0 : Int) <= retval)) (PreH6 : (retval < 256)) (PreH7 : (hs = (base + ho))) (PreH8 : (ne = (base + no))) (PreH9 : ((0 : Int) < base)) (PreH10 : ((base + length) <= UINT_MAX)) (PreH11 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2)) ,
  ((( &( "c" ) )) # Int |->_)
  ** ((( &( "h2" ) )) # UInt |-> ((0 : Int)))
  ** (ucharArray.full base length bytes)
  ** ((( &( "h1" ) )) # UInt |-> ((Z.lor (unsigned_last_nbits ((Z.shiftl retval 16)) (32)) retval_2)))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
|--
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ” &&
  “ (ho < length) ” &&
  “ ((0 : Int) <= ho) ”
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Z.lor (unsigned_last_nbits ((Z.shiftl retval 16)) (32)) retval_2) <= UINT_MAX)) (PreH2 : ((0 : Int) <= UINT_MAX)) (PreH3 : ((Z.lor (unsigned_last_nbits ((Z.shiftl retval 16)) (32)) retval_2) >= (0 : Int))) (PreH4 : ((0 : Int) >= (0 : Int))) (PreH5 : (retval_2 = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH6 : ((0 : Int) <= retval_2)) (PreH7 : (retval_2 < 256)) (PreH8 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH9 : ((0 : Int) <= retval)) (PreH10 : (retval < 256)) (PreH11 : (hs = (base + ho))) (PreH12 : (ne = (base + no))) (PreH13 : ((0 : Int) < base)) (PreH14 : ((base + length) <= UINT_MAX)) (PreH15 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2)) ,
  ((( &( "c" ) )) # Int |->_)
  ** ((( &( "h2" ) )) # UInt |-> ((0 : Int)))
  ** (ucharArray.full base length bytes)
  ** ((( &( "h1" ) )) # UInt |-> ((Z.lor (unsigned_last_nbits ((Z.shiftl retval 16)) (32)) retval_2)))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
|--
  “ ((0 : Int) <= ho) ” &&
  “ (ho < length) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ”
)

noncomputable def strstr2_partial_solve_wit_3_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Z.lor (unsigned_last_nbits ((Z.shiftl retval 16)) (32)) retval_2) <= UINT_MAX)) (PreH2 : ((0 : Int) <= UINT_MAX)) (PreH3 : ((Z.lor (unsigned_last_nbits ((Z.shiftl retval 16)) (32)) retval_2) >= (0 : Int))) (PreH4 : ((0 : Int) >= (0 : Int))) (PreH5 : (retval_2 = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH6 : ((0 : Int) <= retval_2)) (PreH7 : (retval_2 < 256)) (PreH8 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH9 : ((0 : Int) <= retval)) (PreH10 : (retval < 256)) (PreH11 : (hs = (base + ho))) (PreH12 : (ne = (base + no))) (PreH13 : ((0 : Int) < base)) (PreH14 : ((base + length) <= UINT_MAX)) (PreH15 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2)) ,
  ((( &( "c" ) )) # Int |->_)
  ** ((( &( "h2" ) )) # UInt |-> ((0 : Int)))
  ** (ucharArray.full base length bytes)
  ** ((( &( "h1" ) )) # UInt |-> ((Z.lor (unsigned_last_nbits ((Z.shiftl retval 16)) (32)) retval_2)))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
|--
  “ ((0 : Int) <= ho) ”

noncomputable def strstr2_partial_solve_wit_3_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Z.lor (unsigned_last_nbits ((Z.shiftl retval 16)) (32)) retval_2) <= UINT_MAX)) (PreH2 : ((0 : Int) <= UINT_MAX)) (PreH3 : ((Z.lor (unsigned_last_nbits ((Z.shiftl retval 16)) (32)) retval_2) >= (0 : Int))) (PreH4 : ((0 : Int) >= (0 : Int))) (PreH5 : (retval_2 = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH6 : ((0 : Int) <= retval_2)) (PreH7 : (retval_2 < 256)) (PreH8 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH9 : ((0 : Int) <= retval)) (PreH10 : (retval < 256)) (PreH11 : (hs = (base + ho))) (PreH12 : (ne = (base + no))) (PreH13 : ((0 : Int) < base)) (PreH14 : ((base + length) <= UINT_MAX)) (PreH15 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2)) ,
  ((( &( "c" ) )) # Int |->_)
  ** ((( &( "h2" ) )) # UInt |-> ((0 : Int)))
  ** (ucharArray.full base length bytes)
  ** ((( &( "h1" ) )) # UInt |-> ((Z.lor (unsigned_last_nbits ((Z.shiftl retval 16)) (32)) retval_2)))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
|--
  “ (ho < length) ”

noncomputable def strstr2_partial_solve_wit_3_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Z.lor (unsigned_last_nbits ((Z.shiftl retval 16)) (32)) retval_2) <= UINT_MAX)) (PreH2 : ((0 : Int) <= UINT_MAX)) (PreH3 : ((Z.lor (unsigned_last_nbits ((Z.shiftl retval 16)) (32)) retval_2) >= (0 : Int))) (PreH4 : ((0 : Int) >= (0 : Int))) (PreH5 : (retval_2 = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH6 : ((0 : Int) <= retval_2)) (PreH7 : (retval_2 < 256)) (PreH8 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH9 : ((0 : Int) <= retval)) (PreH10 : (retval < 256)) (PreH11 : (hs = (base + ho))) (PreH12 : (ne = (base + no))) (PreH13 : ((0 : Int) < base)) (PreH14 : ((base + length) <= UINT_MAX)) (PreH15 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2)) ,
  ((( &( "c" ) )) # Int |->_)
  ** ((( &( "h2" ) )) # UInt |-> ((0 : Int)))
  ** (ucharArray.full base length bytes)
  ** ((( &( "h1" ) )) # UInt |-> ((Z.lor (unsigned_last_nbits ((Z.shiftl retval 16)) (32)) retval_2)))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
|--
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ”

noncomputable def strstr2_partial_solve_wit_3_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH5 : ((0 : Int) <= retval)) (PreH6 : (retval < 256)) (PreH7 : (hs = (base + ho))) (PreH8 : (ne = (base + no))) (PreH9 : ((0 : Int) < base)) (PreH10 : ((base + length) <= UINT_MAX)) (PreH11 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2)) ,
  (ucharArray.full base length bytes)
|--
  “ (hs = (base + ho)) ” &&
  “ ((0 : Int) <= ho) ” &&
  “ (ho < length) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ” &&
  “ (retval_2 = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int)))) ” &&
  “ ((0 : Int) <= retval_2) ” &&
  “ (retval_2 < 256) ” &&
  “ (retval = ((@Znth Int) (no) (bytes) ((0 : Int)))) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < 256) ” &&
  “ (hs = (base + ho)) ” &&
  “ (ne = (base + no)) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2) ”
  &&  (ucharArray.full base length bytes)

noncomputable def strstr2_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  strstr2_partial_solve_wit_3_pure (programVariables := programVariables) -> strstr2_partial_solve_wit_3_aux (programVariables := programVariables)

noncomputable def strstr2_partial_solve_wit_4_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (ne : Int) (pos : Int) (hs : Int) (h2 : Int) (h1 : Int) (c : Int) ,
forall (PreH1 : (c ≠ (0 : Int))) (PreH2 : (h1 ≠ h2)) (PreH3 : (ne = (base + no))) (PreH4 : (hs = ((base + ho) + pos))) (PreH5 : ((0 : Int) < base)) (PreH6 : ((base + length) <= UINT_MAX)) (PreH7 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2)) (PreH8 : ( SimpleC.stdlib.glibc.strstr_lib.gs_short  bytes ho hl no 2 pos h1 h2)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos <= hl)) (PreH11 : (c = ((@Znth Int) ((ho + pos)) (bytes) ((0 : Int))))) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c < 256)) ,
  ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> ((hs + (1 * sizeof(UCHAR)))))
  ** ((( &( "h2" ) )) # UInt |-> ((Z.lor (unsigned_last_nbits ((Z.shiftl h2 16)) (32)) c)))
  ** ((( &( "h1" ) )) # UInt |-> (h1))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (ucharArray.full base length bytes)
|--
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ” &&
  “ (((((base + ho) + pos) + (1 * sizeof(UCHAR))) + ((-base) * sizeof(UCHAR))) < length) ” &&
  “ ((0 : Int) <= ((((base + ho) + pos) + (1 * sizeof(UCHAR))) + ((-base) * sizeof(UCHAR)))) ”
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (ne : Int) (pos : Int) (hs : Int) (h2 : Int) (h1 : Int) (c : Int) ,
forall (PreH1 : (h1 <= UINT_MAX)) (PreH2 : ((Z.lor (unsigned_last_nbits ((Z.shiftl h2 16)) (32)) c) <= UINT_MAX)) (PreH3 : (h1 >= (0 : Int))) (PreH4 : ((Z.lor (unsigned_last_nbits ((Z.shiftl h2 16)) (32)) c) >= (0 : Int))) (PreH5 : (c <= INT_MAX)) (PreH6 : (c >= INT_MIN)) (PreH7 : (c ≠ (0 : Int))) (PreH8 : (h1 ≠ h2)) (PreH9 : (ne = (base + no))) (PreH10 : (hs = ((base + ho) + pos))) (PreH11 : ((0 : Int) < base)) (PreH12 : ((base + length) <= UINT_MAX)) (PreH13 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2)) (PreH14 : ( SimpleC.stdlib.glibc.strstr_lib.gs_short  bytes ho hl no 2 pos h1 h2)) (PreH15 : ((0 : Int) <= pos)) (PreH16 : (pos <= hl)) (PreH17 : (c = ((@Znth Int) ((ho + pos)) (bytes) ((0 : Int))))) (PreH18 : ((0 : Int) <= c)) (PreH19 : (c < 256)) ,
  ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> ((hs + (1 * sizeof(UCHAR)))))
  ** ((( &( "h2" ) )) # UInt |-> ((Z.lor (unsigned_last_nbits ((Z.shiftl h2 16)) (32)) c)))
  ** ((( &( "h1" ) )) # UInt |-> (h1))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (ucharArray.full base length bytes)
|--
  “ ((0 : Int) <= ((((base + ho) + pos) + (1 * sizeof(UCHAR))) + ((-base) * sizeof(UCHAR)))) ” &&
  “ (((((base + ho) + pos) + (1 * sizeof(UCHAR))) + ((-base) * sizeof(UCHAR))) < length) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ”
)

noncomputable def strstr2_partial_solve_wit_4_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (ne : Int) (pos : Int) (hs : Int) (h2 : Int) (h1 : Int) (c : Int) ,
forall (PreH1 : (h1 <= UINT_MAX)) (PreH2 : ((Z.lor (unsigned_last_nbits ((Z.shiftl h2 16)) (32)) c) <= UINT_MAX)) (PreH3 : (h1 >= (0 : Int))) (PreH4 : ((Z.lor (unsigned_last_nbits ((Z.shiftl h2 16)) (32)) c) >= (0 : Int))) (PreH5 : (c <= INT_MAX)) (PreH6 : (c >= INT_MIN)) (PreH7 : (c ≠ (0 : Int))) (PreH8 : (h1 ≠ h2)) (PreH9 : (ne = (base + no))) (PreH10 : (hs = ((base + ho) + pos))) (PreH11 : ((0 : Int) < base)) (PreH12 : ((base + length) <= UINT_MAX)) (PreH13 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2)) (PreH14 : ( SimpleC.stdlib.glibc.strstr_lib.gs_short  bytes ho hl no 2 pos h1 h2)) (PreH15 : ((0 : Int) <= pos)) (PreH16 : (pos <= hl)) (PreH17 : (c = ((@Znth Int) ((ho + pos)) (bytes) ((0 : Int))))) (PreH18 : ((0 : Int) <= c)) (PreH19 : (c < 256)) ,
  ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> ((hs + (1 * sizeof(UCHAR)))))
  ** ((( &( "h2" ) )) # UInt |-> ((Z.lor (unsigned_last_nbits ((Z.shiftl h2 16)) (32)) c)))
  ** ((( &( "h1" ) )) # UInt |-> (h1))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (ucharArray.full base length bytes)
|--
  “ ((0 : Int) <= ((((base + ho) + pos) + (1 * sizeof(UCHAR))) + ((-base) * sizeof(UCHAR)))) ”

noncomputable def strstr2_partial_solve_wit_4_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (ne : Int) (pos : Int) (hs : Int) (h2 : Int) (h1 : Int) (c : Int) ,
forall (PreH1 : (h1 <= UINT_MAX)) (PreH2 : ((Z.lor (unsigned_last_nbits ((Z.shiftl h2 16)) (32)) c) <= UINT_MAX)) (PreH3 : (h1 >= (0 : Int))) (PreH4 : ((Z.lor (unsigned_last_nbits ((Z.shiftl h2 16)) (32)) c) >= (0 : Int))) (PreH5 : (c <= INT_MAX)) (PreH6 : (c >= INT_MIN)) (PreH7 : (c ≠ (0 : Int))) (PreH8 : (h1 ≠ h2)) (PreH9 : (ne = (base + no))) (PreH10 : (hs = ((base + ho) + pos))) (PreH11 : ((0 : Int) < base)) (PreH12 : ((base + length) <= UINT_MAX)) (PreH13 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2)) (PreH14 : ( SimpleC.stdlib.glibc.strstr_lib.gs_short  bytes ho hl no 2 pos h1 h2)) (PreH15 : ((0 : Int) <= pos)) (PreH16 : (pos <= hl)) (PreH17 : (c = ((@Znth Int) ((ho + pos)) (bytes) ((0 : Int))))) (PreH18 : ((0 : Int) <= c)) (PreH19 : (c < 256)) ,
  ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> ((hs + (1 * sizeof(UCHAR)))))
  ** ((( &( "h2" ) )) # UInt |-> ((Z.lor (unsigned_last_nbits ((Z.shiftl h2 16)) (32)) c)))
  ** ((( &( "h1" ) )) # UInt |-> (h1))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (ucharArray.full base length bytes)
|--
  “ (((((base + ho) + pos) + (1 * sizeof(UCHAR))) + ((-base) * sizeof(UCHAR))) < length) ”

noncomputable def strstr2_partial_solve_wit_4_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (ne : Int) (pos : Int) (hs : Int) (h2 : Int) (h1 : Int) (c : Int) ,
forall (PreH1 : (h1 <= UINT_MAX)) (PreH2 : ((Z.lor (unsigned_last_nbits ((Z.shiftl h2 16)) (32)) c) <= UINT_MAX)) (PreH3 : (h1 >= (0 : Int))) (PreH4 : ((Z.lor (unsigned_last_nbits ((Z.shiftl h2 16)) (32)) c) >= (0 : Int))) (PreH5 : (c <= INT_MAX)) (PreH6 : (c >= INT_MIN)) (PreH7 : (c ≠ (0 : Int))) (PreH8 : (h1 ≠ h2)) (PreH9 : (ne = (base + no))) (PreH10 : (hs = ((base + ho) + pos))) (PreH11 : ((0 : Int) < base)) (PreH12 : ((base + length) <= UINT_MAX)) (PreH13 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2)) (PreH14 : ( SimpleC.stdlib.glibc.strstr_lib.gs_short  bytes ho hl no 2 pos h1 h2)) (PreH15 : ((0 : Int) <= pos)) (PreH16 : (pos <= hl)) (PreH17 : (c = ((@Znth Int) ((ho + pos)) (bytes) ((0 : Int))))) (PreH18 : ((0 : Int) <= c)) (PreH19 : (c < 256)) ,
  ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> ((hs + (1 * sizeof(UCHAR)))))
  ** ((( &( "h2" ) )) # UInt |-> ((Z.lor (unsigned_last_nbits ((Z.shiftl h2 16)) (32)) c)))
  ** ((( &( "h1" ) )) # UInt |-> (h1))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (ucharArray.full base length bytes)
|--
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ”

noncomputable def strstr2_partial_solve_wit_4_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (ne : Int) (pos : Int) (hs : Int) (h2 : Int) (h1 : Int) (c : Int) ,
forall (PreH1 : (c ≠ (0 : Int))) (PreH2 : (h1 ≠ h2)) (PreH3 : (ne = (base + no))) (PreH4 : (hs = ((base + ho) + pos))) (PreH5 : ((0 : Int) < base)) (PreH6 : ((base + length) <= UINT_MAX)) (PreH7 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2)) (PreH8 : ( SimpleC.stdlib.glibc.strstr_lib.gs_short  bytes ho hl no 2 pos h1 h2)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos <= hl)) (PreH11 : (c = ((@Znth Int) ((ho + pos)) (bytes) ((0 : Int))))) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c < 256)) ,
  (ucharArray.full base length bytes)
|--
  “ ((hs + (1 * sizeof(UCHAR))) = (base + ((hs + (1 * sizeof(UCHAR))) + ((-base) * sizeof(UCHAR))))) ” &&
  “ ((0 : Int) <= ((hs + (1 * sizeof(UCHAR))) + ((-base) * sizeof(UCHAR)))) ” &&
  “ (((hs + (1 * sizeof(UCHAR))) + ((-base) * sizeof(UCHAR))) < length) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ” &&
  “ (c ≠ (0 : Int)) ” &&
  “ (h1 ≠ h2) ” &&
  “ (ne = (base + no)) ” &&
  “ (hs = ((base + ho) + pos)) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_short  bytes ho hl no 2 pos h1 h2) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos <= hl) ” &&
  “ (c = ((@Znth Int) ((ho + pos)) (bytes) ((0 : Int)))) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c < 256) ”
  &&  (ucharArray.full base length bytes)

noncomputable def strstr2_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  strstr2_partial_solve_wit_4_pure (programVariables := programVariables) -> strstr2_partial_solve_wit_4_aux (programVariables := programVariables)

noncomputable def strstr3_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 < 256)) (PreH4 : (retval_2 = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 < 256)) (PreH7 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval < 256)) (PreH10 : (hs = (base + ho))) (PreH11 : (ne = (base + no))) (PreH12 : ((0 : Int) < base)) (PreH13 : ((base + length) <= UINT_MAX)) (PreH14 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "h1" ) )) # UInt |->_)
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
|--
  “ ((Z.shiftl retval_3 8) <= ((Z.pow (2) (31)) - 1)) ” &&
  “ ((-(Z.pow (2) (31))) <= (Z.shiftl retval_3 8)) ” &&
  “ ((0 : Int) <= retval_3) ” &&
  “ (8 <= 31) ” &&
  “ ((0 : Int) <= 8) ”
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 < 256)) (PreH4 : (retval_2 = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 < 256)) (PreH7 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval < 256)) (PreH10 : (hs = (base + ho))) (PreH11 : (ne = (base + no))) (PreH12 : ((0 : Int) < base)) (PreH13 : ((base + length) <= UINT_MAX)) (PreH14 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "h1" ) )) # UInt |->_)
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
|--
  “ ((Z.shiftl retval_3 8) <= ((Z.pow (2) (31)) - 1)) ” &&
  “ ((-(Z.pow (2) (31))) <= (Z.shiftl retval_3 8)) ” &&
  “ ((0 : Int) <= retval_3) ” &&
  “ (8 <= 31) ” &&
  “ ((0 : Int) <= 8) ”
)

noncomputable def strstr3_safety_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 < 256)) (PreH4 : (retval_2 = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 < 256)) (PreH7 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval < 256)) (PreH10 : (hs = (base + ho))) (PreH11 : (ne = (base + no))) (PreH12 : ((0 : Int) < base)) (PreH13 : ((base + length) <= UINT_MAX)) (PreH14 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "h1" ) )) # UInt |->_)
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
|--
  “ ((Z.shiftl retval_3 8) <= ((Z.pow (2) (31)) - 1)) ”

noncomputable def strstr3_safety_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 < 256)) (PreH4 : (retval_2 = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 < 256)) (PreH7 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval < 256)) (PreH10 : (hs = (base + ho))) (PreH11 : (ne = (base + no))) (PreH12 : ((0 : Int) < base)) (PreH13 : ((base + length) <= UINT_MAX)) (PreH14 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "h1" ) )) # UInt |->_)
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
|--
  “ ((-(Z.pow (2) (31))) <= (Z.shiftl retval_3 8)) ”

noncomputable def strstr3_safety_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 < 256)) (PreH4 : (retval_2 = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 < 256)) (PreH7 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval < 256)) (PreH10 : (hs = (base + ho))) (PreH11 : (ne = (base + no))) (PreH12 : ((0 : Int) < base)) (PreH13 : ((base + length) <= UINT_MAX)) (PreH14 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "h1" ) )) # UInt |->_)
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
|--
  “ ((0 : Int) <= retval_3) ”

noncomputable def strstr3_safety_wit_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 < 256)) (PreH4 : (retval_2 = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 < 256)) (PreH7 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval < 256)) (PreH10 : (hs = (base + ho))) (PreH11 : (ne = (base + no))) (PreH12 : ((0 : Int) < base)) (PreH13 : ((base + length) <= UINT_MAX)) (PreH14 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "h1" ) )) # UInt |->_)
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
|--
  “ (8 <= 31) ”

noncomputable def strstr3_safety_wit_1_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 < 256)) (PreH4 : (retval_2 = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 < 256)) (PreH7 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval < 256)) (PreH10 : (hs = (base + ho))) (PreH11 : (ne = (base + no))) (PreH12 : ((0 : Int) < base)) (PreH13 : ((base + length) <= UINT_MAX)) (PreH14 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "h1" ) )) # UInt |->_)
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
|--
  “ ((0 : Int) <= 8) ”

noncomputable def strstr3_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH5 : ((0 : Int) <= retval)) (PreH6 : (retval < 256)) (PreH7 : (hs = (base + ho))) (PreH8 : (ne = (base + no))) (PreH9 : ((0 : Int) < base)) (PreH10 : ((base + length) <= UINT_MAX)) (PreH11 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "h1" ) )) # UInt |->_)
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
|--
  “ ((Z.shiftl retval_2 16) <= ((Z.pow (2) (31)) - 1)) ” &&
  “ ((-(Z.pow (2) (31))) <= (Z.shiftl retval_2 16)) ” &&
  “ ((0 : Int) <= retval_2) ” &&
  “ (16 <= 31) ” &&
  “ ((0 : Int) <= 16) ”
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH5 : ((0 : Int) <= retval)) (PreH6 : (retval < 256)) (PreH7 : (hs = (base + ho))) (PreH8 : (ne = (base + no))) (PreH9 : ((0 : Int) < base)) (PreH10 : ((base + length) <= UINT_MAX)) (PreH11 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "h1" ) )) # UInt |->_)
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
|--
  “ ((Z.shiftl retval_2 16) <= ((Z.pow (2) (31)) - 1)) ” &&
  “ ((-(Z.pow (2) (31))) <= (Z.shiftl retval_2 16)) ” &&
  “ ((0 : Int) <= retval_2) ” &&
  “ (16 <= 31) ” &&
  “ ((0 : Int) <= 16) ”
)

noncomputable def strstr3_safety_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH5 : ((0 : Int) <= retval)) (PreH6 : (retval < 256)) (PreH7 : (hs = (base + ho))) (PreH8 : (ne = (base + no))) (PreH9 : ((0 : Int) < base)) (PreH10 : ((base + length) <= UINT_MAX)) (PreH11 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "h1" ) )) # UInt |->_)
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
|--
  “ ((Z.shiftl retval_2 16) <= ((Z.pow (2) (31)) - 1)) ”

noncomputable def strstr3_safety_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH5 : ((0 : Int) <= retval)) (PreH6 : (retval < 256)) (PreH7 : (hs = (base + ho))) (PreH8 : (ne = (base + no))) (PreH9 : ((0 : Int) < base)) (PreH10 : ((base + length) <= UINT_MAX)) (PreH11 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "h1" ) )) # UInt |->_)
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
|--
  “ ((-(Z.pow (2) (31))) <= (Z.shiftl retval_2 16)) ”

noncomputable def strstr3_safety_wit_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH5 : ((0 : Int) <= retval)) (PreH6 : (retval < 256)) (PreH7 : (hs = (base + ho))) (PreH8 : (ne = (base + no))) (PreH9 : ((0 : Int) < base)) (PreH10 : ((base + length) <= UINT_MAX)) (PreH11 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "h1" ) )) # UInt |->_)
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
|--
  “ ((0 : Int) <= retval_2) ”

noncomputable def strstr3_safety_wit_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH5 : ((0 : Int) <= retval)) (PreH6 : (retval < 256)) (PreH7 : (hs = (base + ho))) (PreH8 : (ne = (base + no))) (PreH9 : ((0 : Int) < base)) (PreH10 : ((base + length) <= UINT_MAX)) (PreH11 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "h1" ) )) # UInt |->_)
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
|--
  “ (16 <= 31) ”

noncomputable def strstr3_safety_wit_2_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH5 : ((0 : Int) <= retval)) (PreH6 : (retval < 256)) (PreH7 : (hs = (base + ho))) (PreH8 : (ne = (base + no))) (PreH9 : ((0 : Int) < base)) (PreH10 : ((base + length) <= UINT_MAX)) (PreH11 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "h1" ) )) # UInt |->_)
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
|--
  “ ((0 : Int) <= 16) ”

noncomputable def strstr3_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) ,
forall (PreH1 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 256)) (PreH4 : (hs = (base + ho))) (PreH5 : (ne = (base + no))) (PreH6 : ((0 : Int) < base)) (PreH7 : ((base + length) <= UINT_MAX)) (PreH8 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "h1" ) )) # UInt |->_)
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
|--
  “ (24 <= 31) ” &&
  “ ((0 : Int) <= 24) ”

noncomputable def strstr3_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) ,
forall (PreH1 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 256)) (PreH4 : (hs = (base + ho))) (PreH5 : (ne = (base + no))) (PreH6 : ((0 : Int) < base)) (PreH7 : ((base + length) <= UINT_MAX)) (PreH8 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "h1" ) )) # UInt |->_)
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
|--
  “ (24 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 24) ”

noncomputable def strstr3_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) ,
forall (PreH1 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 256)) (PreH4 : (hs = (base + ho))) (PreH5 : (ne = (base + no))) (PreH6 : ((0 : Int) < base)) (PreH7 : ((base + length) <= UINT_MAX)) (PreH8 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "h1" ) )) # UInt |->_)
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def strstr3_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH5 : ((0 : Int) <= retval)) (PreH6 : (retval < 256)) (PreH7 : (hs = (base + ho))) (PreH8 : (ne = (base + no))) (PreH9 : ((0 : Int) < base)) (PreH10 : ((base + length) <= UINT_MAX)) (PreH11 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "h1" ) )) # UInt |->_)
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
|--
  “ (16 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 16) ”

noncomputable def strstr3_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH5 : ((0 : Int) <= retval)) (PreH6 : (retval < 256)) (PreH7 : (hs = (base + ho))) (PreH8 : (ne = (base + no))) (PreH9 : ((0 : Int) < base)) (PreH10 : ((base + length) <= UINT_MAX)) (PreH11 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "h1" ) )) # UInt |->_)
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def strstr3_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 < 256)) (PreH4 : (retval_2 = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 < 256)) (PreH7 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval < 256)) (PreH10 : (hs = (base + ho))) (PreH11 : (ne = (base + no))) (PreH12 : ((0 : Int) < base)) (PreH13 : ((base + length) <= UINT_MAX)) (PreH14 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "h1" ) )) # UInt |->_)
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
|--
  “ (8 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 8) ”

noncomputable def strstr3_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 < 256)) (PreH4 : (retval_2 = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 < 256)) (PreH7 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval < 256)) (PreH10 : (hs = (base + ho))) (PreH11 : (ne = (base + no))) (PreH12 : ((0 : Int) < base)) (PreH13 : ((base + length) <= UINT_MAX)) (PreH14 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) ,
  ((( &( "h2" ) )) # UInt |->_)
  ** (ucharArray.full base length bytes)
  ** ((( &( "h1" ) )) # UInt |-> ((Z.lor (Z.lor (unsigned_last_nbits ((Z.shiftl retval 24)) (32)) (unsigned_last_nbits ((Z.shiftl retval_2 16)) (32))) (unsigned_last_nbits ((Z.shiftl retval_3 8)) (32)))))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def strstr3_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (ne : Int) (pos : Int) (hs : Int) (h2 : Int) (h1 : Int) (c : Int) ,
forall (PreH1 : (h1 ≠ h2)) (PreH2 : (ne = (base + no))) (PreH3 : (hs = ((base + ho) + pos))) (PreH4 : ((0 : Int) < base)) (PreH5 : ((base + length) <= UINT_MAX)) (PreH6 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) (PreH7 : ( SimpleC.stdlib.glibc.strstr_lib.gs_short  bytes ho hl no 3 pos h1 h2)) (PreH8 : ((0 : Int) <= pos)) (PreH9 : (pos <= hl)) (PreH10 : (c = ((@Znth Int) ((ho + pos)) (bytes) ((0 : Int))))) (PreH11 : ((0 : Int) <= c)) (PreH12 : (c < 256)) ,
  ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "h2" ) )) # UInt |-> (h2))
  ** ((( &( "h1" ) )) # UInt |-> (h1))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (ucharArray.full base length bytes)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def strstr3_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (ne : Int) (pos : Int) (hs : Int) (h2 : Int) (h1 : Int) (c : Int) ,
forall (PreH1 : (c ≠ (0 : Int))) (PreH2 : (h1 ≠ h2)) (PreH3 : (ne = (base + no))) (PreH4 : (hs = ((base + ho) + pos))) (PreH5 : ((0 : Int) < base)) (PreH6 : ((base + length) <= UINT_MAX)) (PreH7 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) (PreH8 : ( SimpleC.stdlib.glibc.strstr_lib.gs_short  bytes ho hl no 3 pos h1 h2)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos <= hl)) (PreH11 : (c = ((@Znth Int) ((ho + pos)) (bytes) ((0 : Int))))) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c < 256)) ,
  ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "h2" ) )) # UInt |-> (h2))
  ** ((( &( "h1" ) )) # UInt |-> (h1))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (ucharArray.full base length bytes)
|--
  “ (8 <= 31) ” &&
  “ ((0 : Int) <= 8) ”

noncomputable def strstr3_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (ne : Int) (pos : Int) (hs : Int) (h2 : Int) (h1 : Int) (c : Int) ,
forall (PreH1 : (c ≠ (0 : Int))) (PreH2 : (h1 ≠ h2)) (PreH3 : (ne = (base + no))) (PreH4 : (hs = ((base + ho) + pos))) (PreH5 : ((0 : Int) < base)) (PreH6 : ((base + length) <= UINT_MAX)) (PreH7 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) (PreH8 : ( SimpleC.stdlib.glibc.strstr_lib.gs_short  bytes ho hl no 3 pos h1 h2)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos <= hl)) (PreH11 : (c = ((@Znth Int) ((ho + pos)) (bytes) ((0 : Int))))) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c < 256)) ,
  ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "h2" ) )) # UInt |-> (h2))
  ** ((( &( "h1" ) )) # UInt |-> (h1))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (ucharArray.full base length bytes)
|--
  “ (8 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 8) ”

noncomputable def strstr3_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (ne : Int) (pos : Int) (hs : Int) (h2 : Int) (h1 : Int) (c : Int) ,
forall (PreH1 : (c ≠ (0 : Int))) (PreH2 : (h1 ≠ h2)) (PreH3 : (ne = (base + no))) (PreH4 : (hs = ((base + ho) + pos))) (PreH5 : ((0 : Int) < base)) (PreH6 : ((base + length) <= UINT_MAX)) (PreH7 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) (PreH8 : ( SimpleC.stdlib.glibc.strstr_lib.gs_short  bytes ho hl no 3 pos h1 h2)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos <= hl)) (PreH11 : (c = ((@Znth Int) ((ho + pos)) (bytes) ((0 : Int))))) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c < 256)) ,
  ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "h2" ) )) # UInt |-> ((unsigned_last_nbits ((Z.shiftl (Z.lor h2 c) 8)) (32))))
  ** ((( &( "h1" ) )) # UInt |-> (h1))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (ucharArray.full base length bytes)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def strstr3_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (ne : Int) (pos : Int) (hs : Int) (h2 : Int) (h1 : Int) (c : Int) ,
forall (PreH1 : (h1 ≠ h2)) (PreH2 : (h1 = h2)) (PreH3 : (ne = (base + no))) (PreH4 : (hs = ((base + ho) + pos))) (PreH5 : ((0 : Int) < base)) (PreH6 : ((base + length) <= UINT_MAX)) (PreH7 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) (PreH8 : ( SimpleC.stdlib.glibc.strstr_lib.gs_short  bytes ho hl no 3 pos h1 h2)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos <= hl)) (PreH11 : (c = ((@Znth Int) ((ho + pos)) (bytes) ((0 : Int))))) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c < 256)) ,
  ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "h2" ) )) # UInt |-> (h2))
  ** ((( &( "h1" ) )) # UInt |-> (h1))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (ucharArray.full base length bytes)
|--
  “ False ”

noncomputable def strstr3_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (ne : Int) (pos : Int) (hs : Int) (h2 : Int) (h1 : Int) (c : Int) ,
forall (PreH1 : (h1 = h2)) (PreH2 : (c = (0 : Int))) (PreH3 : (h1 ≠ h2)) (PreH4 : (ne = (base + no))) (PreH5 : (hs = ((base + ho) + pos))) (PreH6 : ((0 : Int) < base)) (PreH7 : ((base + length) <= UINT_MAX)) (PreH8 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) (PreH9 : ( SimpleC.stdlib.glibc.strstr_lib.gs_short  bytes ho hl no 3 pos h1 h2)) (PreH10 : ((0 : Int) <= pos)) (PreH11 : (pos <= hl)) (PreH12 : (c = ((@Znth Int) ((ho + pos)) (bytes) ((0 : Int))))) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c < 256)) ,
  ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "h2" ) )) # UInt |-> (h2))
  ** ((( &( "h1" ) )) # UInt |-> (h1))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (ucharArray.full base length bytes)
|--
  “ False ”

noncomputable def strstr3_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (ne : Int) (pos : Int) (hs : Int) (h2 : Int) (h1 : Int) (c : Int) ,
forall (PreH1 : (h1 = h2)) (PreH2 : (h1 = h2)) (PreH3 : (ne = (base + no))) (PreH4 : (hs = ((base + ho) + pos))) (PreH5 : ((0 : Int) < base)) (PreH6 : ((base + length) <= UINT_MAX)) (PreH7 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) (PreH8 : ( SimpleC.stdlib.glibc.strstr_lib.gs_short  bytes ho hl no 3 pos h1 h2)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos <= hl)) (PreH11 : (c = ((@Znth Int) ((ho + pos)) (bytes) ((0 : Int))))) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c < 256)) ,
  ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "h2" ) )) # UInt |-> (h2))
  ** ((( &( "h1" ) )) # UInt |-> (h1))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (ucharArray.full base length bytes)
|--
  “ (3 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 3) ”

noncomputable def strstr3_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (ne : Int) (pos : Int) (hs : Int) (h2 : Int) (h1 : Int) (c : Int) ,
forall (PreH1 : (h1 ≠ h2)) (PreH2 : (c = (0 : Int))) (PreH3 : (h1 ≠ h2)) (PreH4 : (ne = (base + no))) (PreH5 : (hs = ((base + ho) + pos))) (PreH6 : ((0 : Int) < base)) (PreH7 : ((base + length) <= UINT_MAX)) (PreH8 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) (PreH9 : ( SimpleC.stdlib.glibc.strstr_lib.gs_short  bytes ho hl no 3 pos h1 h2)) (PreH10 : ((0 : Int) <= pos)) (PreH11 : (pos <= hl)) (PreH12 : (c = ((@Znth Int) ((ho + pos)) (bytes) ((0 : Int))))) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c < 256)) ,
  ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "h2" ) )) # UInt |-> (h2))
  ** ((( &( "h1" ) )) # UInt |-> (h1))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (ucharArray.full base length bytes)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def strstr3_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval_4 = ((@Znth Int) (ho) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval_4)) (PreH3 : (retval_4 < 256)) (PreH4 : (retval_3 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH5 : ((0 : Int) <= retval_3)) (PreH6 : (retval_3 < 256)) (PreH7 : (retval_2 = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH8 : ((0 : Int) <= retval_2)) (PreH9 : (retval_2 < 256)) (PreH10 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH11 : ((0 : Int) <= retval)) (PreH12 : (retval < 256)) (PreH13 : (hs = (base + ho))) (PreH14 : (ne = (base + no))) (PreH15 : ((0 : Int) < base)) (PreH16 : ((base + length) <= UINT_MAX)) (PreH17 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) ,
  (ucharArray.full base length bytes)
|--
  EX pos : Int,
  “ (ne = (base + no)) ” &&
  “ (hs = ((base + ho) + pos)) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_short  bytes ho hl no 3 pos (Z.lor (Z.lor (unsigned_last_nbits ((Z.shiftl retval 24)) (32)) (unsigned_last_nbits ((Z.shiftl retval_2 16)) (32))) (unsigned_last_nbits ((Z.shiftl retval_3 8)) (32))) (0 : Int)) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos <= hl) ” &&
  “ (retval_4 = ((@Znth Int) ((ho + pos)) (bytes) ((0 : Int)))) ” &&
  “ ((0 : Int) <= retval_4) ” &&
  “ (retval_4 < 256) ”
  &&  (ucharArray.full base length bytes)
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval_4 = ((@Znth Int) (ho) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval_4)) (PreH3 : (retval_4 < 256)) (PreH4 : (retval_3 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH5 : ((0 : Int) <= retval_3)) (PreH6 : (retval_3 < 256)) (PreH7 : (retval_2 = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH8 : ((0 : Int) <= retval_2)) (PreH9 : (retval_2 < 256)) (PreH10 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH11 : ((0 : Int) <= retval)) (PreH12 : (retval < 256)) (PreH13 : (hs = (base + ho))) (PreH14 : (ne = (base + no))) (PreH15 : ((0 : Int) < base)) (PreH16 : ((base + length) <= UINT_MAX)) (PreH17 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) ,
  TT && emp 
|--
  EX pos : Int,
  “ ((base + ho) = ((base + ho) + pos)) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_short  bytes ho hl no 3 pos (Z.lor (Z.lor (unsigned_last_nbits ((Z.shiftl ((@Znth Int) (no) (bytes) ((0 : Int))) 24)) (32)) (unsigned_last_nbits ((Z.shiftl ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))) 16)) (32))) (unsigned_last_nbits ((Z.shiftl ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))) 8)) (32))) (0 : Int)) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos <= hl) ” &&
  “ (((@Znth Int) (ho) (bytes) ((0 : Int))) = ((@Znth Int) ((ho + pos)) (bytes) ((0 : Int)))) ”
  &&  emp
)

noncomputable def strstr3_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (ne : Int) (pos : Int) (hs : Int) (h2 : Int) (h1 : Int) (c : Int) (retval : Int) ,
forall (PreH1 : (retval = ((@Znth Int) (((hs + (1 * sizeof(UCHAR))) + ((-base) * sizeof(UCHAR)))) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 256)) (PreH4 : (c ≠ (0 : Int))) (PreH5 : (h1 ≠ h2)) (PreH6 : (ne = (base + no))) (PreH7 : (hs = ((base + ho) + pos))) (PreH8 : ((0 : Int) < base)) (PreH9 : ((base + length) <= UINT_MAX)) (PreH10 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) (PreH11 : ( SimpleC.stdlib.glibc.strstr_lib.gs_short  bytes ho hl no 3 pos h1 h2)) (PreH12 : ((0 : Int) <= pos)) (PreH13 : (pos <= hl)) (PreH14 : (c = ((@Znth Int) ((ho + pos)) (bytes) ((0 : Int))))) (PreH15 : ((0 : Int) <= c)) (PreH16 : (c < 256)) ,
  (ucharArray.full base length bytes)
|--
  EX pos_2 : Int,
  “ (ne = (base + no)) ” &&
  “ ((hs + (1 * sizeof(UCHAR))) = ((base + ho) + pos_2)) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_short  bytes ho hl no 3 pos_2 h1 (unsigned_last_nbits ((Z.shiftl (Z.lor h2 c) 8)) (32))) ” &&
  “ ((0 : Int) <= pos_2) ” &&
  “ (pos_2 <= hl) ” &&
  “ (retval = ((@Znth Int) ((ho + pos_2)) (bytes) ((0 : Int)))) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < 256) ”
  &&  (ucharArray.full base length bytes)
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (ne : Int) (pos : Int) (hs : Int) (h2 : Int) (h1 : Int) (c : Int) (retval : Int) ,
forall (PreH1 : (retval = ((@Znth Int) (((hs + (1 * sizeof(UCHAR))) + ((-base) * sizeof(UCHAR)))) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 256)) (PreH4 : (c ≠ (0 : Int))) (PreH5 : (h1 ≠ h2)) (PreH6 : (ne = (base + no))) (PreH7 : (hs = ((base + ho) + pos))) (PreH8 : ((0 : Int) < base)) (PreH9 : ((base + length) <= UINT_MAX)) (PreH10 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) (PreH11 : ( SimpleC.stdlib.glibc.strstr_lib.gs_short  bytes ho hl no 3 pos h1 h2)) (PreH12 : ((0 : Int) <= pos)) (PreH13 : (pos <= hl)) (PreH14 : (c = ((@Znth Int) ((ho + pos)) (bytes) ((0 : Int))))) (PreH15 : ((0 : Int) <= c)) (PreH16 : (c < 256)) ,
  TT && emp 
|--
  EX pos_2 : Int,
  “ ((((base + ho) + pos) + (1 * sizeof(UCHAR))) = ((base + ho) + pos_2)) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_short  bytes ho hl no 3 pos_2 h1 (unsigned_last_nbits ((Z.shiftl (Z.lor h2 ((@Znth Int) ((ho + pos)) (bytes) ((0 : Int)))) 8)) (32))) ” &&
  “ ((0 : Int) <= pos_2) ” &&
  “ (pos_2 <= hl) ” &&
  “ (((@Znth Int) (((((base + ho) + pos) + (1 * sizeof(UCHAR))) + ((-base) * sizeof(UCHAR)))) (bytes) ((0 : Int))) = ((@Znth Int) ((ho + pos_2)) (bytes) ((0 : Int)))) ”
  &&  emp
)

noncomputable def strstr3_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (ne : Int) (pos : Int) (hs : Int) (h2 : Int) (h1 : Int) (c : Int) ,
forall (PreH1 : (h1 = h2)) (PreH2 : (h1 = h2)) (PreH3 : (ne = (base + no))) (PreH4 : (hs = ((base + ho) + pos))) (PreH5 : ((0 : Int) < base)) (PreH6 : ((base + length) <= UINT_MAX)) (PreH7 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) (PreH8 : ( SimpleC.stdlib.glibc.strstr_lib.gs_short  bytes ho hl no 3 pos h1 h2)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos <= hl)) (PreH11 : (c = ((@Znth Int) ((ho + pos)) (bytes) ((0 : Int))))) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c < 256)) ,
  (ucharArray.full base length bytes)
|--
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base ho hl no 3 (hs + ((-3) * sizeof(CHAR)))) ”
  &&  (ucharArray.full base length bytes)
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (ne : Int) (pos : Int) (hs : Int) (h2 : Int) (h1 : Int) (c : Int) ,
forall (PreH1 : (h1 = h2)) (PreH2 : (h1 = h2)) (PreH3 : (ne = (base + no))) (PreH4 : (hs = ((base + ho) + pos))) (PreH5 : ((0 : Int) < base)) (PreH6 : ((base + length) <= UINT_MAX)) (PreH7 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) (PreH8 : ( SimpleC.stdlib.glibc.strstr_lib.gs_short  bytes ho hl no 3 pos h1 h2)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos <= hl)) (PreH11 : (c = ((@Znth Int) ((ho + pos)) (bytes) ((0 : Int))))) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c < 256)) ,
  TT && emp 
|--
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base ho hl no 3 (((base + ho) + pos) + ((-3) * sizeof(CHAR)))) ”
  &&  emp
)

noncomputable def strstr3_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (ne : Int) (pos : Int) (hs : Int) (h2 : Int) (h1 : Int) (c : Int) ,
forall (PreH1 : (h1 = h2)) (PreH2 : (h1 = h2)) (PreH3 : (ne = (base + no))) (PreH4 : (hs = ((base + ho) + pos))) (PreH5 : ((0 : Int) < base)) (PreH6 : ((base + length) <= UINT_MAX)) (PreH7 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) (PreH8 : ( SimpleC.stdlib.glibc.strstr_lib.gs_short  bytes ho hl no 3 pos h1 h2)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos <= hl)) (PreH11 : (c = ((@Znth Int) ((ho + pos)) (bytes) ((0 : Int))))) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c < 256)) ,
  ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base ho hl no 3 (((base + ho) + pos) + ((-3) * sizeof(CHAR))))

noncomputable def strstr3_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (ne : Int) (pos : Int) (hs : Int) (h2 : Int) (h1 : Int) (c : Int) ,
forall (PreH1 : (h1 ≠ h2)) (PreH2 : (c = (0 : Int))) (PreH3 : (h1 ≠ h2)) (PreH4 : (ne = (base + no))) (PreH5 : (hs = ((base + ho) + pos))) (PreH6 : ((0 : Int) < base)) (PreH7 : ((base + length) <= UINT_MAX)) (PreH8 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) (PreH9 : ( SimpleC.stdlib.glibc.strstr_lib.gs_short  bytes ho hl no 3 pos h1 h2)) (PreH10 : ((0 : Int) <= pos)) (PreH11 : (pos <= hl)) (PreH12 : (c = ((@Znth Int) ((ho + pos)) (bytes) ((0 : Int))))) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c < 256)) ,
  (ucharArray.full base length bytes)
|--
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base ho hl no 3 (0 : Int)) ”
  &&  (ucharArray.full base length bytes)
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (ne : Int) (pos : Int) (hs : Int) (h2 : Int) (h1 : Int) (c : Int) ,
forall (PreH1 : (h1 ≠ h2)) (PreH2 : (c = (0 : Int))) (PreH3 : (h1 ≠ h2)) (PreH4 : (ne = (base + no))) (PreH5 : (hs = ((base + ho) + pos))) (PreH6 : ((0 : Int) < base)) (PreH7 : ((base + length) <= UINT_MAX)) (PreH8 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) (PreH9 : ( SimpleC.stdlib.glibc.strstr_lib.gs_short  bytes ho hl no 3 pos h1 h2)) (PreH10 : ((0 : Int) <= pos)) (PreH11 : (pos <= hl)) (PreH12 : (c = ((@Znth Int) ((ho + pos)) (bytes) ((0 : Int))))) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c < 256)) ,
  TT && emp 
|--
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base ho hl no 3 (0 : Int)) ”
  &&  emp
)

noncomputable def strstr3_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (ne : Int) (pos : Int) (hs : Int) (h2 : Int) (h1 : Int) (c : Int) ,
forall (PreH1 : (h1 ≠ h2)) (PreH2 : (c = (0 : Int))) (PreH3 : (h1 ≠ h2)) (PreH4 : (ne = (base + no))) (PreH5 : (hs = ((base + ho) + pos))) (PreH6 : ((0 : Int) < base)) (PreH7 : ((base + length) <= UINT_MAX)) (PreH8 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) (PreH9 : ( SimpleC.stdlib.glibc.strstr_lib.gs_short  bytes ho hl no 3 pos h1 h2)) (PreH10 : ((0 : Int) <= pos)) (PreH11 : (pos <= hl)) (PreH12 : (c = ((@Znth Int) ((ho + pos)) (bytes) ((0 : Int))))) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c < 256)) ,
  ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base ho hl no 3 (0 : Int))

noncomputable def strstr3_partial_solve_wit_1_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) ,
forall (PreH1 : (hs = (base + ho))) (PreH2 : (ne = (base + no))) (PreH3 : ((0 : Int) < base)) (PreH4 : ((base + length) <= UINT_MAX)) (PreH5 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) ,
  ((( &( "h1" ) )) # UInt |->_)
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** (ucharArray.full base length bytes)
|--
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ” &&
  “ (no < length) ” &&
  “ ((0 : Int) <= no) ”
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) ,
forall (PreH1 : (hs = (base + ho))) (PreH2 : (ne = (base + no))) (PreH3 : ((0 : Int) < base)) (PreH4 : ((base + length) <= UINT_MAX)) (PreH5 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) ,
  ((( &( "h1" ) )) # UInt |->_)
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** (ucharArray.full base length bytes)
|--
  “ ((0 : Int) <= no) ” &&
  “ (no < length) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ”
)

noncomputable def strstr3_partial_solve_wit_1_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) ,
forall (PreH1 : (hs = (base + ho))) (PreH2 : (ne = (base + no))) (PreH3 : ((0 : Int) < base)) (PreH4 : ((base + length) <= UINT_MAX)) (PreH5 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) ,
  ((( &( "h1" ) )) # UInt |->_)
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** (ucharArray.full base length bytes)
|--
  “ ((0 : Int) <= no) ”

noncomputable def strstr3_partial_solve_wit_1_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) ,
forall (PreH1 : (hs = (base + ho))) (PreH2 : (ne = (base + no))) (PreH3 : ((0 : Int) < base)) (PreH4 : ((base + length) <= UINT_MAX)) (PreH5 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) ,
  ((( &( "h1" ) )) # UInt |->_)
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** (ucharArray.full base length bytes)
|--
  “ (no < length) ”

noncomputable def strstr3_partial_solve_wit_1_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) ,
forall (PreH1 : (hs = (base + ho))) (PreH2 : (ne = (base + no))) (PreH3 : ((0 : Int) < base)) (PreH4 : ((base + length) <= UINT_MAX)) (PreH5 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) ,
  ((( &( "h1" ) )) # UInt |->_)
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** (ucharArray.full base length bytes)
|--
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ”

noncomputable def strstr3_partial_solve_wit_1_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) ,
forall (PreH1 : (hs = (base + ho))) (PreH2 : (ne = (base + no))) (PreH3 : ((0 : Int) < base)) (PreH4 : ((base + length) <= UINT_MAX)) (PreH5 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) ,
  (ucharArray.full base length bytes)
|--
  “ (ne = (base + no)) ” &&
  “ ((0 : Int) <= no) ” &&
  “ (no < length) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ” &&
  “ (hs = (base + ho)) ” &&
  “ (ne = (base + no)) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3) ”
  &&  (ucharArray.full base length bytes)

noncomputable def strstr3_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  strstr3_partial_solve_wit_1_pure (programVariables := programVariables) -> strstr3_partial_solve_wit_1_aux (programVariables := programVariables)

noncomputable def strstr3_partial_solve_wit_2_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) ,
forall (PreH1 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 256)) (PreH4 : (hs = (base + ho))) (PreH5 : (ne = (base + no))) (PreH6 : ((0 : Int) < base)) (PreH7 : ((base + length) <= UINT_MAX)) (PreH8 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "h1" ) )) # UInt |->_)
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
|--
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ” &&
  “ ((no + 1) < length) ” &&
  “ ((0 : Int) <= (no + 1)) ”
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) ,
forall (PreH1 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 256)) (PreH4 : (hs = (base + ho))) (PreH5 : (ne = (base + no))) (PreH6 : ((0 : Int) < base)) (PreH7 : ((base + length) <= UINT_MAX)) (PreH8 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "h1" ) )) # UInt |->_)
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
|--
  “ ((0 : Int) <= (no + 1)) ” &&
  “ ((no + 1) < length) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ”
)

noncomputable def strstr3_partial_solve_wit_2_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) ,
forall (PreH1 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 256)) (PreH4 : (hs = (base + ho))) (PreH5 : (ne = (base + no))) (PreH6 : ((0 : Int) < base)) (PreH7 : ((base + length) <= UINT_MAX)) (PreH8 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "h1" ) )) # UInt |->_)
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
|--
  “ ((0 : Int) <= (no + 1)) ”

noncomputable def strstr3_partial_solve_wit_2_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) ,
forall (PreH1 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 256)) (PreH4 : (hs = (base + ho))) (PreH5 : (ne = (base + no))) (PreH6 : ((0 : Int) < base)) (PreH7 : ((base + length) <= UINT_MAX)) (PreH8 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "h1" ) )) # UInt |->_)
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
|--
  “ ((no + 1) < length) ”

noncomputable def strstr3_partial_solve_wit_2_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) ,
forall (PreH1 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 256)) (PreH4 : (hs = (base + ho))) (PreH5 : (ne = (base + no))) (PreH6 : ((0 : Int) < base)) (PreH7 : ((base + length) <= UINT_MAX)) (PreH8 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "h1" ) )) # UInt |->_)
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
|--
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ”

noncomputable def strstr3_partial_solve_wit_2_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) ,
forall (PreH1 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 256)) (PreH4 : (hs = (base + ho))) (PreH5 : (ne = (base + no))) (PreH6 : ((0 : Int) < base)) (PreH7 : ((base + length) <= UINT_MAX)) (PreH8 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) ,
  (ucharArray.full base length bytes)
|--
  “ ((ne + (1 * sizeof(UCHAR))) = (base + (no + 1))) ” &&
  “ ((0 : Int) <= (no + 1)) ” &&
  “ ((no + 1) < length) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ” &&
  “ (retval = ((@Znth Int) (no) (bytes) ((0 : Int)))) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < 256) ” &&
  “ (hs = (base + ho)) ” &&
  “ (ne = (base + no)) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3) ”
  &&  (ucharArray.full base length bytes)

noncomputable def strstr3_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  strstr3_partial_solve_wit_2_pure (programVariables := programVariables) -> strstr3_partial_solve_wit_2_aux (programVariables := programVariables)

noncomputable def strstr3_partial_solve_wit_3_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH5 : ((0 : Int) <= retval)) (PreH6 : (retval < 256)) (PreH7 : (hs = (base + ho))) (PreH8 : (ne = (base + no))) (PreH9 : ((0 : Int) < base)) (PreH10 : ((base + length) <= UINT_MAX)) (PreH11 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "h1" ) )) # UInt |->_)
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
|--
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ” &&
  “ ((no + 2) < length) ” &&
  “ ((0 : Int) <= (no + 2)) ”
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH5 : ((0 : Int) <= retval)) (PreH6 : (retval < 256)) (PreH7 : (hs = (base + ho))) (PreH8 : (ne = (base + no))) (PreH9 : ((0 : Int) < base)) (PreH10 : ((base + length) <= UINT_MAX)) (PreH11 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "h1" ) )) # UInt |->_)
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
|--
  “ ((0 : Int) <= (no + 2)) ” &&
  “ ((no + 2) < length) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ”
)

noncomputable def strstr3_partial_solve_wit_3_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH5 : ((0 : Int) <= retval)) (PreH6 : (retval < 256)) (PreH7 : (hs = (base + ho))) (PreH8 : (ne = (base + no))) (PreH9 : ((0 : Int) < base)) (PreH10 : ((base + length) <= UINT_MAX)) (PreH11 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "h1" ) )) # UInt |->_)
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
|--
  “ ((0 : Int) <= (no + 2)) ”

noncomputable def strstr3_partial_solve_wit_3_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH5 : ((0 : Int) <= retval)) (PreH6 : (retval < 256)) (PreH7 : (hs = (base + ho))) (PreH8 : (ne = (base + no))) (PreH9 : ((0 : Int) < base)) (PreH10 : ((base + length) <= UINT_MAX)) (PreH11 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "h1" ) )) # UInt |->_)
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
|--
  “ ((no + 2) < length) ”

noncomputable def strstr3_partial_solve_wit_3_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH5 : ((0 : Int) <= retval)) (PreH6 : (retval < 256)) (PreH7 : (hs = (base + ho))) (PreH8 : (ne = (base + no))) (PreH9 : ((0 : Int) < base)) (PreH10 : ((base + length) <= UINT_MAX)) (PreH11 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "h1" ) )) # UInt |->_)
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
|--
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ”

noncomputable def strstr3_partial_solve_wit_3_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH5 : ((0 : Int) <= retval)) (PreH6 : (retval < 256)) (PreH7 : (hs = (base + ho))) (PreH8 : (ne = (base + no))) (PreH9 : ((0 : Int) < base)) (PreH10 : ((base + length) <= UINT_MAX)) (PreH11 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) ,
  (ucharArray.full base length bytes)
|--
  “ ((ne + (2 * sizeof(UCHAR))) = (base + (no + 2))) ” &&
  “ ((0 : Int) <= (no + 2)) ” &&
  “ ((no + 2) < length) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ” &&
  “ (retval_2 = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int)))) ” &&
  “ ((0 : Int) <= retval_2) ” &&
  “ (retval_2 < 256) ” &&
  “ (retval = ((@Znth Int) (no) (bytes) ((0 : Int)))) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < 256) ” &&
  “ (hs = (base + ho)) ” &&
  “ (ne = (base + no)) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3) ”
  &&  (ucharArray.full base length bytes)

noncomputable def strstr3_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  strstr3_partial_solve_wit_3_pure (programVariables := programVariables) -> strstr3_partial_solve_wit_3_aux (programVariables := programVariables)

noncomputable def strstr3_partial_solve_wit_4_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 < 256)) (PreH4 : (retval_2 = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 < 256)) (PreH7 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval < 256)) (PreH10 : (hs = (base + ho))) (PreH11 : (ne = (base + no))) (PreH12 : ((0 : Int) < base)) (PreH13 : ((base + length) <= UINT_MAX)) (PreH14 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) ,
  ((( &( "c" ) )) # Int |->_)
  ** ((( &( "h2" ) )) # UInt |-> ((0 : Int)))
  ** (ucharArray.full base length bytes)
  ** ((( &( "h1" ) )) # UInt |-> ((Z.lor (Z.lor (unsigned_last_nbits ((Z.shiftl retval 24)) (32)) (unsigned_last_nbits ((Z.shiftl retval_2 16)) (32))) (unsigned_last_nbits ((Z.shiftl retval_3 8)) (32)))))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
|--
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ” &&
  “ (ho < length) ” &&
  “ ((0 : Int) <= ho) ”
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : ((Z.lor (Z.lor (unsigned_last_nbits ((Z.shiftl retval 24)) (32)) (unsigned_last_nbits ((Z.shiftl retval_2 16)) (32))) (unsigned_last_nbits ((Z.shiftl retval_3 8)) (32))) <= UINT_MAX)) (PreH2 : ((0 : Int) <= UINT_MAX)) (PreH3 : ((Z.lor (Z.lor (unsigned_last_nbits ((Z.shiftl retval 24)) (32)) (unsigned_last_nbits ((Z.shiftl retval_2 16)) (32))) (unsigned_last_nbits ((Z.shiftl retval_3 8)) (32))) >= (0 : Int))) (PreH4 : ((0 : Int) >= (0 : Int))) (PreH5 : (retval_3 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH6 : ((0 : Int) <= retval_3)) (PreH7 : (retval_3 < 256)) (PreH8 : (retval_2 = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH9 : ((0 : Int) <= retval_2)) (PreH10 : (retval_2 < 256)) (PreH11 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH12 : ((0 : Int) <= retval)) (PreH13 : (retval < 256)) (PreH14 : (hs = (base + ho))) (PreH15 : (ne = (base + no))) (PreH16 : ((0 : Int) < base)) (PreH17 : ((base + length) <= UINT_MAX)) (PreH18 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) ,
  ((( &( "c" ) )) # Int |->_)
  ** ((( &( "h2" ) )) # UInt |-> ((0 : Int)))
  ** (ucharArray.full base length bytes)
  ** ((( &( "h1" ) )) # UInt |-> ((Z.lor (Z.lor (unsigned_last_nbits ((Z.shiftl retval 24)) (32)) (unsigned_last_nbits ((Z.shiftl retval_2 16)) (32))) (unsigned_last_nbits ((Z.shiftl retval_3 8)) (32)))))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
|--
  “ ((0 : Int) <= ho) ” &&
  “ (ho < length) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ”
)

noncomputable def strstr3_partial_solve_wit_4_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : ((Z.lor (Z.lor (unsigned_last_nbits ((Z.shiftl retval 24)) (32)) (unsigned_last_nbits ((Z.shiftl retval_2 16)) (32))) (unsigned_last_nbits ((Z.shiftl retval_3 8)) (32))) <= UINT_MAX)) (PreH2 : ((0 : Int) <= UINT_MAX)) (PreH3 : ((Z.lor (Z.lor (unsigned_last_nbits ((Z.shiftl retval 24)) (32)) (unsigned_last_nbits ((Z.shiftl retval_2 16)) (32))) (unsigned_last_nbits ((Z.shiftl retval_3 8)) (32))) >= (0 : Int))) (PreH4 : ((0 : Int) >= (0 : Int))) (PreH5 : (retval_3 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH6 : ((0 : Int) <= retval_3)) (PreH7 : (retval_3 < 256)) (PreH8 : (retval_2 = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH9 : ((0 : Int) <= retval_2)) (PreH10 : (retval_2 < 256)) (PreH11 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH12 : ((0 : Int) <= retval)) (PreH13 : (retval < 256)) (PreH14 : (hs = (base + ho))) (PreH15 : (ne = (base + no))) (PreH16 : ((0 : Int) < base)) (PreH17 : ((base + length) <= UINT_MAX)) (PreH18 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) ,
  ((( &( "c" ) )) # Int |->_)
  ** ((( &( "h2" ) )) # UInt |-> ((0 : Int)))
  ** (ucharArray.full base length bytes)
  ** ((( &( "h1" ) )) # UInt |-> ((Z.lor (Z.lor (unsigned_last_nbits ((Z.shiftl retval 24)) (32)) (unsigned_last_nbits ((Z.shiftl retval_2 16)) (32))) (unsigned_last_nbits ((Z.shiftl retval_3 8)) (32)))))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
|--
  “ ((0 : Int) <= ho) ”

noncomputable def strstr3_partial_solve_wit_4_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : ((Z.lor (Z.lor (unsigned_last_nbits ((Z.shiftl retval 24)) (32)) (unsigned_last_nbits ((Z.shiftl retval_2 16)) (32))) (unsigned_last_nbits ((Z.shiftl retval_3 8)) (32))) <= UINT_MAX)) (PreH2 : ((0 : Int) <= UINT_MAX)) (PreH3 : ((Z.lor (Z.lor (unsigned_last_nbits ((Z.shiftl retval 24)) (32)) (unsigned_last_nbits ((Z.shiftl retval_2 16)) (32))) (unsigned_last_nbits ((Z.shiftl retval_3 8)) (32))) >= (0 : Int))) (PreH4 : ((0 : Int) >= (0 : Int))) (PreH5 : (retval_3 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH6 : ((0 : Int) <= retval_3)) (PreH7 : (retval_3 < 256)) (PreH8 : (retval_2 = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH9 : ((0 : Int) <= retval_2)) (PreH10 : (retval_2 < 256)) (PreH11 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH12 : ((0 : Int) <= retval)) (PreH13 : (retval < 256)) (PreH14 : (hs = (base + ho))) (PreH15 : (ne = (base + no))) (PreH16 : ((0 : Int) < base)) (PreH17 : ((base + length) <= UINT_MAX)) (PreH18 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) ,
  ((( &( "c" ) )) # Int |->_)
  ** ((( &( "h2" ) )) # UInt |-> ((0 : Int)))
  ** (ucharArray.full base length bytes)
  ** ((( &( "h1" ) )) # UInt |-> ((Z.lor (Z.lor (unsigned_last_nbits ((Z.shiftl retval 24)) (32)) (unsigned_last_nbits ((Z.shiftl retval_2 16)) (32))) (unsigned_last_nbits ((Z.shiftl retval_3 8)) (32)))))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
|--
  “ (ho < length) ”

noncomputable def strstr3_partial_solve_wit_4_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : ((Z.lor (Z.lor (unsigned_last_nbits ((Z.shiftl retval 24)) (32)) (unsigned_last_nbits ((Z.shiftl retval_2 16)) (32))) (unsigned_last_nbits ((Z.shiftl retval_3 8)) (32))) <= UINT_MAX)) (PreH2 : ((0 : Int) <= UINT_MAX)) (PreH3 : ((Z.lor (Z.lor (unsigned_last_nbits ((Z.shiftl retval 24)) (32)) (unsigned_last_nbits ((Z.shiftl retval_2 16)) (32))) (unsigned_last_nbits ((Z.shiftl retval_3 8)) (32))) >= (0 : Int))) (PreH4 : ((0 : Int) >= (0 : Int))) (PreH5 : (retval_3 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH6 : ((0 : Int) <= retval_3)) (PreH7 : (retval_3 < 256)) (PreH8 : (retval_2 = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH9 : ((0 : Int) <= retval_2)) (PreH10 : (retval_2 < 256)) (PreH11 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH12 : ((0 : Int) <= retval)) (PreH13 : (retval < 256)) (PreH14 : (hs = (base + ho))) (PreH15 : (ne = (base + no))) (PreH16 : ((0 : Int) < base)) (PreH17 : ((base + length) <= UINT_MAX)) (PreH18 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) ,
  ((( &( "c" ) )) # Int |->_)
  ** ((( &( "h2" ) )) # UInt |-> ((0 : Int)))
  ** (ucharArray.full base length bytes)
  ** ((( &( "h1" ) )) # UInt |-> ((Z.lor (Z.lor (unsigned_last_nbits ((Z.shiftl retval 24)) (32)) (unsigned_last_nbits ((Z.shiftl retval_2 16)) (32))) (unsigned_last_nbits ((Z.shiftl retval_3 8)) (32)))))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
|--
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ”

noncomputable def strstr3_partial_solve_wit_4_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (ne : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 < 256)) (PreH4 : (retval_2 = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 < 256)) (PreH7 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval < 256)) (PreH10 : (hs = (base + ho))) (PreH11 : (ne = (base + no))) (PreH12 : ((0 : Int) < base)) (PreH13 : ((base + length) <= UINT_MAX)) (PreH14 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) ,
  (ucharArray.full base length bytes)
|--
  “ (hs = (base + ho)) ” &&
  “ ((0 : Int) <= ho) ” &&
  “ (ho < length) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ” &&
  “ (retval_3 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int)))) ” &&
  “ ((0 : Int) <= retval_3) ” &&
  “ (retval_3 < 256) ” &&
  “ (retval_2 = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int)))) ” &&
  “ ((0 : Int) <= retval_2) ” &&
  “ (retval_2 < 256) ” &&
  “ (retval = ((@Znth Int) (no) (bytes) ((0 : Int)))) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < 256) ” &&
  “ (hs = (base + ho)) ” &&
  “ (ne = (base + no)) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3) ”
  &&  (ucharArray.full base length bytes)

noncomputable def strstr3_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  strstr3_partial_solve_wit_4_pure (programVariables := programVariables) -> strstr3_partial_solve_wit_4_aux (programVariables := programVariables)

noncomputable def strstr3_partial_solve_wit_5_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (ne : Int) (pos : Int) (hs : Int) (h2 : Int) (h1 : Int) (c : Int) ,
forall (PreH1 : (c ≠ (0 : Int))) (PreH2 : (h1 ≠ h2)) (PreH3 : (ne = (base + no))) (PreH4 : (hs = ((base + ho) + pos))) (PreH5 : ((0 : Int) < base)) (PreH6 : ((base + length) <= UINT_MAX)) (PreH7 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) (PreH8 : ( SimpleC.stdlib.glibc.strstr_lib.gs_short  bytes ho hl no 3 pos h1 h2)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos <= hl)) (PreH11 : (c = ((@Znth Int) ((ho + pos)) (bytes) ((0 : Int))))) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c < 256)) ,
  ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> ((hs + (1 * sizeof(UCHAR)))))
  ** ((( &( "h2" ) )) # UInt |-> ((unsigned_last_nbits ((Z.shiftl (Z.lor h2 c) 8)) (32))))
  ** ((( &( "h1" ) )) # UInt |-> (h1))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (ucharArray.full base length bytes)
|--
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ” &&
  “ (((((base + ho) + pos) + (1 * sizeof(UCHAR))) + ((-base) * sizeof(UCHAR))) < length) ” &&
  “ ((0 : Int) <= ((((base + ho) + pos) + (1 * sizeof(UCHAR))) + ((-base) * sizeof(UCHAR)))) ”
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (ne : Int) (pos : Int) (hs : Int) (h2 : Int) (h1 : Int) (c : Int) ,
forall (PreH1 : (h1 <= UINT_MAX)) (PreH2 : ((unsigned_last_nbits ((Z.shiftl (Z.lor h2 c) 8)) (32)) <= UINT_MAX)) (PreH3 : (h1 >= (0 : Int))) (PreH4 : ((unsigned_last_nbits ((Z.shiftl (Z.lor h2 c) 8)) (32)) >= (0 : Int))) (PreH5 : (c <= INT_MAX)) (PreH6 : (c >= INT_MIN)) (PreH7 : (c ≠ (0 : Int))) (PreH8 : (h1 ≠ h2)) (PreH9 : (ne = (base + no))) (PreH10 : (hs = ((base + ho) + pos))) (PreH11 : ((0 : Int) < base)) (PreH12 : ((base + length) <= UINT_MAX)) (PreH13 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) (PreH14 : ( SimpleC.stdlib.glibc.strstr_lib.gs_short  bytes ho hl no 3 pos h1 h2)) (PreH15 : ((0 : Int) <= pos)) (PreH16 : (pos <= hl)) (PreH17 : (c = ((@Znth Int) ((ho + pos)) (bytes) ((0 : Int))))) (PreH18 : ((0 : Int) <= c)) (PreH19 : (c < 256)) ,
  ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> ((hs + (1 * sizeof(UCHAR)))))
  ** ((( &( "h2" ) )) # UInt |-> ((unsigned_last_nbits ((Z.shiftl (Z.lor h2 c) 8)) (32))))
  ** ((( &( "h1" ) )) # UInt |-> (h1))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (ucharArray.full base length bytes)
|--
  “ ((0 : Int) <= ((((base + ho) + pos) + (1 * sizeof(UCHAR))) + ((-base) * sizeof(UCHAR)))) ” &&
  “ (((((base + ho) + pos) + (1 * sizeof(UCHAR))) + ((-base) * sizeof(UCHAR))) < length) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ”
)

noncomputable def strstr3_partial_solve_wit_5_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (ne : Int) (pos : Int) (hs : Int) (h2 : Int) (h1 : Int) (c : Int) ,
forall (PreH1 : (h1 <= UINT_MAX)) (PreH2 : ((unsigned_last_nbits ((Z.shiftl (Z.lor h2 c) 8)) (32)) <= UINT_MAX)) (PreH3 : (h1 >= (0 : Int))) (PreH4 : ((unsigned_last_nbits ((Z.shiftl (Z.lor h2 c) 8)) (32)) >= (0 : Int))) (PreH5 : (c <= INT_MAX)) (PreH6 : (c >= INT_MIN)) (PreH7 : (c ≠ (0 : Int))) (PreH8 : (h1 ≠ h2)) (PreH9 : (ne = (base + no))) (PreH10 : (hs = ((base + ho) + pos))) (PreH11 : ((0 : Int) < base)) (PreH12 : ((base + length) <= UINT_MAX)) (PreH13 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) (PreH14 : ( SimpleC.stdlib.glibc.strstr_lib.gs_short  bytes ho hl no 3 pos h1 h2)) (PreH15 : ((0 : Int) <= pos)) (PreH16 : (pos <= hl)) (PreH17 : (c = ((@Znth Int) ((ho + pos)) (bytes) ((0 : Int))))) (PreH18 : ((0 : Int) <= c)) (PreH19 : (c < 256)) ,
  ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> ((hs + (1 * sizeof(UCHAR)))))
  ** ((( &( "h2" ) )) # UInt |-> ((unsigned_last_nbits ((Z.shiftl (Z.lor h2 c) 8)) (32))))
  ** ((( &( "h1" ) )) # UInt |-> (h1))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (ucharArray.full base length bytes)
|--
  “ ((0 : Int) <= ((((base + ho) + pos) + (1 * sizeof(UCHAR))) + ((-base) * sizeof(UCHAR)))) ”

noncomputable def strstr3_partial_solve_wit_5_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (ne : Int) (pos : Int) (hs : Int) (h2 : Int) (h1 : Int) (c : Int) ,
forall (PreH1 : (h1 <= UINT_MAX)) (PreH2 : ((unsigned_last_nbits ((Z.shiftl (Z.lor h2 c) 8)) (32)) <= UINT_MAX)) (PreH3 : (h1 >= (0 : Int))) (PreH4 : ((unsigned_last_nbits ((Z.shiftl (Z.lor h2 c) 8)) (32)) >= (0 : Int))) (PreH5 : (c <= INT_MAX)) (PreH6 : (c >= INT_MIN)) (PreH7 : (c ≠ (0 : Int))) (PreH8 : (h1 ≠ h2)) (PreH9 : (ne = (base + no))) (PreH10 : (hs = ((base + ho) + pos))) (PreH11 : ((0 : Int) < base)) (PreH12 : ((base + length) <= UINT_MAX)) (PreH13 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) (PreH14 : ( SimpleC.stdlib.glibc.strstr_lib.gs_short  bytes ho hl no 3 pos h1 h2)) (PreH15 : ((0 : Int) <= pos)) (PreH16 : (pos <= hl)) (PreH17 : (c = ((@Znth Int) ((ho + pos)) (bytes) ((0 : Int))))) (PreH18 : ((0 : Int) <= c)) (PreH19 : (c < 256)) ,
  ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> ((hs + (1 * sizeof(UCHAR)))))
  ** ((( &( "h2" ) )) # UInt |-> ((unsigned_last_nbits ((Z.shiftl (Z.lor h2 c) 8)) (32))))
  ** ((( &( "h1" ) )) # UInt |-> (h1))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (ucharArray.full base length bytes)
|--
  “ (((((base + ho) + pos) + (1 * sizeof(UCHAR))) + ((-base) * sizeof(UCHAR))) < length) ”

noncomputable def strstr3_partial_solve_wit_5_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (ne : Int) (pos : Int) (hs : Int) (h2 : Int) (h1 : Int) (c : Int) ,
forall (PreH1 : (h1 <= UINT_MAX)) (PreH2 : ((unsigned_last_nbits ((Z.shiftl (Z.lor h2 c) 8)) (32)) <= UINT_MAX)) (PreH3 : (h1 >= (0 : Int))) (PreH4 : ((unsigned_last_nbits ((Z.shiftl (Z.lor h2 c) 8)) (32)) >= (0 : Int))) (PreH5 : (c <= INT_MAX)) (PreH6 : (c >= INT_MIN)) (PreH7 : (c ≠ (0 : Int))) (PreH8 : (h1 ≠ h2)) (PreH9 : (ne = (base + no))) (PreH10 : (hs = ((base + ho) + pos))) (PreH11 : ((0 : Int) < base)) (PreH12 : ((base + length) <= UINT_MAX)) (PreH13 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) (PreH14 : ( SimpleC.stdlib.glibc.strstr_lib.gs_short  bytes ho hl no 3 pos h1 h2)) (PreH15 : ((0 : Int) <= pos)) (PreH16 : (pos <= hl)) (PreH17 : (c = ((@Znth Int) ((ho + pos)) (bytes) ((0 : Int))))) (PreH18 : ((0 : Int) <= c)) (PreH19 : (c < 256)) ,
  ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> ((hs + (1 * sizeof(UCHAR)))))
  ** ((( &( "h2" ) )) # UInt |-> ((unsigned_last_nbits ((Z.shiftl (Z.lor h2 c) 8)) (32))))
  ** ((( &( "h1" ) )) # UInt |-> (h1))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (ucharArray.full base length bytes)
|--
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ”

noncomputable def strstr3_partial_solve_wit_5_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (ne : Int) (pos : Int) (hs : Int) (h2 : Int) (h1 : Int) (c : Int) ,
forall (PreH1 : (c ≠ (0 : Int))) (PreH2 : (h1 ≠ h2)) (PreH3 : (ne = (base + no))) (PreH4 : (hs = ((base + ho) + pos))) (PreH5 : ((0 : Int) < base)) (PreH6 : ((base + length) <= UINT_MAX)) (PreH7 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3)) (PreH8 : ( SimpleC.stdlib.glibc.strstr_lib.gs_short  bytes ho hl no 3 pos h1 h2)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos <= hl)) (PreH11 : (c = ((@Znth Int) ((ho + pos)) (bytes) ((0 : Int))))) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c < 256)) ,
  (ucharArray.full base length bytes)
|--
  “ ((hs + (1 * sizeof(UCHAR))) = (base + ((hs + (1 * sizeof(UCHAR))) + ((-base) * sizeof(UCHAR))))) ” &&
  “ ((0 : Int) <= ((hs + (1 * sizeof(UCHAR))) + ((-base) * sizeof(UCHAR)))) ” &&
  “ (((hs + (1 * sizeof(UCHAR))) + ((-base) * sizeof(UCHAR))) < length) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ” &&
  “ (c ≠ (0 : Int)) ” &&
  “ (h1 ≠ h2) ” &&
  “ (ne = (base + no)) ” &&
  “ (hs = ((base + ho) + pos)) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_short  bytes ho hl no 3 pos h1 h2) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos <= hl) ” &&
  “ (c = ((@Znth Int) ((ho + pos)) (bytes) ((0 : Int)))) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c < 256) ”
  &&  (ucharArray.full base length bytes)

noncomputable def strstr3_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  strstr3_partial_solve_wit_5_pure (programVariables := programVariables) -> strstr3_partial_solve_wit_5_aux (programVariables := programVariables)

noncomputable def strstr_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (haystack : Int) (needle : Int) (retval : Int) ,
forall (PreH1 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 256)) (PreH4 : (haystack = (base + ho))) (PreH5 : (needle = (base + no))) (PreH6 : ((0 : Int) < base)) (PreH7 : ((base + length) <= UINT_MAX)) (PreH8 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "ne" ) )) # Ptr |-> (needle))
  ** ((( &( "hs" ) )) # Ptr |-> (haystack))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def strstr_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (haystack : Int) (needle : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.strstr_lib.gs_strchr  bytes base ho hl retval_2 retval_3)) (PreH2 : (retval_2 = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH3 : ((0 : Int) <= retval_2)) (PreH4 : (retval_2 < 256)) (PreH5 : (retval ≠ (0 : Int))) (PreH6 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH7 : ((0 : Int) <= retval)) (PreH8 : (retval < 256)) (PreH9 : (haystack = (base + ho))) (PreH10 : (needle = (base + no))) (PreH11 : ((0 : Int) < base)) (PreH12 : ((base + length) <= UINT_MAX)) (PreH13 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "ne" ) )) # Ptr |-> (needle))
  ** ((( &( "hs" ) )) # Ptr |-> (retval_3))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def strstr_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) ,
forall (PreH1 : (haystack = (base + ho))) (PreH2 : (needle = (base + no))) (PreH3 : (ne = needle)) (PreH4 : (hs = ((base + ho) + start))) (PreH5 : ((0 : Int) < base)) (PreH6 : ((base + length) <= UINT_MAX)) (PreH7 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH8 : ((0 : Int) < nl)) (PreH9 : ((0 : Int) <= start)) (PreH10 : (start < hl)) (PreH11 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH12 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** (ucharArray.full base length bytes)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def strstr_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) ,
forall (PreH1 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 256)) (PreH4 : (haystack = (base + ho))) (PreH5 : (needle = (base + no))) (PreH6 : (ne = needle)) (PreH7 : (hs = ((base + ho) + start))) (PreH8 : ((0 : Int) < base)) (PreH9 : ((base + length) <= UINT_MAX)) (PreH10 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH11 : ((0 : Int) < nl)) (PreH12 : ((0 : Int) <= start)) (PreH13 : (start < hl)) (PreH14 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH15 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def strstr_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < 256)) (PreH5 : (haystack = (base + ho))) (PreH6 : (needle = (base + no))) (PreH7 : (ne = needle)) (PreH8 : (hs = ((base + ho) + start))) (PreH9 : ((0 : Int) < base)) (PreH10 : ((base + length) <= UINT_MAX)) (PreH11 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH12 : ((0 : Int) < nl)) (PreH13 : ((0 : Int) <= start)) (PreH14 : (start < hl)) (PreH15 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH16 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def strstr_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval ≠ (0 : Int))) (PreH5 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval < 256)) (PreH8 : (haystack = (base + ho))) (PreH9 : (needle = (base + no))) (PreH10 : (ne = needle)) (PreH11 : (hs = ((base + ho) + start))) (PreH12 : ((0 : Int) < base)) (PreH13 : ((base + length) <= UINT_MAX)) (PreH14 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH15 : ((0 : Int) < nl)) (PreH16 : ((0 : Int) <= start)) (PreH17 : (start < hl)) (PreH18 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH19 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def strstr_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH3 : ((0 : Int) <= retval_2)) (PreH4 : (retval_2 < 256)) (PreH5 : (retval ≠ (0 : Int))) (PreH6 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH7 : ((0 : Int) <= retval)) (PreH8 : (retval < 256)) (PreH9 : (haystack = (base + ho))) (PreH10 : (needle = (base + no))) (PreH11 : (ne = needle)) (PreH12 : (hs = ((base + ho) + start))) (PreH13 : ((0 : Int) < base)) (PreH14 : ((base + length) <= UINT_MAX)) (PreH15 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH16 : ((0 : Int) < nl)) (PreH17 : ((0 : Int) <= start)) (PreH18 : (start < hl)) (PreH19 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH20 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ (3 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 3) ”

noncomputable def strstr_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 < 256)) (PreH4 : (retval_2 ≠ (0 : Int))) (PreH5 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH6 : ((0 : Int) <= retval_2)) (PreH7 : (retval_2 < 256)) (PreH8 : (retval ≠ (0 : Int))) (PreH9 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH10 : ((0 : Int) <= retval)) (PreH11 : (retval < 256)) (PreH12 : (haystack = (base + ho))) (PreH13 : (needle = (base + no))) (PreH14 : (ne = needle)) (PreH15 : (hs = ((base + ho) + start))) (PreH16 : ((0 : Int) < base)) (PreH17 : ((base + length) <= UINT_MAX)) (PreH18 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH19 : ((0 : Int) < nl)) (PreH20 : ((0 : Int) <= start)) (PreH21 : (start < hl)) (PreH22 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH23 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def strstr_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH3 : ((0 : Int) <= retval_3)) (PreH4 : (retval_3 < 256)) (PreH5 : (retval_2 ≠ (0 : Int))) (PreH6 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH7 : ((0 : Int) <= retval_2)) (PreH8 : (retval_2 < 256)) (PreH9 : (retval ≠ (0 : Int))) (PreH10 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH11 : ((0 : Int) <= retval)) (PreH12 : (retval < 256)) (PreH13 : (haystack = (base + ho))) (PreH14 : (needle = (base + no))) (PreH15 : (ne = needle)) (PreH16 : (hs = ((base + ho) + start))) (PreH17 : ((0 : Int) < base)) (PreH18 : ((base + length) <= UINT_MAX)) (PreH19 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH20 : ((0 : Int) < nl)) (PreH21 : ((0 : Int) <= start)) (PreH22 : (start < hl)) (PreH23 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH24 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  ((( &( "hs_len" ) )) # UInt64 |->_)
  ** (ucharArray.full base length bytes)
  ** ((( &( "ne_len" ) )) # UInt64 |-> (nl))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ (512 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 512) ”

noncomputable def strstr_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval_4 < nl)) (PreH2 : ( SimpleC.stdlib.glibc.strstr_lib.gs_probe  ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) (Z.lor nl 512) retval_4)) (PreH3 : (retval_3 ≠ (0 : Int))) (PreH4 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH5 : ((0 : Int) <= retval_3)) (PreH6 : (retval_3 < 256)) (PreH7 : (retval_2 ≠ (0 : Int))) (PreH8 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH9 : ((0 : Int) <= retval_2)) (PreH10 : (retval_2 < 256)) (PreH11 : (retval ≠ (0 : Int))) (PreH12 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH13 : ((0 : Int) <= retval)) (PreH14 : (retval < 256)) (PreH15 : (haystack = (base + ho))) (PreH16 : (needle = (base + no))) (PreH17 : (ne = needle)) (PreH18 : (hs = ((base + ho) + start))) (PreH19 : ((0 : Int) < base)) (PreH20 : ((base + length) <= UINT_MAX)) (PreH21 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH22 : ((0 : Int) < nl)) (PreH23 : ((0 : Int) <= start)) (PreH24 : (start < hl)) (PreH25 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH26 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "hs_len" ) )) # UInt64 |-> (retval_4))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (nl))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def strstr_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5)) (PreH2 : (retval_4 >= nl)) (PreH3 : ( SimpleC.stdlib.glibc.strstr_lib.gs_probe  ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) (Z.lor nl 512) retval_4)) (PreH4 : (retval_3 ≠ (0 : Int))) (PreH5 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH6 : ((0 : Int) <= retval_3)) (PreH7 : (retval_3 < 256)) (PreH8 : (retval_2 ≠ (0 : Int))) (PreH9 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH10 : ((0 : Int) <= retval_2)) (PreH11 : (retval_2 < 256)) (PreH12 : (retval ≠ (0 : Int))) (PreH13 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH14 : ((0 : Int) <= retval)) (PreH15 : (retval < 256)) (PreH16 : (haystack = (base + ho))) (PreH17 : (needle = (base + no))) (PreH18 : (ne = needle)) (PreH19 : (hs = ((base + ho) + start))) (PreH20 : ((0 : Int) < base)) (PreH21 : ((base + length) <= UINT_MAX)) (PreH22 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH23 : ((0 : Int) < nl)) (PreH24 : ((0 : Int) <= start)) (PreH25 : (start < hl)) (PreH26 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH27 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "hs_len" ) )) # UInt64 |-> (retval_4))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (nl))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def strstr_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : (retval_5 ≠ (0 : Int))) (PreH2 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5)) (PreH3 : (retval_4 >= nl)) (PreH4 : ( SimpleC.stdlib.glibc.strstr_lib.gs_probe  ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) (Z.lor nl 512) retval_4)) (PreH5 : (retval_3 ≠ (0 : Int))) (PreH6 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH7 : ((0 : Int) <= retval_3)) (PreH8 : (retval_3 < 256)) (PreH9 : (retval_2 ≠ (0 : Int))) (PreH10 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH11 : ((0 : Int) <= retval_2)) (PreH12 : (retval_2 < 256)) (PreH13 : (retval ≠ (0 : Int))) (PreH14 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH15 : ((0 : Int) <= retval)) (PreH16 : (retval < 256)) (PreH17 : (haystack = (base + ho))) (PreH18 : (needle = (base + no))) (PreH19 : (ne = needle)) (PreH20 : (hs = ((base + ho) + start))) (PreH21 : ((0 : Int) < base)) (PreH22 : ((base + length) <= UINT_MAX)) (PreH23 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH24 : ((0 : Int) < nl)) (PreH25 : ((0 : Int) <= start)) (PreH26 : (start < hl)) (PreH27 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH28 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "hs_len" ) )) # UInt64 |-> (retval_4))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (nl))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ (256 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 256) ”

noncomputable def strstr_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (haystack : Int) (needle : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : ( SimpleC.stdlib.glibc.strstr_lib.gs_strchr  bytes base ho hl retval_2 retval_3)) (PreH3 : (retval_2 = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH4 : ((0 : Int) <= retval_2)) (PreH5 : (retval_2 < 256)) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval < 256)) (PreH10 : (haystack = (base + ho))) (PreH11 : (needle = (base + no))) (PreH12 : ((0 : Int) < base)) (PreH13 : ((base + length) <= UINT_MAX)) (PreH14 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) ,
  (ucharArray.full base length bytes)
|--
  EX start : Int,
  “ (haystack = (base + ho)) ” &&
  “ (needle = (base + no)) ” &&
  “ (needle = needle) ” &&
  “ (retval_3 = ((base + ho) + start)) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl) ” &&
  “ ((0 : Int) < nl) ” &&
  “ ((0 : Int) <= start) ” &&
  “ (start < hl) ” &&
  “ (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start) ”
  &&  (ucharArray.full base length bytes)
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (haystack : Int) (needle : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : ( SimpleC.stdlib.glibc.strstr_lib.gs_strchr  bytes base ho hl retval_2 retval_3)) (PreH3 : (retval_2 = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH4 : ((0 : Int) <= retval_2)) (PreH5 : (retval_2 < 256)) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval < 256)) (PreH10 : (haystack = (base + ho))) (PreH11 : (needle = (base + no))) (PreH12 : ((0 : Int) < base)) (PreH13 : ((base + length) <= UINT_MAX)) (PreH14 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) ,
  TT && emp 
|--
  EX start : Int,
  “ (retval_3 = ((base + ho) + start)) ” &&
  “ ((0 : Int) < nl) ” &&
  “ ((0 : Int) <= start) ” &&
  “ (start < hl) ” &&
  “ (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start) ”
  &&  emp
)

noncomputable def strstr_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) (retval_6 : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base (hs + ((-base) * sizeof(UCHAR))) ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) no nl retval_6)) (PreH2 : (nl <= 256)) (PreH3 : (retval_5 ≠ (0 : Int))) (PreH4 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5)) (PreH5 : (retval_4 >= nl)) (PreH6 : ( SimpleC.stdlib.glibc.strstr_lib.gs_probe  ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) (Z.lor nl 512) retval_4)) (PreH7 : (retval_3 ≠ (0 : Int))) (PreH8 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH9 : ((0 : Int) <= retval_3)) (PreH10 : (retval_3 < 256)) (PreH11 : (retval_2 ≠ (0 : Int))) (PreH12 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH13 : ((0 : Int) <= retval_2)) (PreH14 : (retval_2 < 256)) (PreH15 : (retval ≠ (0 : Int))) (PreH16 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH17 : ((0 : Int) <= retval)) (PreH18 : (retval < 256)) (PreH19 : (haystack = (base + ho))) (PreH20 : (needle = (base + no))) (PreH21 : (ne = needle)) (PreH22 : (hs = ((base + ho) + start))) (PreH23 : ((0 : Int) < base)) (PreH24 : ((base + length) <= UINT_MAX)) (PreH25 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH26 : ((0 : Int) < nl)) (PreH27 : ((0 : Int) <= start)) (PreH28 : (start < hl)) (PreH29 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH30 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
|--
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base ho hl no nl retval_6) ”
  &&  (ucharArray.full base length bytes)
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) (retval_6 : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base (hs + ((-base) * sizeof(UCHAR))) ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) no nl retval_6)) (PreH2 : (nl <= 256)) (PreH3 : (retval_5 ≠ (0 : Int))) (PreH4 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5)) (PreH5 : (retval_4 >= nl)) (PreH6 : ( SimpleC.stdlib.glibc.strstr_lib.gs_probe  ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) (Z.lor nl 512) retval_4)) (PreH7 : (retval_3 ≠ (0 : Int))) (PreH8 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH9 : ((0 : Int) <= retval_3)) (PreH10 : (retval_3 < 256)) (PreH11 : (retval_2 ≠ (0 : Int))) (PreH12 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH13 : ((0 : Int) <= retval_2)) (PreH14 : (retval_2 < 256)) (PreH15 : (retval ≠ (0 : Int))) (PreH16 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH17 : ((0 : Int) <= retval)) (PreH18 : (retval < 256)) (PreH19 : (haystack = (base + ho))) (PreH20 : (needle = (base + no))) (PreH21 : (ne = needle)) (PreH22 : (hs = ((base + ho) + start))) (PreH23 : ((0 : Int) < base)) (PreH24 : ((base + length) <= UINT_MAX)) (PreH25 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH26 : ((0 : Int) < nl)) (PreH27 : ((0 : Int) <= start)) (PreH28 : (start < hl)) (PreH29 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH30 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  TT && emp 
|--
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base ho hl no nl retval_6) ”
  &&  emp
)

noncomputable def strstr_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) (retval_6 : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base (hs + ((-base) * sizeof(UCHAR))) ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) no nl retval_6)) (PreH2 : (nl <= 256)) (PreH3 : (retval_5 ≠ (0 : Int))) (PreH4 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5)) (PreH5 : (retval_4 >= nl)) (PreH6 : ( SimpleC.stdlib.glibc.strstr_lib.gs_probe  ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) (Z.lor nl 512) retval_4)) (PreH7 : (retval_3 ≠ (0 : Int))) (PreH8 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH9 : ((0 : Int) <= retval_3)) (PreH10 : (retval_3 < 256)) (PreH11 : (retval_2 ≠ (0 : Int))) (PreH12 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH13 : ((0 : Int) <= retval_2)) (PreH14 : (retval_2 < 256)) (PreH15 : (retval ≠ (0 : Int))) (PreH16 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH17 : ((0 : Int) <= retval)) (PreH18 : (retval < 256)) (PreH19 : (haystack = (base + ho))) (PreH20 : (needle = (base + no))) (PreH21 : (ne = needle)) (PreH22 : (hs = ((base + ho) + start))) (PreH23 : ((0 : Int) < base)) (PreH24 : ((base + length) <= UINT_MAX)) (PreH25 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH26 : ((0 : Int) < nl)) (PreH27 : ((0 : Int) <= start)) (PreH28 : (start < hl)) (PreH29 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH30 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base ho hl no nl retval_6)

noncomputable def strstr_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) (retval_6 : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base (hs + ((-base) * sizeof(UCHAR))) ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) no (signed_last_nbits (nl) (32)) retval_6)) (PreH2 : (nl > 256)) (PreH3 : (retval_5 ≠ (0 : Int))) (PreH4 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5)) (PreH5 : (retval_4 >= nl)) (PreH6 : ( SimpleC.stdlib.glibc.strstr_lib.gs_probe  ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) (Z.lor nl 512) retval_4)) (PreH7 : (retval_3 ≠ (0 : Int))) (PreH8 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH9 : ((0 : Int) <= retval_3)) (PreH10 : (retval_3 < 256)) (PreH11 : (retval_2 ≠ (0 : Int))) (PreH12 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH13 : ((0 : Int) <= retval_2)) (PreH14 : (retval_2 < 256)) (PreH15 : (retval ≠ (0 : Int))) (PreH16 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH17 : ((0 : Int) <= retval)) (PreH18 : (retval < 256)) (PreH19 : (haystack = (base + ho))) (PreH20 : (needle = (base + no))) (PreH21 : (ne = needle)) (PreH22 : (hs = ((base + ho) + start))) (PreH23 : ((0 : Int) < base)) (PreH24 : ((base + length) <= UINT_MAX)) (PreH25 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH26 : ((0 : Int) < nl)) (PreH27 : ((0 : Int) <= start)) (PreH28 : (start < hl)) (PreH29 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH30 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
|--
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base ho hl no nl retval_6) ”
  &&  (ucharArray.full base length bytes)
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) (retval_6 : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base (hs + ((-base) * sizeof(UCHAR))) ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) no (signed_last_nbits (nl) (32)) retval_6)) (PreH2 : (nl > 256)) (PreH3 : (retval_5 ≠ (0 : Int))) (PreH4 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5)) (PreH5 : (retval_4 >= nl)) (PreH6 : ( SimpleC.stdlib.glibc.strstr_lib.gs_probe  ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) (Z.lor nl 512) retval_4)) (PreH7 : (retval_3 ≠ (0 : Int))) (PreH8 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH9 : ((0 : Int) <= retval_3)) (PreH10 : (retval_3 < 256)) (PreH11 : (retval_2 ≠ (0 : Int))) (PreH12 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH13 : ((0 : Int) <= retval_2)) (PreH14 : (retval_2 < 256)) (PreH15 : (retval ≠ (0 : Int))) (PreH16 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH17 : ((0 : Int) <= retval)) (PreH18 : (retval < 256)) (PreH19 : (haystack = (base + ho))) (PreH20 : (needle = (base + no))) (PreH21 : (ne = needle)) (PreH22 : (hs = ((base + ho) + start))) (PreH23 : ((0 : Int) < base)) (PreH24 : ((base + length) <= UINT_MAX)) (PreH25 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH26 : ((0 : Int) < nl)) (PreH27 : ((0 : Int) <= start)) (PreH28 : (start < hl)) (PreH29 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH30 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  TT && emp 
|--
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base ho hl no nl retval_6) ”
  &&  emp
)

noncomputable def strstr_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) (retval_6 : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base (hs + ((-base) * sizeof(UCHAR))) ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) no (signed_last_nbits (nl) (32)) retval_6)) (PreH2 : (nl > 256)) (PreH3 : (retval_5 ≠ (0 : Int))) (PreH4 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5)) (PreH5 : (retval_4 >= nl)) (PreH6 : ( SimpleC.stdlib.glibc.strstr_lib.gs_probe  ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) (Z.lor nl 512) retval_4)) (PreH7 : (retval_3 ≠ (0 : Int))) (PreH8 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH9 : ((0 : Int) <= retval_3)) (PreH10 : (retval_3 < 256)) (PreH11 : (retval_2 ≠ (0 : Int))) (PreH12 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH13 : ((0 : Int) <= retval_2)) (PreH14 : (retval_2 < 256)) (PreH15 : (retval ≠ (0 : Int))) (PreH16 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH17 : ((0 : Int) <= retval)) (PreH18 : (retval < 256)) (PreH19 : (haystack = (base + ho))) (PreH20 : (needle = (base + no))) (PreH21 : (ne = needle)) (PreH22 : (hs = ((base + ho) + start))) (PreH23 : ((0 : Int) < base)) (PreH24 : ((base + length) <= UINT_MAX)) (PreH25 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH26 : ((0 : Int) < nl)) (PreH27 : ((0 : Int) <= start)) (PreH28 : (start < hl)) (PreH29 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH30 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base ho hl no nl retval_6)

noncomputable def strstr_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : (retval_5 = (0 : Int))) (PreH2 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5)) (PreH3 : (retval_4 >= nl)) (PreH4 : ( SimpleC.stdlib.glibc.strstr_lib.gs_probe  ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) (Z.lor nl 512) retval_4)) (PreH5 : (retval_3 ≠ (0 : Int))) (PreH6 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH7 : ((0 : Int) <= retval_3)) (PreH8 : (retval_3 < 256)) (PreH9 : (retval_2 ≠ (0 : Int))) (PreH10 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH11 : ((0 : Int) <= retval_2)) (PreH12 : (retval_2 < 256)) (PreH13 : (retval ≠ (0 : Int))) (PreH14 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH15 : ((0 : Int) <= retval)) (PreH16 : (retval < 256)) (PreH17 : (haystack = (base + ho))) (PreH18 : (needle = (base + no))) (PreH19 : (ne = needle)) (PreH20 : (hs = ((base + ho) + start))) (PreH21 : ((0 : Int) < base)) (PreH22 : ((base + length) <= UINT_MAX)) (PreH23 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH24 : ((0 : Int) < nl)) (PreH25 : ((0 : Int) <= start)) (PreH26 : (start < hl)) (PreH27 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH28 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
|--
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base ho hl no nl hs) ”
  &&  (ucharArray.full base length bytes)
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : (retval_5 = (0 : Int))) (PreH2 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5)) (PreH3 : (retval_4 >= nl)) (PreH4 : ( SimpleC.stdlib.glibc.strstr_lib.gs_probe  ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) (Z.lor nl 512) retval_4)) (PreH5 : (retval_3 ≠ (0 : Int))) (PreH6 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH7 : ((0 : Int) <= retval_3)) (PreH8 : (retval_3 < 256)) (PreH9 : (retval_2 ≠ (0 : Int))) (PreH10 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH11 : ((0 : Int) <= retval_2)) (PreH12 : (retval_2 < 256)) (PreH13 : (retval ≠ (0 : Int))) (PreH14 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH15 : ((0 : Int) <= retval)) (PreH16 : (retval < 256)) (PreH17 : (haystack = (base + ho))) (PreH18 : (needle = (base + no))) (PreH19 : (ne = needle)) (PreH20 : (hs = ((base + ho) + start))) (PreH21 : ((0 : Int) < base)) (PreH22 : ((base + length) <= UINT_MAX)) (PreH23 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH24 : ((0 : Int) < nl)) (PreH25 : ((0 : Int) <= start)) (PreH26 : (start < hl)) (PreH27 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH28 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  TT && emp 
|--
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base ho hl no nl ((base + ho) + start)) ”
  &&  emp
)

noncomputable def strstr_return_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : (retval_5 = (0 : Int))) (PreH2 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5)) (PreH3 : (retval_4 >= nl)) (PreH4 : ( SimpleC.stdlib.glibc.strstr_lib.gs_probe  ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) (Z.lor nl 512) retval_4)) (PreH5 : (retval_3 ≠ (0 : Int))) (PreH6 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH7 : ((0 : Int) <= retval_3)) (PreH8 : (retval_3 < 256)) (PreH9 : (retval_2 ≠ (0 : Int))) (PreH10 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH11 : ((0 : Int) <= retval_2)) (PreH12 : (retval_2 < 256)) (PreH13 : (retval ≠ (0 : Int))) (PreH14 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH15 : ((0 : Int) <= retval)) (PreH16 : (retval < 256)) (PreH17 : (haystack = (base + ho))) (PreH18 : (needle = (base + no))) (PreH19 : (ne = needle)) (PreH20 : (hs = ((base + ho) + start))) (PreH21 : ((0 : Int) < base)) (PreH22 : ((base + length) <= UINT_MAX)) (PreH23 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH24 : ((0 : Int) < nl)) (PreH25 : ((0 : Int) <= start)) (PreH26 : (start < hl)) (PreH27 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH28 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base ho hl no nl ((base + ho) + start))

noncomputable def strstr_return_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval_4 < nl)) (PreH2 : ( SimpleC.stdlib.glibc.strstr_lib.gs_probe  ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) (Z.lor nl 512) retval_4)) (PreH3 : (retval_3 ≠ (0 : Int))) (PreH4 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH5 : ((0 : Int) <= retval_3)) (PreH6 : (retval_3 < 256)) (PreH7 : (retval_2 ≠ (0 : Int))) (PreH8 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH9 : ((0 : Int) <= retval_2)) (PreH10 : (retval_2 < 256)) (PreH11 : (retval ≠ (0 : Int))) (PreH12 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH13 : ((0 : Int) <= retval)) (PreH14 : (retval < 256)) (PreH15 : (haystack = (base + ho))) (PreH16 : (needle = (base + no))) (PreH17 : (ne = needle)) (PreH18 : (hs = ((base + ho) + start))) (PreH19 : ((0 : Int) < base)) (PreH20 : ((base + length) <= UINT_MAX)) (PreH21 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH22 : ((0 : Int) < nl)) (PreH23 : ((0 : Int) <= start)) (PreH24 : (start < hl)) (PreH25 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH26 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
|--
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base ho hl no nl (0 : Int)) ”
  &&  (ucharArray.full base length bytes)
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval_4 < nl)) (PreH2 : ( SimpleC.stdlib.glibc.strstr_lib.gs_probe  ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) (Z.lor nl 512) retval_4)) (PreH3 : (retval_3 ≠ (0 : Int))) (PreH4 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH5 : ((0 : Int) <= retval_3)) (PreH6 : (retval_3 < 256)) (PreH7 : (retval_2 ≠ (0 : Int))) (PreH8 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH9 : ((0 : Int) <= retval_2)) (PreH10 : (retval_2 < 256)) (PreH11 : (retval ≠ (0 : Int))) (PreH12 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH13 : ((0 : Int) <= retval)) (PreH14 : (retval < 256)) (PreH15 : (haystack = (base + ho))) (PreH16 : (needle = (base + no))) (PreH17 : (ne = needle)) (PreH18 : (hs = ((base + ho) + start))) (PreH19 : ((0 : Int) < base)) (PreH20 : ((base + length) <= UINT_MAX)) (PreH21 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH22 : ((0 : Int) < nl)) (PreH23 : ((0 : Int) <= start)) (PreH24 : (start < hl)) (PreH25 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH26 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  TT && emp 
|--
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base ho hl no nl (0 : Int)) ”
  &&  emp
)

noncomputable def strstr_return_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval_4 < nl)) (PreH2 : ( SimpleC.stdlib.glibc.strstr_lib.gs_probe  ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) (Z.lor nl 512) retval_4)) (PreH3 : (retval_3 ≠ (0 : Int))) (PreH4 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH5 : ((0 : Int) <= retval_3)) (PreH6 : (retval_3 < 256)) (PreH7 : (retval_2 ≠ (0 : Int))) (PreH8 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH9 : ((0 : Int) <= retval_2)) (PreH10 : (retval_2 < 256)) (PreH11 : (retval ≠ (0 : Int))) (PreH12 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH13 : ((0 : Int) <= retval)) (PreH14 : (retval < 256)) (PreH15 : (haystack = (base + ho))) (PreH16 : (needle = (base + no))) (PreH17 : (ne = needle)) (PreH18 : (hs = ((base + ho) + start))) (PreH19 : ((0 : Int) < base)) (PreH20 : ((base + length) <= UINT_MAX)) (PreH21 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH22 : ((0 : Int) < nl)) (PreH23 : ((0 : Int) <= start)) (PreH24 : (start < hl)) (PreH25 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH26 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base ho hl no nl (0 : Int))

noncomputable def strstr_return_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base (hs + ((-base) * sizeof(UCHAR))) ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) no 3 retval_4)) (PreH2 : (retval_3 = (0 : Int))) (PreH3 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH4 : ((0 : Int) <= retval_3)) (PreH5 : (retval_3 < 256)) (PreH6 : (retval_2 ≠ (0 : Int))) (PreH7 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH8 : ((0 : Int) <= retval_2)) (PreH9 : (retval_2 < 256)) (PreH10 : (retval ≠ (0 : Int))) (PreH11 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH12 : ((0 : Int) <= retval)) (PreH13 : (retval < 256)) (PreH14 : (haystack = (base + ho))) (PreH15 : (needle = (base + no))) (PreH16 : (ne = needle)) (PreH17 : (hs = ((base + ho) + start))) (PreH18 : ((0 : Int) < base)) (PreH19 : ((base + length) <= UINT_MAX)) (PreH20 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH21 : ((0 : Int) < nl)) (PreH22 : ((0 : Int) <= start)) (PreH23 : (start < hl)) (PreH24 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH25 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
|--
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base ho hl no nl retval_4) ”
  &&  (ucharArray.full base length bytes)
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base (hs + ((-base) * sizeof(UCHAR))) ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) no 3 retval_4)) (PreH2 : (retval_3 = (0 : Int))) (PreH3 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH4 : ((0 : Int) <= retval_3)) (PreH5 : (retval_3 < 256)) (PreH6 : (retval_2 ≠ (0 : Int))) (PreH7 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH8 : ((0 : Int) <= retval_2)) (PreH9 : (retval_2 < 256)) (PreH10 : (retval ≠ (0 : Int))) (PreH11 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH12 : ((0 : Int) <= retval)) (PreH13 : (retval < 256)) (PreH14 : (haystack = (base + ho))) (PreH15 : (needle = (base + no))) (PreH16 : (ne = needle)) (PreH17 : (hs = ((base + ho) + start))) (PreH18 : ((0 : Int) < base)) (PreH19 : ((base + length) <= UINT_MAX)) (PreH20 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH21 : ((0 : Int) < nl)) (PreH22 : ((0 : Int) <= start)) (PreH23 : (start < hl)) (PreH24 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH25 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  TT && emp 
|--
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base ho hl no nl retval_4) ”
  &&  emp
)

noncomputable def strstr_return_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base (hs + ((-base) * sizeof(UCHAR))) ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) no 3 retval_4)) (PreH2 : (retval_3 = (0 : Int))) (PreH3 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH4 : ((0 : Int) <= retval_3)) (PreH5 : (retval_3 < 256)) (PreH6 : (retval_2 ≠ (0 : Int))) (PreH7 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH8 : ((0 : Int) <= retval_2)) (PreH9 : (retval_2 < 256)) (PreH10 : (retval ≠ (0 : Int))) (PreH11 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH12 : ((0 : Int) <= retval)) (PreH13 : (retval < 256)) (PreH14 : (haystack = (base + ho))) (PreH15 : (needle = (base + no))) (PreH16 : (ne = needle)) (PreH17 : (hs = ((base + ho) + start))) (PreH18 : ((0 : Int) < base)) (PreH19 : ((base + length) <= UINT_MAX)) (PreH20 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH21 : ((0 : Int) < nl)) (PreH22 : ((0 : Int) <= start)) (PreH23 : (start < hl)) (PreH24 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH25 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base ho hl no nl retval_4)

noncomputable def strstr_return_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base (hs + ((-base) * sizeof(UCHAR))) ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) no 2 retval_3)) (PreH2 : (retval_2 = (0 : Int))) (PreH3 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH4 : ((0 : Int) <= retval_2)) (PreH5 : (retval_2 < 256)) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval < 256)) (PreH10 : (haystack = (base + ho))) (PreH11 : (needle = (base + no))) (PreH12 : (ne = needle)) (PreH13 : (hs = ((base + ho) + start))) (PreH14 : ((0 : Int) < base)) (PreH15 : ((base + length) <= UINT_MAX)) (PreH16 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH17 : ((0 : Int) < nl)) (PreH18 : ((0 : Int) <= start)) (PreH19 : (start < hl)) (PreH20 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH21 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
|--
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base ho hl no nl retval_3) ”
  &&  (ucharArray.full base length bytes)
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base (hs + ((-base) * sizeof(UCHAR))) ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) no 2 retval_3)) (PreH2 : (retval_2 = (0 : Int))) (PreH3 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH4 : ((0 : Int) <= retval_2)) (PreH5 : (retval_2 < 256)) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval < 256)) (PreH10 : (haystack = (base + ho))) (PreH11 : (needle = (base + no))) (PreH12 : (ne = needle)) (PreH13 : (hs = ((base + ho) + start))) (PreH14 : ((0 : Int) < base)) (PreH15 : ((base + length) <= UINT_MAX)) (PreH16 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH17 : ((0 : Int) < nl)) (PreH18 : ((0 : Int) <= start)) (PreH19 : (start < hl)) (PreH20 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH21 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  TT && emp 
|--
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base ho hl no nl retval_3) ”
  &&  emp
)

noncomputable def strstr_return_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base (hs + ((-base) * sizeof(UCHAR))) ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) no 2 retval_3)) (PreH2 : (retval_2 = (0 : Int))) (PreH3 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH4 : ((0 : Int) <= retval_2)) (PreH5 : (retval_2 < 256)) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval < 256)) (PreH10 : (haystack = (base + ho))) (PreH11 : (needle = (base + no))) (PreH12 : (ne = needle)) (PreH13 : (hs = ((base + ho) + start))) (PreH14 : ((0 : Int) < base)) (PreH15 : ((base + length) <= UINT_MAX)) (PreH16 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH17 : ((0 : Int) < nl)) (PreH18 : ((0 : Int) <= start)) (PreH19 : (start < hl)) (PreH20 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH21 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base ho hl no nl retval_3)

noncomputable def strstr_return_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < 256)) (PreH5 : (haystack = (base + ho))) (PreH6 : (needle = (base + no))) (PreH7 : (ne = needle)) (PreH8 : (hs = ((base + ho) + start))) (PreH9 : ((0 : Int) < base)) (PreH10 : ((base + length) <= UINT_MAX)) (PreH11 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH12 : ((0 : Int) < nl)) (PreH13 : ((0 : Int) <= start)) (PreH14 : (start < hl)) (PreH15 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH16 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
|--
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base ho hl no nl hs) ”
  &&  (ucharArray.full base length bytes)
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < 256)) (PreH5 : (haystack = (base + ho))) (PreH6 : (needle = (base + no))) (PreH7 : (ne = needle)) (PreH8 : (hs = ((base + ho) + start))) (PreH9 : ((0 : Int) < base)) (PreH10 : ((base + length) <= UINT_MAX)) (PreH11 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH12 : ((0 : Int) < nl)) (PreH13 : ((0 : Int) <= start)) (PreH14 : (start < hl)) (PreH15 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH16 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  TT && emp 
|--
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base ho hl no nl ((base + ho) + start)) ”
  &&  emp
)

noncomputable def strstr_return_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < 256)) (PreH5 : (haystack = (base + ho))) (PreH6 : (needle = (base + no))) (PreH7 : (ne = needle)) (PreH8 : (hs = ((base + ho) + start))) (PreH9 : ((0 : Int) < base)) (PreH10 : ((base + length) <= UINT_MAX)) (PreH11 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH12 : ((0 : Int) < nl)) (PreH13 : ((0 : Int) <= start)) (PreH14 : (start < hl)) (PreH15 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH16 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base ho hl no nl ((base + ho) + start))

noncomputable def strstr_return_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (haystack : Int) (needle : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = (0 : Int))) (PreH2 : ( SimpleC.stdlib.glibc.strstr_lib.gs_strchr  bytes base ho hl retval_2 retval_3)) (PreH3 : (retval_2 = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH4 : ((0 : Int) <= retval_2)) (PreH5 : (retval_2 < 256)) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval < 256)) (PreH10 : (haystack = (base + ho))) (PreH11 : (needle = (base + no))) (PreH12 : ((0 : Int) < base)) (PreH13 : ((base + length) <= UINT_MAX)) (PreH14 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) ,
  (ucharArray.full base length bytes)
|--
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base ho hl no nl retval_3) ”
  &&  (ucharArray.full base length bytes)
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (haystack : Int) (needle : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = (0 : Int))) (PreH2 : ( SimpleC.stdlib.glibc.strstr_lib.gs_strchr  bytes base ho hl retval_2 retval_3)) (PreH3 : (retval_2 = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH4 : ((0 : Int) <= retval_2)) (PreH5 : (retval_2 < 256)) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval < 256)) (PreH10 : (haystack = (base + ho))) (PreH11 : (needle = (base + no))) (PreH12 : ((0 : Int) < base)) (PreH13 : ((base + length) <= UINT_MAX)) (PreH14 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) ,
  TT && emp 
|--
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base ho hl no nl (0 : Int)) ”
  &&  emp
)

noncomputable def strstr_return_wit_8_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (haystack : Int) (needle : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = (0 : Int))) (PreH2 : ( SimpleC.stdlib.glibc.strstr_lib.gs_strchr  bytes base ho hl retval_2 retval_3)) (PreH3 : (retval_2 = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH4 : ((0 : Int) <= retval_2)) (PreH5 : (retval_2 < 256)) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval < 256)) (PreH10 : (haystack = (base + ho))) (PreH11 : (needle = (base + no))) (PreH12 : ((0 : Int) < base)) (PreH13 : ((base + length) <= UINT_MAX)) (PreH14 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) ,
  ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base ho hl no nl (0 : Int))

noncomputable def strstr_return_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (haystack : Int) (needle : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < 256)) (PreH5 : (haystack = (base + ho))) (PreH6 : (needle = (base + no))) (PreH7 : ((0 : Int) < base)) (PreH8 : ((base + length) <= UINT_MAX)) (PreH9 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) ,
  (ucharArray.full base length bytes)
|--
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base ho hl no nl haystack) ”
  &&  (ucharArray.full base length bytes)
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (haystack : Int) (needle : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < 256)) (PreH5 : (haystack = (base + ho))) (PreH6 : (needle = (base + no))) (PreH7 : ((0 : Int) < base)) (PreH8 : ((base + length) <= UINT_MAX)) (PreH9 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) ,
  TT && emp 
|--
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base ho hl no nl (base + ho)) ”
  &&  emp
)

noncomputable def strstr_return_wit_9_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (haystack : Int) (needle : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < 256)) (PreH5 : (haystack = (base + ho))) (PreH6 : (needle = (base + no))) (PreH7 : ((0 : Int) < base)) (PreH8 : ((base + length) <= UINT_MAX)) (PreH9 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) ,
  ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base ho hl no nl (base + ho))

noncomputable def strstr_partial_solve_wit_1_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (haystack : Int) (needle : Int) ,
forall (PreH1 : (haystack = (base + ho))) (PreH2 : (needle = (base + no))) (PreH3 : ((0 : Int) < base)) (PreH4 : ((base + length) <= UINT_MAX)) (PreH5 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) ,
  ((( &( "ne" ) )) # Ptr |-> (needle))
  ** ((( &( "hs" ) )) # Ptr |-> (haystack))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** (ucharArray.full base length bytes)
|--
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ” &&
  “ (no < length) ” &&
  “ ((0 : Int) <= no) ”
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (haystack : Int) (needle : Int) ,
forall (PreH1 : (haystack = (base + ho))) (PreH2 : (needle = (base + no))) (PreH3 : ((0 : Int) < base)) (PreH4 : ((base + length) <= UINT_MAX)) (PreH5 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) ,
  ((( &( "ne" ) )) # Ptr |-> (needle))
  ** ((( &( "hs" ) )) # Ptr |-> (haystack))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** (ucharArray.full base length bytes)
|--
  “ ((0 : Int) <= no) ” &&
  “ (no < length) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ”
)

noncomputable def strstr_partial_solve_wit_1_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (haystack : Int) (needle : Int) ,
forall (PreH1 : (haystack = (base + ho))) (PreH2 : (needle = (base + no))) (PreH3 : ((0 : Int) < base)) (PreH4 : ((base + length) <= UINT_MAX)) (PreH5 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) ,
  ((( &( "ne" ) )) # Ptr |-> (needle))
  ** ((( &( "hs" ) )) # Ptr |-> (haystack))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** (ucharArray.full base length bytes)
|--
  “ ((0 : Int) <= no) ”

noncomputable def strstr_partial_solve_wit_1_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (haystack : Int) (needle : Int) ,
forall (PreH1 : (haystack = (base + ho))) (PreH2 : (needle = (base + no))) (PreH3 : ((0 : Int) < base)) (PreH4 : ((base + length) <= UINT_MAX)) (PreH5 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) ,
  ((( &( "ne" ) )) # Ptr |-> (needle))
  ** ((( &( "hs" ) )) # Ptr |-> (haystack))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** (ucharArray.full base length bytes)
|--
  “ (no < length) ”

noncomputable def strstr_partial_solve_wit_1_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (haystack : Int) (needle : Int) ,
forall (PreH1 : (haystack = (base + ho))) (PreH2 : (needle = (base + no))) (PreH3 : ((0 : Int) < base)) (PreH4 : ((base + length) <= UINT_MAX)) (PreH5 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) ,
  ((( &( "ne" ) )) # Ptr |-> (needle))
  ** ((( &( "hs" ) )) # Ptr |-> (haystack))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** (ucharArray.full base length bytes)
|--
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ”

noncomputable def strstr_partial_solve_wit_1_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (haystack : Int) (needle : Int) ,
forall (PreH1 : (haystack = (base + ho))) (PreH2 : (needle = (base + no))) (PreH3 : ((0 : Int) < base)) (PreH4 : ((base + length) <= UINT_MAX)) (PreH5 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) ,
  (ucharArray.full base length bytes)
|--
  “ (needle = (base + no)) ” &&
  “ ((0 : Int) <= no) ” &&
  “ (no < length) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ” &&
  “ (haystack = (base + ho)) ” &&
  “ (needle = (base + no)) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl) ”
  &&  (ucharArray.full base length bytes)

noncomputable def strstr_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  strstr_partial_solve_wit_1_pure (programVariables := programVariables) -> strstr_partial_solve_wit_1_aux (programVariables := programVariables)

noncomputable def strstr_partial_solve_wit_2_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (haystack : Int) (needle : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < 256)) (PreH5 : (haystack = (base + ho))) (PreH6 : (needle = (base + no))) (PreH7 : ((0 : Int) < base)) (PreH8 : ((base + length) <= UINT_MAX)) (PreH9 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "ne" ) )) # Ptr |-> (needle))
  ** ((( &( "hs" ) )) # Ptr |-> (haystack))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
|--
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ” &&
  “ (no < length) ” &&
  “ ((0 : Int) <= no) ”
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (haystack : Int) (needle : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < 256)) (PreH5 : (haystack = (base + ho))) (PreH6 : (needle = (base + no))) (PreH7 : ((0 : Int) < base)) (PreH8 : ((base + length) <= UINT_MAX)) (PreH9 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "ne" ) )) # Ptr |-> (needle))
  ** ((( &( "hs" ) )) # Ptr |-> (haystack))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
|--
  “ ((0 : Int) <= no) ” &&
  “ (no < length) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ”
)

noncomputable def strstr_partial_solve_wit_2_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (haystack : Int) (needle : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < 256)) (PreH5 : (haystack = (base + ho))) (PreH6 : (needle = (base + no))) (PreH7 : ((0 : Int) < base)) (PreH8 : ((base + length) <= UINT_MAX)) (PreH9 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "ne" ) )) # Ptr |-> (needle))
  ** ((( &( "hs" ) )) # Ptr |-> (haystack))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
|--
  “ ((0 : Int) <= no) ”

noncomputable def strstr_partial_solve_wit_2_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (haystack : Int) (needle : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < 256)) (PreH5 : (haystack = (base + ho))) (PreH6 : (needle = (base + no))) (PreH7 : ((0 : Int) < base)) (PreH8 : ((base + length) <= UINT_MAX)) (PreH9 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "ne" ) )) # Ptr |-> (needle))
  ** ((( &( "hs" ) )) # Ptr |-> (haystack))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
|--
  “ (no < length) ”

noncomputable def strstr_partial_solve_wit_2_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (haystack : Int) (needle : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < 256)) (PreH5 : (haystack = (base + ho))) (PreH6 : (needle = (base + no))) (PreH7 : ((0 : Int) < base)) (PreH8 : ((base + length) <= UINT_MAX)) (PreH9 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "ne" ) )) # Ptr |-> (needle))
  ** ((( &( "hs" ) )) # Ptr |-> (haystack))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
|--
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ”

noncomputable def strstr_partial_solve_wit_2_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (haystack : Int) (needle : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < 256)) (PreH5 : (haystack = (base + ho))) (PreH6 : (needle = (base + no))) (PreH7 : ((0 : Int) < base)) (PreH8 : ((base + length) <= UINT_MAX)) (PreH9 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) ,
  (ucharArray.full base length bytes)
|--
  “ (needle = (base + no)) ” &&
  “ ((0 : Int) <= no) ” &&
  “ (no < length) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval = ((@Znth Int) (no) (bytes) ((0 : Int)))) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < 256) ” &&
  “ (haystack = (base + ho)) ” &&
  “ (needle = (base + no)) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl) ”
  &&  (ucharArray.full base length bytes)

noncomputable def strstr_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  strstr_partial_solve_wit_2_pure (programVariables := programVariables) -> strstr_partial_solve_wit_2_aux (programVariables := programVariables)

noncomputable def strstr_partial_solve_wit_3_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (haystack : Int) (needle : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval ≠ (0 : Int))) (PreH5 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval < 256)) (PreH8 : (haystack = (base + ho))) (PreH9 : (needle = (base + no))) (PreH10 : ((0 : Int) < base)) (PreH11 : ((base + length) <= UINT_MAX)) (PreH12 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "ne" ) )) # Ptr |-> (needle))
  ** ((( &( "hs" ) )) # Ptr |-> (haystack))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
|--
  “ ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes ho hl) ” &&
  “ ((ho + hl) < length) ” &&
  “ ((0 : Int) <= hl) ” &&
  “ ((0 : Int) <= ho) ”
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (haystack : Int) (needle : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval ≠ (0 : Int))) (PreH5 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval < 256)) (PreH8 : (haystack = (base + ho))) (PreH9 : (needle = (base + no))) (PreH10 : ((0 : Int) < base)) (PreH11 : ((base + length) <= UINT_MAX)) (PreH12 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "ne" ) )) # Ptr |-> (needle))
  ** ((( &( "hs" ) )) # Ptr |-> (haystack))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
|--
  “ ((0 : Int) <= ho) ” &&
  “ ((0 : Int) <= hl) ” &&
  “ ((ho + hl) < length) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes ho hl) ”
)

noncomputable def strstr_partial_solve_wit_3_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (haystack : Int) (needle : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval ≠ (0 : Int))) (PreH5 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval < 256)) (PreH8 : (haystack = (base + ho))) (PreH9 : (needle = (base + no))) (PreH10 : ((0 : Int) < base)) (PreH11 : ((base + length) <= UINT_MAX)) (PreH12 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "ne" ) )) # Ptr |-> (needle))
  ** ((( &( "hs" ) )) # Ptr |-> (haystack))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
|--
  “ ((0 : Int) <= ho) ”

noncomputable def strstr_partial_solve_wit_3_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (haystack : Int) (needle : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval ≠ (0 : Int))) (PreH5 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval < 256)) (PreH8 : (haystack = (base + ho))) (PreH9 : (needle = (base + no))) (PreH10 : ((0 : Int) < base)) (PreH11 : ((base + length) <= UINT_MAX)) (PreH12 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "ne" ) )) # Ptr |-> (needle))
  ** ((( &( "hs" ) )) # Ptr |-> (haystack))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
|--
  “ ((0 : Int) <= hl) ”

noncomputable def strstr_partial_solve_wit_3_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (haystack : Int) (needle : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval ≠ (0 : Int))) (PreH5 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval < 256)) (PreH8 : (haystack = (base + ho))) (PreH9 : (needle = (base + no))) (PreH10 : ((0 : Int) < base)) (PreH11 : ((base + length) <= UINT_MAX)) (PreH12 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "ne" ) )) # Ptr |-> (needle))
  ** ((( &( "hs" ) )) # Ptr |-> (haystack))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
|--
  “ ((ho + hl) < length) ”

noncomputable def strstr_partial_solve_wit_3_pure_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (haystack : Int) (needle : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval ≠ (0 : Int))) (PreH5 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval < 256)) (PreH8 : (haystack = (base + ho))) (PreH9 : (needle = (base + no))) (PreH10 : ((0 : Int) < base)) (PreH11 : ((base + length) <= UINT_MAX)) (PreH12 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "ne" ) )) # Ptr |-> (needle))
  ** ((( &( "hs" ) )) # Ptr |-> (haystack))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
|--
  “ ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes ho hl) ”

noncomputable def strstr_partial_solve_wit_3_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (haystack : Int) (needle : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval ≠ (0 : Int))) (PreH5 : (retval = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval < 256)) (PreH8 : (haystack = (base + ho))) (PreH9 : (needle = (base + no))) (PreH10 : ((0 : Int) < base)) (PreH11 : ((base + length) <= UINT_MAX)) (PreH12 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) ,
  (ucharArray.full base length bytes)
|--
  “ (haystack = (base + ho)) ” &&
  “ ((0 : Int) <= ho) ” &&
  “ ((0 : Int) <= hl) ” &&
  “ ((ho + hl) < length) ” &&
  “ ((0 : Int) < retval_2) ” &&
  “ (retval_2 < 256) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes ho hl) ” &&
  “ (retval_2 = ((@Znth Int) (no) (bytes) ((0 : Int)))) ” &&
  “ ((0 : Int) <= retval_2) ” &&
  “ (retval_2 < 256) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval = ((@Znth Int) (no) (bytes) ((0 : Int)))) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < 256) ” &&
  “ (haystack = (base + ho)) ” &&
  “ (needle = (base + no)) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl) ”
  &&  (ucharArray.full base length bytes)

noncomputable def strstr_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  strstr_partial_solve_wit_3_pure (programVariables := programVariables) -> strstr_partial_solve_wit_3_aux (programVariables := programVariables)

noncomputable def strstr_partial_solve_wit_4_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) ,
forall (PreH1 : (haystack = (base + ho))) (PreH2 : (needle = (base + no))) (PreH3 : (ne = needle)) (PreH4 : (hs = ((base + ho) + start))) (PreH5 : ((0 : Int) < base)) (PreH6 : ((base + length) <= UINT_MAX)) (PreH7 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH8 : ((0 : Int) < nl)) (PreH9 : ((0 : Int) <= start)) (PreH10 : (start < hl)) (PreH11 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH12 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** (ucharArray.full base length bytes)
|--
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ” &&
  “ ((no + 1) < length) ” &&
  “ ((0 : Int) <= (no + 1)) ”
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) ,
forall (PreH1 : (haystack = (base + ho))) (PreH2 : (needle = (base + no))) (PreH3 : (ne = needle)) (PreH4 : (hs = ((base + ho) + start))) (PreH5 : ((0 : Int) < base)) (PreH6 : ((base + length) <= UINT_MAX)) (PreH7 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH8 : ((0 : Int) < nl)) (PreH9 : ((0 : Int) <= start)) (PreH10 : (start < hl)) (PreH11 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH12 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** (ucharArray.full base length bytes)
|--
  “ ((0 : Int) <= (no + 1)) ” &&
  “ ((no + 1) < length) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ”
)

noncomputable def strstr_partial_solve_wit_4_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) ,
forall (PreH1 : (haystack = (base + ho))) (PreH2 : (needle = (base + no))) (PreH3 : (ne = needle)) (PreH4 : (hs = ((base + ho) + start))) (PreH5 : ((0 : Int) < base)) (PreH6 : ((base + length) <= UINT_MAX)) (PreH7 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH8 : ((0 : Int) < nl)) (PreH9 : ((0 : Int) <= start)) (PreH10 : (start < hl)) (PreH11 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH12 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** (ucharArray.full base length bytes)
|--
  “ ((0 : Int) <= (no + 1)) ”

noncomputable def strstr_partial_solve_wit_4_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) ,
forall (PreH1 : (haystack = (base + ho))) (PreH2 : (needle = (base + no))) (PreH3 : (ne = needle)) (PreH4 : (hs = ((base + ho) + start))) (PreH5 : ((0 : Int) < base)) (PreH6 : ((base + length) <= UINT_MAX)) (PreH7 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH8 : ((0 : Int) < nl)) (PreH9 : ((0 : Int) <= start)) (PreH10 : (start < hl)) (PreH11 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH12 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** (ucharArray.full base length bytes)
|--
  “ ((no + 1) < length) ”

noncomputable def strstr_partial_solve_wit_4_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) ,
forall (PreH1 : (haystack = (base + ho))) (PreH2 : (needle = (base + no))) (PreH3 : (ne = needle)) (PreH4 : (hs = ((base + ho) + start))) (PreH5 : ((0 : Int) < base)) (PreH6 : ((base + length) <= UINT_MAX)) (PreH7 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH8 : ((0 : Int) < nl)) (PreH9 : ((0 : Int) <= start)) (PreH10 : (start < hl)) (PreH11 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH12 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** (ucharArray.full base length bytes)
|--
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ”

noncomputable def strstr_partial_solve_wit_4_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) ,
forall (PreH1 : (haystack = (base + ho))) (PreH2 : (needle = (base + no))) (PreH3 : (ne = needle)) (PreH4 : (hs = ((base + ho) + start))) (PreH5 : ((0 : Int) < base)) (PreH6 : ((base + length) <= UINT_MAX)) (PreH7 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH8 : ((0 : Int) < nl)) (PreH9 : ((0 : Int) <= start)) (PreH10 : (start < hl)) (PreH11 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH12 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
|--
  “ ((ne + (1 * sizeof(UCHAR))) = (base + (no + 1))) ” &&
  “ ((0 : Int) <= (no + 1)) ” &&
  “ ((no + 1) < length) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ” &&
  “ (haystack = (base + ho)) ” &&
  “ (needle = (base + no)) ” &&
  “ (ne = needle) ” &&
  “ (hs = ((base + ho) + start)) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl) ” &&
  “ ((0 : Int) < nl) ” &&
  “ ((0 : Int) <= start) ” &&
  “ (start < hl) ” &&
  “ (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start) ”
  &&  (ucharArray.full base length bytes)

noncomputable def strstr_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  strstr_partial_solve_wit_4_pure (programVariables := programVariables) -> strstr_partial_solve_wit_4_aux (programVariables := programVariables)

noncomputable def strstr_partial_solve_wit_5_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < 256)) (PreH5 : (haystack = (base + ho))) (PreH6 : (needle = (base + no))) (PreH7 : (ne = needle)) (PreH8 : (hs = ((base + ho) + start))) (PreH9 : ((0 : Int) < base)) (PreH10 : ((base + length) <= UINT_MAX)) (PreH11 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH12 : ((0 : Int) < nl)) (PreH13 : ((0 : Int) <= start)) (PreH14 : (start < hl)) (PreH15 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH16 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ” &&
  “ ((no + 2) < length) ” &&
  “ ((0 : Int) <= (no + 2)) ”
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < 256)) (PreH5 : (haystack = (base + ho))) (PreH6 : (needle = (base + no))) (PreH7 : (ne = needle)) (PreH8 : (hs = ((base + ho) + start))) (PreH9 : ((0 : Int) < base)) (PreH10 : ((base + length) <= UINT_MAX)) (PreH11 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH12 : ((0 : Int) < nl)) (PreH13 : ((0 : Int) <= start)) (PreH14 : (start < hl)) (PreH15 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH16 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ ((0 : Int) <= (no + 2)) ” &&
  “ ((no + 2) < length) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ”
)

noncomputable def strstr_partial_solve_wit_5_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < 256)) (PreH5 : (haystack = (base + ho))) (PreH6 : (needle = (base + no))) (PreH7 : (ne = needle)) (PreH8 : (hs = ((base + ho) + start))) (PreH9 : ((0 : Int) < base)) (PreH10 : ((base + length) <= UINT_MAX)) (PreH11 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH12 : ((0 : Int) < nl)) (PreH13 : ((0 : Int) <= start)) (PreH14 : (start < hl)) (PreH15 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH16 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ ((0 : Int) <= (no + 2)) ”

noncomputable def strstr_partial_solve_wit_5_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < 256)) (PreH5 : (haystack = (base + ho))) (PreH6 : (needle = (base + no))) (PreH7 : (ne = needle)) (PreH8 : (hs = ((base + ho) + start))) (PreH9 : ((0 : Int) < base)) (PreH10 : ((base + length) <= UINT_MAX)) (PreH11 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH12 : ((0 : Int) < nl)) (PreH13 : ((0 : Int) <= start)) (PreH14 : (start < hl)) (PreH15 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH16 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ ((no + 2) < length) ”

noncomputable def strstr_partial_solve_wit_5_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < 256)) (PreH5 : (haystack = (base + ho))) (PreH6 : (needle = (base + no))) (PreH7 : (ne = needle)) (PreH8 : (hs = ((base + ho) + start))) (PreH9 : ((0 : Int) < base)) (PreH10 : ((base + length) <= UINT_MAX)) (PreH11 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH12 : ((0 : Int) < nl)) (PreH13 : ((0 : Int) <= start)) (PreH14 : (start < hl)) (PreH15 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH16 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ”

noncomputable def strstr_partial_solve_wit_5_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < 256)) (PreH5 : (haystack = (base + ho))) (PreH6 : (needle = (base + no))) (PreH7 : (ne = needle)) (PreH8 : (hs = ((base + ho) + start))) (PreH9 : ((0 : Int) < base)) (PreH10 : ((base + length) <= UINT_MAX)) (PreH11 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH12 : ((0 : Int) < nl)) (PreH13 : ((0 : Int) <= start)) (PreH14 : (start < hl)) (PreH15 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH16 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
|--
  “ ((ne + (2 * sizeof(UCHAR))) = (base + (no + 2))) ” &&
  “ ((0 : Int) <= (no + 2)) ” &&
  “ ((no + 2) < length) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int)))) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < 256) ” &&
  “ (haystack = (base + ho)) ” &&
  “ (needle = (base + no)) ” &&
  “ (ne = needle) ” &&
  “ (hs = ((base + ho) + start)) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl) ” &&
  “ ((0 : Int) < nl) ” &&
  “ ((0 : Int) <= start) ” &&
  “ (start < hl) ” &&
  “ (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start) ”
  &&  (ucharArray.full base length bytes)

noncomputable def strstr_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  strstr_partial_solve_wit_5_pure (programVariables := programVariables) -> strstr_partial_solve_wit_5_aux (programVariables := programVariables)

noncomputable def strstr_partial_solve_wit_6_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (0 : Int))) (PreH2 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH3 : ((0 : Int) <= retval_2)) (PreH4 : (retval_2 < 256)) (PreH5 : (retval ≠ (0 : Int))) (PreH6 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH7 : ((0 : Int) <= retval)) (PreH8 : (retval < 256)) (PreH9 : (haystack = (base + ho))) (PreH10 : (needle = (base + no))) (PreH11 : (ne = needle)) (PreH12 : (hs = ((base + ho) + start))) (PreH13 : ((0 : Int) < base)) (PreH14 : ((base + length) <= UINT_MAX)) (PreH15 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH16 : ((0 : Int) < nl)) (PreH17 : ((0 : Int) <= start)) (PreH18 : (start < hl)) (PreH19 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH20 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length (((base + ho) + start) + ((-base) * sizeof(UCHAR))) ((ho + hl) - (((base + ho) + start) + ((-base) * sizeof(UCHAR)))) no 2) ”
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (0 : Int))) (PreH2 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH3 : ((0 : Int) <= retval_2)) (PreH4 : (retval_2 < 256)) (PreH5 : (retval ≠ (0 : Int))) (PreH6 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH7 : ((0 : Int) <= retval)) (PreH8 : (retval < 256)) (PreH9 : (haystack = (base + ho))) (PreH10 : (needle = (base + no))) (PreH11 : (ne = needle)) (PreH12 : (hs = ((base + ho) + start))) (PreH13 : ((0 : Int) < base)) (PreH14 : ((base + length) <= UINT_MAX)) (PreH15 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH16 : ((0 : Int) < nl)) (PreH17 : ((0 : Int) <= start)) (PreH18 : (start < hl)) (PreH19 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH20 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length (((base + ho) + start) + ((-base) * sizeof(UCHAR))) ((ho + hl) - (((base + ho) + start) + ((-base) * sizeof(UCHAR)))) no 2) ”
)

noncomputable def strstr_partial_solve_wit_6_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (0 : Int))) (PreH2 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH3 : ((0 : Int) <= retval_2)) (PreH4 : (retval_2 < 256)) (PreH5 : (retval ≠ (0 : Int))) (PreH6 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH7 : ((0 : Int) <= retval)) (PreH8 : (retval < 256)) (PreH9 : (haystack = (base + ho))) (PreH10 : (needle = (base + no))) (PreH11 : (ne = needle)) (PreH12 : (hs = ((base + ho) + start))) (PreH13 : ((0 : Int) < base)) (PreH14 : ((base + length) <= UINT_MAX)) (PreH15 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH16 : ((0 : Int) < nl)) (PreH17 : ((0 : Int) <= start)) (PreH18 : (start < hl)) (PreH19 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH20 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length (((base + ho) + start) + ((-base) * sizeof(UCHAR))) ((ho + hl) - (((base + ho) + start) + ((-base) * sizeof(UCHAR)))) no 2) ”

noncomputable def strstr_partial_solve_wit_6_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (0 : Int))) (PreH2 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH3 : ((0 : Int) <= retval_2)) (PreH4 : (retval_2 < 256)) (PreH5 : (retval ≠ (0 : Int))) (PreH6 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH7 : ((0 : Int) <= retval)) (PreH8 : (retval < 256)) (PreH9 : (haystack = (base + ho))) (PreH10 : (needle = (base + no))) (PreH11 : (ne = needle)) (PreH12 : (hs = ((base + ho) + start))) (PreH13 : ((0 : Int) < base)) (PreH14 : ((base + length) <= UINT_MAX)) (PreH15 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH16 : ((0 : Int) < nl)) (PreH17 : ((0 : Int) <= start)) (PreH18 : (start < hl)) (PreH19 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH20 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
|--
  “ (hs = (base + (hs + ((-base) * sizeof(UCHAR))))) ” &&
  “ (ne = (base + no)) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length (hs + ((-base) * sizeof(UCHAR))) ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) no 2) ” &&
  “ (retval_2 = (0 : Int)) ” &&
  “ (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int)))) ” &&
  “ ((0 : Int) <= retval_2) ” &&
  “ (retval_2 < 256) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int)))) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < 256) ” &&
  “ (haystack = (base + ho)) ” &&
  “ (needle = (base + no)) ” &&
  “ (ne = needle) ” &&
  “ (hs = ((base + ho) + start)) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl) ” &&
  “ ((0 : Int) < nl) ” &&
  “ ((0 : Int) <= start) ” &&
  “ (start < hl) ” &&
  “ (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start) ”
  &&  (ucharArray.full base length bytes)

noncomputable def strstr_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  strstr_partial_solve_wit_6_pure (programVariables := programVariables) -> strstr_partial_solve_wit_6_aux (programVariables := programVariables)

noncomputable def strstr_partial_solve_wit_7_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH3 : ((0 : Int) <= retval_2)) (PreH4 : (retval_2 < 256)) (PreH5 : (retval ≠ (0 : Int))) (PreH6 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH7 : ((0 : Int) <= retval)) (PreH8 : (retval < 256)) (PreH9 : (haystack = (base + ho))) (PreH10 : (needle = (base + no))) (PreH11 : (ne = needle)) (PreH12 : (hs = ((base + ho) + start))) (PreH13 : ((0 : Int) < base)) (PreH14 : ((base + length) <= UINT_MAX)) (PreH15 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH16 : ((0 : Int) < nl)) (PreH17 : ((0 : Int) <= start)) (PreH18 : (start < hl)) (PreH19 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH20 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ” &&
  “ ((no + 3) < length) ” &&
  “ ((0 : Int) <= (no + 3)) ”
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH3 : ((0 : Int) <= retval_2)) (PreH4 : (retval_2 < 256)) (PreH5 : (retval ≠ (0 : Int))) (PreH6 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH7 : ((0 : Int) <= retval)) (PreH8 : (retval < 256)) (PreH9 : (haystack = (base + ho))) (PreH10 : (needle = (base + no))) (PreH11 : (ne = needle)) (PreH12 : (hs = ((base + ho) + start))) (PreH13 : ((0 : Int) < base)) (PreH14 : ((base + length) <= UINT_MAX)) (PreH15 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH16 : ((0 : Int) < nl)) (PreH17 : ((0 : Int) <= start)) (PreH18 : (start < hl)) (PreH19 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH20 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ ((0 : Int) <= (no + 3)) ” &&
  “ ((no + 3) < length) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ”
)

noncomputable def strstr_partial_solve_wit_7_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH3 : ((0 : Int) <= retval_2)) (PreH4 : (retval_2 < 256)) (PreH5 : (retval ≠ (0 : Int))) (PreH6 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH7 : ((0 : Int) <= retval)) (PreH8 : (retval < 256)) (PreH9 : (haystack = (base + ho))) (PreH10 : (needle = (base + no))) (PreH11 : (ne = needle)) (PreH12 : (hs = ((base + ho) + start))) (PreH13 : ((0 : Int) < base)) (PreH14 : ((base + length) <= UINT_MAX)) (PreH15 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH16 : ((0 : Int) < nl)) (PreH17 : ((0 : Int) <= start)) (PreH18 : (start < hl)) (PreH19 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH20 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ ((0 : Int) <= (no + 3)) ”

noncomputable def strstr_partial_solve_wit_7_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH3 : ((0 : Int) <= retval_2)) (PreH4 : (retval_2 < 256)) (PreH5 : (retval ≠ (0 : Int))) (PreH6 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH7 : ((0 : Int) <= retval)) (PreH8 : (retval < 256)) (PreH9 : (haystack = (base + ho))) (PreH10 : (needle = (base + no))) (PreH11 : (ne = needle)) (PreH12 : (hs = ((base + ho) + start))) (PreH13 : ((0 : Int) < base)) (PreH14 : ((base + length) <= UINT_MAX)) (PreH15 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH16 : ((0 : Int) < nl)) (PreH17 : ((0 : Int) <= start)) (PreH18 : (start < hl)) (PreH19 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH20 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ ((no + 3) < length) ”

noncomputable def strstr_partial_solve_wit_7_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH3 : ((0 : Int) <= retval_2)) (PreH4 : (retval_2 < 256)) (PreH5 : (retval ≠ (0 : Int))) (PreH6 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH7 : ((0 : Int) <= retval)) (PreH8 : (retval < 256)) (PreH9 : (haystack = (base + ho))) (PreH10 : (needle = (base + no))) (PreH11 : (ne = needle)) (PreH12 : (hs = ((base + ho) + start))) (PreH13 : ((0 : Int) < base)) (PreH14 : ((base + length) <= UINT_MAX)) (PreH15 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH16 : ((0 : Int) < nl)) (PreH17 : ((0 : Int) <= start)) (PreH18 : (start < hl)) (PreH19 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH20 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ”

noncomputable def strstr_partial_solve_wit_7_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH3 : ((0 : Int) <= retval_2)) (PreH4 : (retval_2 < 256)) (PreH5 : (retval ≠ (0 : Int))) (PreH6 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH7 : ((0 : Int) <= retval)) (PreH8 : (retval < 256)) (PreH9 : (haystack = (base + ho))) (PreH10 : (needle = (base + no))) (PreH11 : (ne = needle)) (PreH12 : (hs = ((base + ho) + start))) (PreH13 : ((0 : Int) < base)) (PreH14 : ((base + length) <= UINT_MAX)) (PreH15 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH16 : ((0 : Int) < nl)) (PreH17 : ((0 : Int) <= start)) (PreH18 : (start < hl)) (PreH19 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH20 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
|--
  “ ((ne + (3 * sizeof(UCHAR))) = (base + (no + 3))) ” &&
  “ ((0 : Int) <= (no + 3)) ” &&
  “ ((no + 3) < length) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int)))) ” &&
  “ ((0 : Int) <= retval_2) ” &&
  “ (retval_2 < 256) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int)))) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < 256) ” &&
  “ (haystack = (base + ho)) ” &&
  “ (needle = (base + no)) ” &&
  “ (ne = needle) ” &&
  “ (hs = ((base + ho) + start)) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl) ” &&
  “ ((0 : Int) < nl) ” &&
  “ ((0 : Int) <= start) ” &&
  “ (start < hl) ” &&
  “ (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start) ”
  &&  (ucharArray.full base length bytes)

noncomputable def strstr_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  strstr_partial_solve_wit_7_pure (programVariables := programVariables) -> strstr_partial_solve_wit_7_aux (programVariables := programVariables)

noncomputable def strstr_partial_solve_wit_8_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = (0 : Int))) (PreH2 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH3 : ((0 : Int) <= retval_3)) (PreH4 : (retval_3 < 256)) (PreH5 : (retval_2 ≠ (0 : Int))) (PreH6 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH7 : ((0 : Int) <= retval_2)) (PreH8 : (retval_2 < 256)) (PreH9 : (retval ≠ (0 : Int))) (PreH10 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH11 : ((0 : Int) <= retval)) (PreH12 : (retval < 256)) (PreH13 : (haystack = (base + ho))) (PreH14 : (needle = (base + no))) (PreH15 : (ne = needle)) (PreH16 : (hs = ((base + ho) + start))) (PreH17 : ((0 : Int) < base)) (PreH18 : ((base + length) <= UINT_MAX)) (PreH19 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH20 : ((0 : Int) < nl)) (PreH21 : ((0 : Int) <= start)) (PreH22 : (start < hl)) (PreH23 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH24 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length (((base + ho) + start) + ((-base) * sizeof(UCHAR))) ((ho + hl) - (((base + ho) + start) + ((-base) * sizeof(UCHAR)))) no 3) ”
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = (0 : Int))) (PreH2 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH3 : ((0 : Int) <= retval_3)) (PreH4 : (retval_3 < 256)) (PreH5 : (retval_2 ≠ (0 : Int))) (PreH6 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH7 : ((0 : Int) <= retval_2)) (PreH8 : (retval_2 < 256)) (PreH9 : (retval ≠ (0 : Int))) (PreH10 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH11 : ((0 : Int) <= retval)) (PreH12 : (retval < 256)) (PreH13 : (haystack = (base + ho))) (PreH14 : (needle = (base + no))) (PreH15 : (ne = needle)) (PreH16 : (hs = ((base + ho) + start))) (PreH17 : ((0 : Int) < base)) (PreH18 : ((base + length) <= UINT_MAX)) (PreH19 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH20 : ((0 : Int) < nl)) (PreH21 : ((0 : Int) <= start)) (PreH22 : (start < hl)) (PreH23 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH24 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length (((base + ho) + start) + ((-base) * sizeof(UCHAR))) ((ho + hl) - (((base + ho) + start) + ((-base) * sizeof(UCHAR)))) no 3) ”
)

noncomputable def strstr_partial_solve_wit_8_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = (0 : Int))) (PreH2 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH3 : ((0 : Int) <= retval_3)) (PreH4 : (retval_3 < 256)) (PreH5 : (retval_2 ≠ (0 : Int))) (PreH6 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH7 : ((0 : Int) <= retval_2)) (PreH8 : (retval_2 < 256)) (PreH9 : (retval ≠ (0 : Int))) (PreH10 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH11 : ((0 : Int) <= retval)) (PreH12 : (retval < 256)) (PreH13 : (haystack = (base + ho))) (PreH14 : (needle = (base + no))) (PreH15 : (ne = needle)) (PreH16 : (hs = ((base + ho) + start))) (PreH17 : ((0 : Int) < base)) (PreH18 : ((base + length) <= UINT_MAX)) (PreH19 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH20 : ((0 : Int) < nl)) (PreH21 : ((0 : Int) <= start)) (PreH22 : (start < hl)) (PreH23 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH24 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length (((base + ho) + start) + ((-base) * sizeof(UCHAR))) ((ho + hl) - (((base + ho) + start) + ((-base) * sizeof(UCHAR)))) no 3) ”

noncomputable def strstr_partial_solve_wit_8_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = (0 : Int))) (PreH2 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH3 : ((0 : Int) <= retval_3)) (PreH4 : (retval_3 < 256)) (PreH5 : (retval_2 ≠ (0 : Int))) (PreH6 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH7 : ((0 : Int) <= retval_2)) (PreH8 : (retval_2 < 256)) (PreH9 : (retval ≠ (0 : Int))) (PreH10 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH11 : ((0 : Int) <= retval)) (PreH12 : (retval < 256)) (PreH13 : (haystack = (base + ho))) (PreH14 : (needle = (base + no))) (PreH15 : (ne = needle)) (PreH16 : (hs = ((base + ho) + start))) (PreH17 : ((0 : Int) < base)) (PreH18 : ((base + length) <= UINT_MAX)) (PreH19 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH20 : ((0 : Int) < nl)) (PreH21 : ((0 : Int) <= start)) (PreH22 : (start < hl)) (PreH23 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH24 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
|--
  “ (hs = (base + (hs + ((-base) * sizeof(UCHAR))))) ” &&
  “ (ne = (base + no)) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length (hs + ((-base) * sizeof(UCHAR))) ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) no 3) ” &&
  “ (retval_3 = (0 : Int)) ” &&
  “ (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int)))) ” &&
  “ ((0 : Int) <= retval_3) ” &&
  “ (retval_3 < 256) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int)))) ” &&
  “ ((0 : Int) <= retval_2) ” &&
  “ (retval_2 < 256) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int)))) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < 256) ” &&
  “ (haystack = (base + ho)) ” &&
  “ (needle = (base + no)) ” &&
  “ (ne = needle) ” &&
  “ (hs = ((base + ho) + start)) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl) ” &&
  “ ((0 : Int) < nl) ” &&
  “ ((0 : Int) <= start) ” &&
  “ (start < hl) ” &&
  “ (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start) ”
  &&  (ucharArray.full base length bytes)

noncomputable def strstr_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  strstr_partial_solve_wit_8_pure (programVariables := programVariables) -> strstr_partial_solve_wit_8_aux (programVariables := programVariables)

noncomputable def strstr_partial_solve_wit_9_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH3 : ((0 : Int) <= retval_3)) (PreH4 : (retval_3 < 256)) (PreH5 : (retval_2 ≠ (0 : Int))) (PreH6 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH7 : ((0 : Int) <= retval_2)) (PreH8 : (retval_2 < 256)) (PreH9 : (retval ≠ (0 : Int))) (PreH10 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH11 : ((0 : Int) <= retval)) (PreH12 : (retval < 256)) (PreH13 : (haystack = (base + ho))) (PreH14 : (needle = (base + no))) (PreH15 : (ne = needle)) (PreH16 : (hs = ((base + ho) + start))) (PreH17 : ((0 : Int) < base)) (PreH18 : ((base + length) <= UINT_MAX)) (PreH19 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH20 : ((0 : Int) < nl)) (PreH21 : ((0 : Int) <= start)) (PreH22 : (start < hl)) (PreH23 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH24 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  ((( &( "ne_len" ) )) # UInt64 |->_)
  ** (ucharArray.full base length bytes)
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes no nl) ” &&
  “ ((no + nl) < length) ” &&
  “ ((0 : Int) <= no) ”
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH3 : ((0 : Int) <= retval_3)) (PreH4 : (retval_3 < 256)) (PreH5 : (retval_2 ≠ (0 : Int))) (PreH6 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH7 : ((0 : Int) <= retval_2)) (PreH8 : (retval_2 < 256)) (PreH9 : (retval ≠ (0 : Int))) (PreH10 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH11 : ((0 : Int) <= retval)) (PreH12 : (retval < 256)) (PreH13 : (haystack = (base + ho))) (PreH14 : (needle = (base + no))) (PreH15 : (ne = needle)) (PreH16 : (hs = ((base + ho) + start))) (PreH17 : ((0 : Int) < base)) (PreH18 : ((base + length) <= UINT_MAX)) (PreH19 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH20 : ((0 : Int) < nl)) (PreH21 : ((0 : Int) <= start)) (PreH22 : (start < hl)) (PreH23 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH24 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  ((( &( "ne_len" ) )) # UInt64 |->_)
  ** (ucharArray.full base length bytes)
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ ((0 : Int) <= no) ” &&
  “ ((no + nl) < length) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes no nl) ”
)

noncomputable def strstr_partial_solve_wit_9_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH3 : ((0 : Int) <= retval_3)) (PreH4 : (retval_3 < 256)) (PreH5 : (retval_2 ≠ (0 : Int))) (PreH6 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH7 : ((0 : Int) <= retval_2)) (PreH8 : (retval_2 < 256)) (PreH9 : (retval ≠ (0 : Int))) (PreH10 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH11 : ((0 : Int) <= retval)) (PreH12 : (retval < 256)) (PreH13 : (haystack = (base + ho))) (PreH14 : (needle = (base + no))) (PreH15 : (ne = needle)) (PreH16 : (hs = ((base + ho) + start))) (PreH17 : ((0 : Int) < base)) (PreH18 : ((base + length) <= UINT_MAX)) (PreH19 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH20 : ((0 : Int) < nl)) (PreH21 : ((0 : Int) <= start)) (PreH22 : (start < hl)) (PreH23 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH24 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  ((( &( "ne_len" ) )) # UInt64 |->_)
  ** (ucharArray.full base length bytes)
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ ((0 : Int) <= no) ”

noncomputable def strstr_partial_solve_wit_9_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH3 : ((0 : Int) <= retval_3)) (PreH4 : (retval_3 < 256)) (PreH5 : (retval_2 ≠ (0 : Int))) (PreH6 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH7 : ((0 : Int) <= retval_2)) (PreH8 : (retval_2 < 256)) (PreH9 : (retval ≠ (0 : Int))) (PreH10 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH11 : ((0 : Int) <= retval)) (PreH12 : (retval < 256)) (PreH13 : (haystack = (base + ho))) (PreH14 : (needle = (base + no))) (PreH15 : (ne = needle)) (PreH16 : (hs = ((base + ho) + start))) (PreH17 : ((0 : Int) < base)) (PreH18 : ((base + length) <= UINT_MAX)) (PreH19 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH20 : ((0 : Int) < nl)) (PreH21 : ((0 : Int) <= start)) (PreH22 : (start < hl)) (PreH23 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH24 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  ((( &( "ne_len" ) )) # UInt64 |->_)
  ** (ucharArray.full base length bytes)
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ ((no + nl) < length) ”

noncomputable def strstr_partial_solve_wit_9_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH3 : ((0 : Int) <= retval_3)) (PreH4 : (retval_3 < 256)) (PreH5 : (retval_2 ≠ (0 : Int))) (PreH6 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH7 : ((0 : Int) <= retval_2)) (PreH8 : (retval_2 < 256)) (PreH9 : (retval ≠ (0 : Int))) (PreH10 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH11 : ((0 : Int) <= retval)) (PreH12 : (retval < 256)) (PreH13 : (haystack = (base + ho))) (PreH14 : (needle = (base + no))) (PreH15 : (ne = needle)) (PreH16 : (hs = ((base + ho) + start))) (PreH17 : ((0 : Int) < base)) (PreH18 : ((base + length) <= UINT_MAX)) (PreH19 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH20 : ((0 : Int) < nl)) (PreH21 : ((0 : Int) <= start)) (PreH22 : (start < hl)) (PreH23 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH24 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  ((( &( "ne_len" ) )) # UInt64 |->_)
  ** (ucharArray.full base length bytes)
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes no nl) ”

noncomputable def strstr_partial_solve_wit_9_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH3 : ((0 : Int) <= retval_3)) (PreH4 : (retval_3 < 256)) (PreH5 : (retval_2 ≠ (0 : Int))) (PreH6 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH7 : ((0 : Int) <= retval_2)) (PreH8 : (retval_2 < 256)) (PreH9 : (retval ≠ (0 : Int))) (PreH10 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH11 : ((0 : Int) <= retval)) (PreH12 : (retval < 256)) (PreH13 : (haystack = (base + ho))) (PreH14 : (needle = (base + no))) (PreH15 : (ne = needle)) (PreH16 : (hs = ((base + ho) + start))) (PreH17 : ((0 : Int) < base)) (PreH18 : ((base + length) <= UINT_MAX)) (PreH19 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH20 : ((0 : Int) < nl)) (PreH21 : ((0 : Int) <= start)) (PreH22 : (start < hl)) (PreH23 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH24 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
|--
  “ (ne = (base + no)) ” &&
  “ ((0 : Int) <= no) ” &&
  “ ((0 : Int) <= nl) ” &&
  “ ((no + nl) < length) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes no nl) ” &&
  “ (retval_3 ≠ (0 : Int)) ” &&
  “ (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int)))) ” &&
  “ ((0 : Int) <= retval_3) ” &&
  “ (retval_3 < 256) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int)))) ” &&
  “ ((0 : Int) <= retval_2) ” &&
  “ (retval_2 < 256) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int)))) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < 256) ” &&
  “ (haystack = (base + ho)) ” &&
  “ (needle = (base + no)) ” &&
  “ (ne = needle) ” &&
  “ (hs = ((base + ho) + start)) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl) ” &&
  “ ((0 : Int) < nl) ” &&
  “ ((0 : Int) <= start) ” &&
  “ (start < hl) ” &&
  “ (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start) ”
  &&  (ucharArray.full base length bytes)

noncomputable def strstr_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  strstr_partial_solve_wit_9_pure (programVariables := programVariables) -> strstr_partial_solve_wit_9_aux (programVariables := programVariables)

noncomputable def strstr_partial_solve_wit_10_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH3 : ((0 : Int) <= retval_3)) (PreH4 : (retval_3 < 256)) (PreH5 : (retval_2 ≠ (0 : Int))) (PreH6 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH7 : ((0 : Int) <= retval_2)) (PreH8 : (retval_2 < 256)) (PreH9 : (retval ≠ (0 : Int))) (PreH10 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH11 : ((0 : Int) <= retval)) (PreH12 : (retval < 256)) (PreH13 : (haystack = (base + ho))) (PreH14 : (needle = (base + no))) (PreH15 : (ne = needle)) (PreH16 : (hs = ((base + ho) + start))) (PreH17 : ((0 : Int) < base)) (PreH18 : ((base + length) <= UINT_MAX)) (PreH19 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH20 : ((0 : Int) < nl)) (PreH21 : ((0 : Int) <= start)) (PreH22 : (start < hl)) (PreH23 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH24 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  ((( &( "hs_len" ) )) # UInt64 |->_)
  ** (ucharArray.full base length bytes)
  ** ((( &( "ne_len" ) )) # UInt64 |-> (nl))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes (((base + ho) + start) + ((-base) * sizeof(UCHAR))) ((ho + hl) - (((base + ho) + start) + ((-base) * sizeof(UCHAR))))) ” &&
  “ (((((base + ho) + start) + ((-base) * sizeof(UCHAR))) + ((ho + hl) - (((base + ho) + start) + ((-base) * sizeof(UCHAR))))) < length) ” &&
  “ ((0 : Int) <= (((base + ho) + start) + ((-base) * sizeof(UCHAR)))) ”
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (nl <= 18446744073709551615)) (PreH2 : (nl >= (0 : Int))) (PreH3 : (retval_3 ≠ (0 : Int))) (PreH4 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH5 : ((0 : Int) <= retval_3)) (PreH6 : (retval_3 < 256)) (PreH7 : (retval_2 ≠ (0 : Int))) (PreH8 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH9 : ((0 : Int) <= retval_2)) (PreH10 : (retval_2 < 256)) (PreH11 : (retval ≠ (0 : Int))) (PreH12 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH13 : ((0 : Int) <= retval)) (PreH14 : (retval < 256)) (PreH15 : (haystack = (base + ho))) (PreH16 : (needle = (base + no))) (PreH17 : (ne = needle)) (PreH18 : (hs = ((base + ho) + start))) (PreH19 : ((0 : Int) < base)) (PreH20 : ((base + length) <= UINT_MAX)) (PreH21 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH22 : ((0 : Int) < nl)) (PreH23 : ((0 : Int) <= start)) (PreH24 : (start < hl)) (PreH25 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH26 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  ((( &( "hs_len" ) )) # UInt64 |->_)
  ** (ucharArray.full base length bytes)
  ** ((( &( "ne_len" ) )) # UInt64 |-> (nl))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ ((0 : Int) <= (((base + ho) + start) + ((-base) * sizeof(UCHAR)))) ” &&
  “ (((((base + ho) + start) + ((-base) * sizeof(UCHAR))) + ((ho + hl) - (((base + ho) + start) + ((-base) * sizeof(UCHAR))))) < length) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes (((base + ho) + start) + ((-base) * sizeof(UCHAR))) ((ho + hl) - (((base + ho) + start) + ((-base) * sizeof(UCHAR))))) ”
)

noncomputable def strstr_partial_solve_wit_10_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (nl <= 18446744073709551615)) (PreH2 : (nl >= (0 : Int))) (PreH3 : (retval_3 ≠ (0 : Int))) (PreH4 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH5 : ((0 : Int) <= retval_3)) (PreH6 : (retval_3 < 256)) (PreH7 : (retval_2 ≠ (0 : Int))) (PreH8 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH9 : ((0 : Int) <= retval_2)) (PreH10 : (retval_2 < 256)) (PreH11 : (retval ≠ (0 : Int))) (PreH12 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH13 : ((0 : Int) <= retval)) (PreH14 : (retval < 256)) (PreH15 : (haystack = (base + ho))) (PreH16 : (needle = (base + no))) (PreH17 : (ne = needle)) (PreH18 : (hs = ((base + ho) + start))) (PreH19 : ((0 : Int) < base)) (PreH20 : ((base + length) <= UINT_MAX)) (PreH21 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH22 : ((0 : Int) < nl)) (PreH23 : ((0 : Int) <= start)) (PreH24 : (start < hl)) (PreH25 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH26 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  ((( &( "hs_len" ) )) # UInt64 |->_)
  ** (ucharArray.full base length bytes)
  ** ((( &( "ne_len" ) )) # UInt64 |-> (nl))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ ((0 : Int) <= (((base + ho) + start) + ((-base) * sizeof(UCHAR)))) ”

noncomputable def strstr_partial_solve_wit_10_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (nl <= 18446744073709551615)) (PreH2 : (nl >= (0 : Int))) (PreH3 : (retval_3 ≠ (0 : Int))) (PreH4 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH5 : ((0 : Int) <= retval_3)) (PreH6 : (retval_3 < 256)) (PreH7 : (retval_2 ≠ (0 : Int))) (PreH8 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH9 : ((0 : Int) <= retval_2)) (PreH10 : (retval_2 < 256)) (PreH11 : (retval ≠ (0 : Int))) (PreH12 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH13 : ((0 : Int) <= retval)) (PreH14 : (retval < 256)) (PreH15 : (haystack = (base + ho))) (PreH16 : (needle = (base + no))) (PreH17 : (ne = needle)) (PreH18 : (hs = ((base + ho) + start))) (PreH19 : ((0 : Int) < base)) (PreH20 : ((base + length) <= UINT_MAX)) (PreH21 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH22 : ((0 : Int) < nl)) (PreH23 : ((0 : Int) <= start)) (PreH24 : (start < hl)) (PreH25 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH26 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  ((( &( "hs_len" ) )) # UInt64 |->_)
  ** (ucharArray.full base length bytes)
  ** ((( &( "ne_len" ) )) # UInt64 |-> (nl))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ (((((base + ho) + start) + ((-base) * sizeof(UCHAR))) + ((ho + hl) - (((base + ho) + start) + ((-base) * sizeof(UCHAR))))) < length) ”

noncomputable def strstr_partial_solve_wit_10_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (nl <= 18446744073709551615)) (PreH2 : (nl >= (0 : Int))) (PreH3 : (retval_3 ≠ (0 : Int))) (PreH4 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH5 : ((0 : Int) <= retval_3)) (PreH6 : (retval_3 < 256)) (PreH7 : (retval_2 ≠ (0 : Int))) (PreH8 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH9 : ((0 : Int) <= retval_2)) (PreH10 : (retval_2 < 256)) (PreH11 : (retval ≠ (0 : Int))) (PreH12 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH13 : ((0 : Int) <= retval)) (PreH14 : (retval < 256)) (PreH15 : (haystack = (base + ho))) (PreH16 : (needle = (base + no))) (PreH17 : (ne = needle)) (PreH18 : (hs = ((base + ho) + start))) (PreH19 : ((0 : Int) < base)) (PreH20 : ((base + length) <= UINT_MAX)) (PreH21 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH22 : ((0 : Int) < nl)) (PreH23 : ((0 : Int) <= start)) (PreH24 : (start < hl)) (PreH25 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH26 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  ((( &( "hs_len" ) )) # UInt64 |->_)
  ** (ucharArray.full base length bytes)
  ** ((( &( "ne_len" ) )) # UInt64 |-> (nl))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes (((base + ho) + start) + ((-base) * sizeof(UCHAR))) ((ho + hl) - (((base + ho) + start) + ((-base) * sizeof(UCHAR))))) ”

noncomputable def strstr_partial_solve_wit_10_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH3 : ((0 : Int) <= retval_3)) (PreH4 : (retval_3 < 256)) (PreH5 : (retval_2 ≠ (0 : Int))) (PreH6 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH7 : ((0 : Int) <= retval_2)) (PreH8 : (retval_2 < 256)) (PreH9 : (retval ≠ (0 : Int))) (PreH10 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH11 : ((0 : Int) <= retval)) (PreH12 : (retval < 256)) (PreH13 : (haystack = (base + ho))) (PreH14 : (needle = (base + no))) (PreH15 : (ne = needle)) (PreH16 : (hs = ((base + ho) + start))) (PreH17 : ((0 : Int) < base)) (PreH18 : ((base + length) <= UINT_MAX)) (PreH19 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH20 : ((0 : Int) < nl)) (PreH21 : ((0 : Int) <= start)) (PreH22 : (start < hl)) (PreH23 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH24 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
|--
  “ (hs = (base + (hs + ((-base) * sizeof(UCHAR))))) ” &&
  “ ((0 : Int) <= (hs + ((-base) * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) <= ((ho + hl) - (hs + ((-base) * sizeof(UCHAR))))) ” &&
  “ (((hs + ((-base) * sizeof(UCHAR))) + ((ho + hl) - (hs + ((-base) * sizeof(UCHAR))))) < length) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes (hs + ((-base) * sizeof(UCHAR))) ((ho + hl) - (hs + ((-base) * sizeof(UCHAR))))) ” &&
  “ (retval_3 ≠ (0 : Int)) ” &&
  “ (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int)))) ” &&
  “ ((0 : Int) <= retval_3) ” &&
  “ (retval_3 < 256) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int)))) ” &&
  “ ((0 : Int) <= retval_2) ” &&
  “ (retval_2 < 256) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int)))) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < 256) ” &&
  “ (haystack = (base + ho)) ” &&
  “ (needle = (base + no)) ” &&
  “ (ne = needle) ” &&
  “ (hs = ((base + ho) + start)) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl) ” &&
  “ ((0 : Int) < nl) ” &&
  “ ((0 : Int) <= start) ” &&
  “ (start < hl) ” &&
  “ (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start) ”
  &&  (ucharArray.full base length bytes)

noncomputable def strstr_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  strstr_partial_solve_wit_10_pure (programVariables := programVariables) -> strstr_partial_solve_wit_10_aux (programVariables := programVariables)

noncomputable def strstr_partial_solve_wit_11_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval_4 >= nl)) (PreH2 : ( SimpleC.stdlib.glibc.strstr_lib.gs_probe  ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) (Z.lor nl 512) retval_4)) (PreH3 : (retval_3 ≠ (0 : Int))) (PreH4 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH5 : ((0 : Int) <= retval_3)) (PreH6 : (retval_3 < 256)) (PreH7 : (retval_2 ≠ (0 : Int))) (PreH8 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH9 : ((0 : Int) <= retval_2)) (PreH10 : (retval_2 < 256)) (PreH11 : (retval ≠ (0 : Int))) (PreH12 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH13 : ((0 : Int) <= retval)) (PreH14 : (retval < 256)) (PreH15 : (haystack = (base + ho))) (PreH16 : (needle = (base + no))) (PreH17 : (ne = needle)) (PreH18 : (hs = ((base + ho) + start))) (PreH19 : ((0 : Int) < base)) (PreH20 : ((base + length) <= UINT_MAX)) (PreH21 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH22 : ((0 : Int) < nl)) (PreH23 : ((0 : Int) <= start)) (PreH24 : (start < hl)) (PreH25 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH26 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "hs_len" ) )) # UInt64 |-> (retval_4))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (nl))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ ((no + nl) <= length) ” &&
  “ (((((base + ho) + start) + ((-base) * sizeof(UCHAR))) + nl) <= length) ” &&
  “ ((0 : Int) <= no) ” &&
  “ ((0 : Int) <= (((base + ho) + start) + ((-base) * sizeof(UCHAR)))) ”
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (nl <= 18446744073709551615)) (PreH2 : (retval_4 <= 18446744073709551615)) (PreH3 : (nl >= (0 : Int))) (PreH4 : (retval_4 >= (0 : Int))) (PreH5 : (retval_4 >= nl)) (PreH6 : ( SimpleC.stdlib.glibc.strstr_lib.gs_probe  ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) (Z.lor nl 512) retval_4)) (PreH7 : (retval_3 ≠ (0 : Int))) (PreH8 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH9 : ((0 : Int) <= retval_3)) (PreH10 : (retval_3 < 256)) (PreH11 : (retval_2 ≠ (0 : Int))) (PreH12 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH13 : ((0 : Int) <= retval_2)) (PreH14 : (retval_2 < 256)) (PreH15 : (retval ≠ (0 : Int))) (PreH16 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH17 : ((0 : Int) <= retval)) (PreH18 : (retval < 256)) (PreH19 : (haystack = (base + ho))) (PreH20 : (needle = (base + no))) (PreH21 : (ne = needle)) (PreH22 : (hs = ((base + ho) + start))) (PreH23 : ((0 : Int) < base)) (PreH24 : ((base + length) <= UINT_MAX)) (PreH25 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH26 : ((0 : Int) < nl)) (PreH27 : ((0 : Int) <= start)) (PreH28 : (start < hl)) (PreH29 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH30 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "hs_len" ) )) # UInt64 |-> (retval_4))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (nl))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ ((0 : Int) <= (((base + ho) + start) + ((-base) * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) <= no) ” &&
  “ (((((base + ho) + start) + ((-base) * sizeof(UCHAR))) + nl) <= length) ” &&
  “ ((no + nl) <= length) ”
)

noncomputable def strstr_partial_solve_wit_11_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (nl <= 18446744073709551615)) (PreH2 : (retval_4 <= 18446744073709551615)) (PreH3 : (nl >= (0 : Int))) (PreH4 : (retval_4 >= (0 : Int))) (PreH5 : (retval_4 >= nl)) (PreH6 : ( SimpleC.stdlib.glibc.strstr_lib.gs_probe  ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) (Z.lor nl 512) retval_4)) (PreH7 : (retval_3 ≠ (0 : Int))) (PreH8 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH9 : ((0 : Int) <= retval_3)) (PreH10 : (retval_3 < 256)) (PreH11 : (retval_2 ≠ (0 : Int))) (PreH12 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH13 : ((0 : Int) <= retval_2)) (PreH14 : (retval_2 < 256)) (PreH15 : (retval ≠ (0 : Int))) (PreH16 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH17 : ((0 : Int) <= retval)) (PreH18 : (retval < 256)) (PreH19 : (haystack = (base + ho))) (PreH20 : (needle = (base + no))) (PreH21 : (ne = needle)) (PreH22 : (hs = ((base + ho) + start))) (PreH23 : ((0 : Int) < base)) (PreH24 : ((base + length) <= UINT_MAX)) (PreH25 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH26 : ((0 : Int) < nl)) (PreH27 : ((0 : Int) <= start)) (PreH28 : (start < hl)) (PreH29 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH30 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "hs_len" ) )) # UInt64 |-> (retval_4))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (nl))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ ((0 : Int) <= (((base + ho) + start) + ((-base) * sizeof(UCHAR)))) ”

noncomputable def strstr_partial_solve_wit_11_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (nl <= 18446744073709551615)) (PreH2 : (retval_4 <= 18446744073709551615)) (PreH3 : (nl >= (0 : Int))) (PreH4 : (retval_4 >= (0 : Int))) (PreH5 : (retval_4 >= nl)) (PreH6 : ( SimpleC.stdlib.glibc.strstr_lib.gs_probe  ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) (Z.lor nl 512) retval_4)) (PreH7 : (retval_3 ≠ (0 : Int))) (PreH8 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH9 : ((0 : Int) <= retval_3)) (PreH10 : (retval_3 < 256)) (PreH11 : (retval_2 ≠ (0 : Int))) (PreH12 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH13 : ((0 : Int) <= retval_2)) (PreH14 : (retval_2 < 256)) (PreH15 : (retval ≠ (0 : Int))) (PreH16 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH17 : ((0 : Int) <= retval)) (PreH18 : (retval < 256)) (PreH19 : (haystack = (base + ho))) (PreH20 : (needle = (base + no))) (PreH21 : (ne = needle)) (PreH22 : (hs = ((base + ho) + start))) (PreH23 : ((0 : Int) < base)) (PreH24 : ((base + length) <= UINT_MAX)) (PreH25 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH26 : ((0 : Int) < nl)) (PreH27 : ((0 : Int) <= start)) (PreH28 : (start < hl)) (PreH29 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH30 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "hs_len" ) )) # UInt64 |-> (retval_4))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (nl))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ ((0 : Int) <= no) ”

noncomputable def strstr_partial_solve_wit_11_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (nl <= 18446744073709551615)) (PreH2 : (retval_4 <= 18446744073709551615)) (PreH3 : (nl >= (0 : Int))) (PreH4 : (retval_4 >= (0 : Int))) (PreH5 : (retval_4 >= nl)) (PreH6 : ( SimpleC.stdlib.glibc.strstr_lib.gs_probe  ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) (Z.lor nl 512) retval_4)) (PreH7 : (retval_3 ≠ (0 : Int))) (PreH8 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH9 : ((0 : Int) <= retval_3)) (PreH10 : (retval_3 < 256)) (PreH11 : (retval_2 ≠ (0 : Int))) (PreH12 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH13 : ((0 : Int) <= retval_2)) (PreH14 : (retval_2 < 256)) (PreH15 : (retval ≠ (0 : Int))) (PreH16 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH17 : ((0 : Int) <= retval)) (PreH18 : (retval < 256)) (PreH19 : (haystack = (base + ho))) (PreH20 : (needle = (base + no))) (PreH21 : (ne = needle)) (PreH22 : (hs = ((base + ho) + start))) (PreH23 : ((0 : Int) < base)) (PreH24 : ((base + length) <= UINT_MAX)) (PreH25 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH26 : ((0 : Int) < nl)) (PreH27 : ((0 : Int) <= start)) (PreH28 : (start < hl)) (PreH29 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH30 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "hs_len" ) )) # UInt64 |-> (retval_4))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (nl))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ (((((base + ho) + start) + ((-base) * sizeof(UCHAR))) + nl) <= length) ”

noncomputable def strstr_partial_solve_wit_11_pure_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (nl <= 18446744073709551615)) (PreH2 : (retval_4 <= 18446744073709551615)) (PreH3 : (nl >= (0 : Int))) (PreH4 : (retval_4 >= (0 : Int))) (PreH5 : (retval_4 >= nl)) (PreH6 : ( SimpleC.stdlib.glibc.strstr_lib.gs_probe  ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) (Z.lor nl 512) retval_4)) (PreH7 : (retval_3 ≠ (0 : Int))) (PreH8 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH9 : ((0 : Int) <= retval_3)) (PreH10 : (retval_3 < 256)) (PreH11 : (retval_2 ≠ (0 : Int))) (PreH12 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH13 : ((0 : Int) <= retval_2)) (PreH14 : (retval_2 < 256)) (PreH15 : (retval ≠ (0 : Int))) (PreH16 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH17 : ((0 : Int) <= retval)) (PreH18 : (retval < 256)) (PreH19 : (haystack = (base + ho))) (PreH20 : (needle = (base + no))) (PreH21 : (ne = needle)) (PreH22 : (hs = ((base + ho) + start))) (PreH23 : ((0 : Int) < base)) (PreH24 : ((base + length) <= UINT_MAX)) (PreH25 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH26 : ((0 : Int) < nl)) (PreH27 : ((0 : Int) <= start)) (PreH28 : (start < hl)) (PreH29 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH30 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "hs_len" ) )) # UInt64 |-> (retval_4))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (nl))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ ((no + nl) <= length) ”

noncomputable def strstr_partial_solve_wit_11_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval_4 >= nl)) (PreH2 : ( SimpleC.stdlib.glibc.strstr_lib.gs_probe  ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) (Z.lor nl 512) retval_4)) (PreH3 : (retval_3 ≠ (0 : Int))) (PreH4 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH5 : ((0 : Int) <= retval_3)) (PreH6 : (retval_3 < 256)) (PreH7 : (retval_2 ≠ (0 : Int))) (PreH8 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH9 : ((0 : Int) <= retval_2)) (PreH10 : (retval_2 < 256)) (PreH11 : (retval ≠ (0 : Int))) (PreH12 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH13 : ((0 : Int) <= retval)) (PreH14 : (retval < 256)) (PreH15 : (haystack = (base + ho))) (PreH16 : (needle = (base + no))) (PreH17 : (ne = needle)) (PreH18 : (hs = ((base + ho) + start))) (PreH19 : ((0 : Int) < base)) (PreH20 : ((base + length) <= UINT_MAX)) (PreH21 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH22 : ((0 : Int) < nl)) (PreH23 : ((0 : Int) <= start)) (PreH24 : (start < hl)) (PreH25 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH26 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
|--
  “ (hs = (base + (hs + ((-base) * sizeof(UCHAR))))) ” &&
  “ (ne = (base + no)) ” &&
  “ ((0 : Int) <= (hs + ((-base) * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) <= no) ” &&
  “ ((0 : Int) <= nl) ” &&
  “ (((hs + ((-base) * sizeof(UCHAR))) + nl) <= length) ” &&
  “ ((no + nl) <= length) ” &&
  “ (retval_4 >= nl) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_probe  ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) (Z.lor nl 512) retval_4) ” &&
  “ (retval_3 ≠ (0 : Int)) ” &&
  “ (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int)))) ” &&
  “ ((0 : Int) <= retval_3) ” &&
  “ (retval_3 < 256) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int)))) ” &&
  “ ((0 : Int) <= retval_2) ” &&
  “ (retval_2 < 256) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int)))) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < 256) ” &&
  “ (haystack = (base + ho)) ” &&
  “ (needle = (base + no)) ” &&
  “ (ne = needle) ” &&
  “ (hs = ((base + ho) + start)) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl) ” &&
  “ ((0 : Int) < nl) ” &&
  “ ((0 : Int) <= start) ” &&
  “ (start < hl) ” &&
  “ (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start) ”
  &&  (ucharArray.full base length bytes)

noncomputable def strstr_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  strstr_partial_solve_wit_11_pure (programVariables := programVariables) -> strstr_partial_solve_wit_11_aux (programVariables := programVariables)

noncomputable def strstr_partial_solve_wit_12_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : (nl > 256)) (PreH2 : (retval_5 ≠ (0 : Int))) (PreH3 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5)) (PreH4 : (retval_4 >= nl)) (PreH5 : ( SimpleC.stdlib.glibc.strstr_lib.gs_probe  ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) (Z.lor nl 512) retval_4)) (PreH6 : (retval_3 ≠ (0 : Int))) (PreH7 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH8 : ((0 : Int) <= retval_3)) (PreH9 : (retval_3 < 256)) (PreH10 : (retval_2 ≠ (0 : Int))) (PreH11 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH12 : ((0 : Int) <= retval_2)) (PreH13 : (retval_2 < 256)) (PreH14 : (retval ≠ (0 : Int))) (PreH15 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH16 : ((0 : Int) <= retval)) (PreH17 : (retval < 256)) (PreH18 : (haystack = (base + ho))) (PreH19 : (needle = (base + no))) (PreH20 : (ne = needle)) (PreH21 : (hs = ((base + ho) + start))) (PreH22 : ((0 : Int) < base)) (PreH23 : ((base + length) <= UINT_MAX)) (PreH24 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH25 : ((0 : Int) < nl)) (PreH26 : ((0 : Int) <= start)) (PreH27 : (start < hl)) (PreH28 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH29 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "hs_len" ) )) # UInt64 |-> (retval_4))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (nl))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ (retval_4 <= ((ho + hl) - (((base + ho) + start) + ((-base) * sizeof(UCHAR))))) ” &&
  “ ((signed_last_nbits (nl) (32)) <= retval_4) ” &&
  “ (256 < (signed_last_nbits (nl) (32))) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length (((base + ho) + start) + ((-base) * sizeof(UCHAR))) ((ho + hl) - (((base + ho) + start) + ((-base) * sizeof(UCHAR)))) no (signed_last_nbits (nl) (32))) ”
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : (nl <= 18446744073709551615)) (PreH2 : (retval_4 <= 18446744073709551615)) (PreH3 : (nl >= (0 : Int))) (PreH4 : (retval_4 >= (0 : Int))) (PreH5 : (nl > 256)) (PreH6 : (retval_5 ≠ (0 : Int))) (PreH7 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5)) (PreH8 : (retval_4 >= nl)) (PreH9 : ( SimpleC.stdlib.glibc.strstr_lib.gs_probe  ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) (Z.lor nl 512) retval_4)) (PreH10 : (retval_3 ≠ (0 : Int))) (PreH11 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH12 : ((0 : Int) <= retval_3)) (PreH13 : (retval_3 < 256)) (PreH14 : (retval_2 ≠ (0 : Int))) (PreH15 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH16 : ((0 : Int) <= retval_2)) (PreH17 : (retval_2 < 256)) (PreH18 : (retval ≠ (0 : Int))) (PreH19 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH20 : ((0 : Int) <= retval)) (PreH21 : (retval < 256)) (PreH22 : (haystack = (base + ho))) (PreH23 : (needle = (base + no))) (PreH24 : (ne = needle)) (PreH25 : (hs = ((base + ho) + start))) (PreH26 : ((0 : Int) < base)) (PreH27 : ((base + length) <= UINT_MAX)) (PreH28 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH29 : ((0 : Int) < nl)) (PreH30 : ((0 : Int) <= start)) (PreH31 : (start < hl)) (PreH32 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH33 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "hs_len" ) )) # UInt64 |-> (retval_4))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (nl))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length (((base + ho) + start) + ((-base) * sizeof(UCHAR))) ((ho + hl) - (((base + ho) + start) + ((-base) * sizeof(UCHAR)))) no (signed_last_nbits (nl) (32))) ” &&
  “ (256 < (signed_last_nbits (nl) (32))) ” &&
  “ ((signed_last_nbits (nl) (32)) <= retval_4) ” &&
  “ (retval_4 <= ((ho + hl) - (((base + ho) + start) + ((-base) * sizeof(UCHAR))))) ”
)

noncomputable def strstr_partial_solve_wit_12_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : (nl <= 18446744073709551615)) (PreH2 : (retval_4 <= 18446744073709551615)) (PreH3 : (nl >= (0 : Int))) (PreH4 : (retval_4 >= (0 : Int))) (PreH5 : (nl > 256)) (PreH6 : (retval_5 ≠ (0 : Int))) (PreH7 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5)) (PreH8 : (retval_4 >= nl)) (PreH9 : ( SimpleC.stdlib.glibc.strstr_lib.gs_probe  ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) (Z.lor nl 512) retval_4)) (PreH10 : (retval_3 ≠ (0 : Int))) (PreH11 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH12 : ((0 : Int) <= retval_3)) (PreH13 : (retval_3 < 256)) (PreH14 : (retval_2 ≠ (0 : Int))) (PreH15 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH16 : ((0 : Int) <= retval_2)) (PreH17 : (retval_2 < 256)) (PreH18 : (retval ≠ (0 : Int))) (PreH19 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH20 : ((0 : Int) <= retval)) (PreH21 : (retval < 256)) (PreH22 : (haystack = (base + ho))) (PreH23 : (needle = (base + no))) (PreH24 : (ne = needle)) (PreH25 : (hs = ((base + ho) + start))) (PreH26 : ((0 : Int) < base)) (PreH27 : ((base + length) <= UINT_MAX)) (PreH28 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH29 : ((0 : Int) < nl)) (PreH30 : ((0 : Int) <= start)) (PreH31 : (start < hl)) (PreH32 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH33 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "hs_len" ) )) # UInt64 |-> (retval_4))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (nl))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length (((base + ho) + start) + ((-base) * sizeof(UCHAR))) ((ho + hl) - (((base + ho) + start) + ((-base) * sizeof(UCHAR)))) no (signed_last_nbits (nl) (32))) ”

noncomputable def strstr_partial_solve_wit_12_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : (nl <= 18446744073709551615)) (PreH2 : (retval_4 <= 18446744073709551615)) (PreH3 : (nl >= (0 : Int))) (PreH4 : (retval_4 >= (0 : Int))) (PreH5 : (nl > 256)) (PreH6 : (retval_5 ≠ (0 : Int))) (PreH7 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5)) (PreH8 : (retval_4 >= nl)) (PreH9 : ( SimpleC.stdlib.glibc.strstr_lib.gs_probe  ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) (Z.lor nl 512) retval_4)) (PreH10 : (retval_3 ≠ (0 : Int))) (PreH11 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH12 : ((0 : Int) <= retval_3)) (PreH13 : (retval_3 < 256)) (PreH14 : (retval_2 ≠ (0 : Int))) (PreH15 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH16 : ((0 : Int) <= retval_2)) (PreH17 : (retval_2 < 256)) (PreH18 : (retval ≠ (0 : Int))) (PreH19 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH20 : ((0 : Int) <= retval)) (PreH21 : (retval < 256)) (PreH22 : (haystack = (base + ho))) (PreH23 : (needle = (base + no))) (PreH24 : (ne = needle)) (PreH25 : (hs = ((base + ho) + start))) (PreH26 : ((0 : Int) < base)) (PreH27 : ((base + length) <= UINT_MAX)) (PreH28 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH29 : ((0 : Int) < nl)) (PreH30 : ((0 : Int) <= start)) (PreH31 : (start < hl)) (PreH32 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH33 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "hs_len" ) )) # UInt64 |-> (retval_4))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (nl))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ (256 < (signed_last_nbits (nl) (32))) ”

noncomputable def strstr_partial_solve_wit_12_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : (nl <= 18446744073709551615)) (PreH2 : (retval_4 <= 18446744073709551615)) (PreH3 : (nl >= (0 : Int))) (PreH4 : (retval_4 >= (0 : Int))) (PreH5 : (nl > 256)) (PreH6 : (retval_5 ≠ (0 : Int))) (PreH7 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5)) (PreH8 : (retval_4 >= nl)) (PreH9 : ( SimpleC.stdlib.glibc.strstr_lib.gs_probe  ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) (Z.lor nl 512) retval_4)) (PreH10 : (retval_3 ≠ (0 : Int))) (PreH11 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH12 : ((0 : Int) <= retval_3)) (PreH13 : (retval_3 < 256)) (PreH14 : (retval_2 ≠ (0 : Int))) (PreH15 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH16 : ((0 : Int) <= retval_2)) (PreH17 : (retval_2 < 256)) (PreH18 : (retval ≠ (0 : Int))) (PreH19 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH20 : ((0 : Int) <= retval)) (PreH21 : (retval < 256)) (PreH22 : (haystack = (base + ho))) (PreH23 : (needle = (base + no))) (PreH24 : (ne = needle)) (PreH25 : (hs = ((base + ho) + start))) (PreH26 : ((0 : Int) < base)) (PreH27 : ((base + length) <= UINT_MAX)) (PreH28 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH29 : ((0 : Int) < nl)) (PreH30 : ((0 : Int) <= start)) (PreH31 : (start < hl)) (PreH32 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH33 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "hs_len" ) )) # UInt64 |-> (retval_4))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (nl))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ ((signed_last_nbits (nl) (32)) <= retval_4) ”

noncomputable def strstr_partial_solve_wit_12_pure_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : (nl <= 18446744073709551615)) (PreH2 : (retval_4 <= 18446744073709551615)) (PreH3 : (nl >= (0 : Int))) (PreH4 : (retval_4 >= (0 : Int))) (PreH5 : (nl > 256)) (PreH6 : (retval_5 ≠ (0 : Int))) (PreH7 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5)) (PreH8 : (retval_4 >= nl)) (PreH9 : ( SimpleC.stdlib.glibc.strstr_lib.gs_probe  ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) (Z.lor nl 512) retval_4)) (PreH10 : (retval_3 ≠ (0 : Int))) (PreH11 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH12 : ((0 : Int) <= retval_3)) (PreH13 : (retval_3 < 256)) (PreH14 : (retval_2 ≠ (0 : Int))) (PreH15 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH16 : ((0 : Int) <= retval_2)) (PreH17 : (retval_2 < 256)) (PreH18 : (retval ≠ (0 : Int))) (PreH19 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH20 : ((0 : Int) <= retval)) (PreH21 : (retval < 256)) (PreH22 : (haystack = (base + ho))) (PreH23 : (needle = (base + no))) (PreH24 : (ne = needle)) (PreH25 : (hs = ((base + ho) + start))) (PreH26 : ((0 : Int) < base)) (PreH27 : ((base + length) <= UINT_MAX)) (PreH28 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH29 : ((0 : Int) < nl)) (PreH30 : ((0 : Int) <= start)) (PreH31 : (start < hl)) (PreH32 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH33 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "hs_len" ) )) # UInt64 |-> (retval_4))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (nl))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ (retval_4 <= ((ho + hl) - (((base + ho) + start) + ((-base) * sizeof(UCHAR))))) ”

noncomputable def strstr_partial_solve_wit_12_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : (nl > 256)) (PreH2 : (retval_5 ≠ (0 : Int))) (PreH3 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5)) (PreH4 : (retval_4 >= nl)) (PreH5 : ( SimpleC.stdlib.glibc.strstr_lib.gs_probe  ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) (Z.lor nl 512) retval_4)) (PreH6 : (retval_3 ≠ (0 : Int))) (PreH7 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH8 : ((0 : Int) <= retval_3)) (PreH9 : (retval_3 < 256)) (PreH10 : (retval_2 ≠ (0 : Int))) (PreH11 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH12 : ((0 : Int) <= retval_2)) (PreH13 : (retval_2 < 256)) (PreH14 : (retval ≠ (0 : Int))) (PreH15 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH16 : ((0 : Int) <= retval)) (PreH17 : (retval < 256)) (PreH18 : (haystack = (base + ho))) (PreH19 : (needle = (base + no))) (PreH20 : (ne = needle)) (PreH21 : (hs = ((base + ho) + start))) (PreH22 : ((0 : Int) < base)) (PreH23 : ((base + length) <= UINT_MAX)) (PreH24 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH25 : ((0 : Int) < nl)) (PreH26 : ((0 : Int) <= start)) (PreH27 : (start < hl)) (PreH28 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH29 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
|--
  “ (hs = (base + (hs + ((-base) * sizeof(UCHAR))))) ” &&
  “ (ne = (base + no)) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length (hs + ((-base) * sizeof(UCHAR))) ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) no (signed_last_nbits (nl) (32))) ” &&
  “ (256 < (signed_last_nbits (nl) (32))) ” &&
  “ ((signed_last_nbits (nl) (32)) <= retval_4) ” &&
  “ (retval_4 <= ((ho + hl) - (hs + ((-base) * sizeof(UCHAR))))) ” &&
  “ (nl > 256) ” &&
  “ (retval_5 ≠ (0 : Int)) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5) ” &&
  “ (retval_4 >= nl) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_probe  ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) (Z.lor nl 512) retval_4) ” &&
  “ (retval_3 ≠ (0 : Int)) ” &&
  “ (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int)))) ” &&
  “ ((0 : Int) <= retval_3) ” &&
  “ (retval_3 < 256) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int)))) ” &&
  “ ((0 : Int) <= retval_2) ” &&
  “ (retval_2 < 256) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int)))) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < 256) ” &&
  “ (haystack = (base + ho)) ” &&
  “ (needle = (base + no)) ” &&
  “ (ne = needle) ” &&
  “ (hs = ((base + ho) + start)) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl) ” &&
  “ ((0 : Int) < nl) ” &&
  “ ((0 : Int) <= start) ” &&
  “ (start < hl) ” &&
  “ (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start) ”
  &&  (ucharArray.full base length bytes)

noncomputable def strstr_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  strstr_partial_solve_wit_12_pure (programVariables := programVariables) -> strstr_partial_solve_wit_12_aux (programVariables := programVariables)

noncomputable def strstr_partial_solve_wit_13_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : (nl <= 256)) (PreH2 : (retval_5 ≠ (0 : Int))) (PreH3 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5)) (PreH4 : (retval_4 >= nl)) (PreH5 : ( SimpleC.stdlib.glibc.strstr_lib.gs_probe  ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) (Z.lor nl 512) retval_4)) (PreH6 : (retval_3 ≠ (0 : Int))) (PreH7 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH8 : ((0 : Int) <= retval_3)) (PreH9 : (retval_3 < 256)) (PreH10 : (retval_2 ≠ (0 : Int))) (PreH11 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH12 : ((0 : Int) <= retval_2)) (PreH13 : (retval_2 < 256)) (PreH14 : (retval ≠ (0 : Int))) (PreH15 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH16 : ((0 : Int) <= retval)) (PreH17 : (retval < 256)) (PreH18 : (haystack = (base + ho))) (PreH19 : (needle = (base + no))) (PreH20 : (ne = needle)) (PreH21 : (hs = ((base + ho) + start))) (PreH22 : ((0 : Int) < base)) (PreH23 : ((base + length) <= UINT_MAX)) (PreH24 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH25 : ((0 : Int) < nl)) (PreH26 : ((0 : Int) <= start)) (PreH27 : (start < hl)) (PreH28 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH29 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "hs_len" ) )) # UInt64 |-> (retval_4))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (nl))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length (((base + ho) + start) + ((-base) * sizeof(UCHAR))) ((ho + hl) - (((base + ho) + start) + ((-base) * sizeof(UCHAR)))) no nl) ” &&
  “ (length <= INT_MAX) ” &&
  “ ((no + nl) <= length) ” &&
  “ (((((base + ho) + start) + ((-base) * sizeof(UCHAR))) + ((ho + hl) - (((base + ho) + start) + ((-base) * sizeof(UCHAR))))) < length) ” &&
  “ (3 <= nl) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes (((base + ho) + start) + ((-base) * sizeof(UCHAR))) ((ho + hl) - (((base + ho) + start) + ((-base) * sizeof(UCHAR))))) ” &&
  “ (retval_4 <= ((ho + hl) - (((base + ho) + start) + ((-base) * sizeof(UCHAR))))) ” &&
  “ ((0 : Int) <= no) ” &&
  “ ((0 : Int) <= (((base + ho) + start) + ((-base) * sizeof(UCHAR)))) ”
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : (nl <= 18446744073709551615)) (PreH2 : (retval_4 <= 18446744073709551615)) (PreH3 : (nl >= (0 : Int))) (PreH4 : (retval_4 >= (0 : Int))) (PreH5 : (nl <= 256)) (PreH6 : (retval_5 ≠ (0 : Int))) (PreH7 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5)) (PreH8 : (retval_4 >= nl)) (PreH9 : ( SimpleC.stdlib.glibc.strstr_lib.gs_probe  ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) (Z.lor nl 512) retval_4)) (PreH10 : (retval_3 ≠ (0 : Int))) (PreH11 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH12 : ((0 : Int) <= retval_3)) (PreH13 : (retval_3 < 256)) (PreH14 : (retval_2 ≠ (0 : Int))) (PreH15 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH16 : ((0 : Int) <= retval_2)) (PreH17 : (retval_2 < 256)) (PreH18 : (retval ≠ (0 : Int))) (PreH19 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH20 : ((0 : Int) <= retval)) (PreH21 : (retval < 256)) (PreH22 : (haystack = (base + ho))) (PreH23 : (needle = (base + no))) (PreH24 : (ne = needle)) (PreH25 : (hs = ((base + ho) + start))) (PreH26 : ((0 : Int) < base)) (PreH27 : ((base + length) <= UINT_MAX)) (PreH28 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH29 : ((0 : Int) < nl)) (PreH30 : ((0 : Int) <= start)) (PreH31 : (start < hl)) (PreH32 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH33 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "hs_len" ) )) # UInt64 |-> (retval_4))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (nl))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ ((0 : Int) <= (((base + ho) + start) + ((-base) * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) <= no) ” &&
  “ (retval_4 <= ((ho + hl) - (((base + ho) + start) + ((-base) * sizeof(UCHAR))))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes (((base + ho) + start) + ((-base) * sizeof(UCHAR))) ((ho + hl) - (((base + ho) + start) + ((-base) * sizeof(UCHAR))))) ” &&
  “ (3 <= nl) ” &&
  “ (((((base + ho) + start) + ((-base) * sizeof(UCHAR))) + ((ho + hl) - (((base + ho) + start) + ((-base) * sizeof(UCHAR))))) < length) ” &&
  “ ((no + nl) <= length) ” &&
  “ (length <= INT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length (((base + ho) + start) + ((-base) * sizeof(UCHAR))) ((ho + hl) - (((base + ho) + start) + ((-base) * sizeof(UCHAR)))) no nl) ”
)

noncomputable def strstr_partial_solve_wit_13_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : (nl <= 18446744073709551615)) (PreH2 : (retval_4 <= 18446744073709551615)) (PreH3 : (nl >= (0 : Int))) (PreH4 : (retval_4 >= (0 : Int))) (PreH5 : (nl <= 256)) (PreH6 : (retval_5 ≠ (0 : Int))) (PreH7 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5)) (PreH8 : (retval_4 >= nl)) (PreH9 : ( SimpleC.stdlib.glibc.strstr_lib.gs_probe  ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) (Z.lor nl 512) retval_4)) (PreH10 : (retval_3 ≠ (0 : Int))) (PreH11 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH12 : ((0 : Int) <= retval_3)) (PreH13 : (retval_3 < 256)) (PreH14 : (retval_2 ≠ (0 : Int))) (PreH15 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH16 : ((0 : Int) <= retval_2)) (PreH17 : (retval_2 < 256)) (PreH18 : (retval ≠ (0 : Int))) (PreH19 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH20 : ((0 : Int) <= retval)) (PreH21 : (retval < 256)) (PreH22 : (haystack = (base + ho))) (PreH23 : (needle = (base + no))) (PreH24 : (ne = needle)) (PreH25 : (hs = ((base + ho) + start))) (PreH26 : ((0 : Int) < base)) (PreH27 : ((base + length) <= UINT_MAX)) (PreH28 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH29 : ((0 : Int) < nl)) (PreH30 : ((0 : Int) <= start)) (PreH31 : (start < hl)) (PreH32 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH33 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "hs_len" ) )) # UInt64 |-> (retval_4))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (nl))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ ((0 : Int) <= (((base + ho) + start) + ((-base) * sizeof(UCHAR)))) ”

noncomputable def strstr_partial_solve_wit_13_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : (nl <= 18446744073709551615)) (PreH2 : (retval_4 <= 18446744073709551615)) (PreH3 : (nl >= (0 : Int))) (PreH4 : (retval_4 >= (0 : Int))) (PreH5 : (nl <= 256)) (PreH6 : (retval_5 ≠ (0 : Int))) (PreH7 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5)) (PreH8 : (retval_4 >= nl)) (PreH9 : ( SimpleC.stdlib.glibc.strstr_lib.gs_probe  ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) (Z.lor nl 512) retval_4)) (PreH10 : (retval_3 ≠ (0 : Int))) (PreH11 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH12 : ((0 : Int) <= retval_3)) (PreH13 : (retval_3 < 256)) (PreH14 : (retval_2 ≠ (0 : Int))) (PreH15 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH16 : ((0 : Int) <= retval_2)) (PreH17 : (retval_2 < 256)) (PreH18 : (retval ≠ (0 : Int))) (PreH19 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH20 : ((0 : Int) <= retval)) (PreH21 : (retval < 256)) (PreH22 : (haystack = (base + ho))) (PreH23 : (needle = (base + no))) (PreH24 : (ne = needle)) (PreH25 : (hs = ((base + ho) + start))) (PreH26 : ((0 : Int) < base)) (PreH27 : ((base + length) <= UINT_MAX)) (PreH28 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH29 : ((0 : Int) < nl)) (PreH30 : ((0 : Int) <= start)) (PreH31 : (start < hl)) (PreH32 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH33 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "hs_len" ) )) # UInt64 |-> (retval_4))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (nl))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ ((0 : Int) <= no) ”

noncomputable def strstr_partial_solve_wit_13_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : (nl <= 18446744073709551615)) (PreH2 : (retval_4 <= 18446744073709551615)) (PreH3 : (nl >= (0 : Int))) (PreH4 : (retval_4 >= (0 : Int))) (PreH5 : (nl <= 256)) (PreH6 : (retval_5 ≠ (0 : Int))) (PreH7 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5)) (PreH8 : (retval_4 >= nl)) (PreH9 : ( SimpleC.stdlib.glibc.strstr_lib.gs_probe  ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) (Z.lor nl 512) retval_4)) (PreH10 : (retval_3 ≠ (0 : Int))) (PreH11 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH12 : ((0 : Int) <= retval_3)) (PreH13 : (retval_3 < 256)) (PreH14 : (retval_2 ≠ (0 : Int))) (PreH15 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH16 : ((0 : Int) <= retval_2)) (PreH17 : (retval_2 < 256)) (PreH18 : (retval ≠ (0 : Int))) (PreH19 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH20 : ((0 : Int) <= retval)) (PreH21 : (retval < 256)) (PreH22 : (haystack = (base + ho))) (PreH23 : (needle = (base + no))) (PreH24 : (ne = needle)) (PreH25 : (hs = ((base + ho) + start))) (PreH26 : ((0 : Int) < base)) (PreH27 : ((base + length) <= UINT_MAX)) (PreH28 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH29 : ((0 : Int) < nl)) (PreH30 : ((0 : Int) <= start)) (PreH31 : (start < hl)) (PreH32 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH33 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "hs_len" ) )) # UInt64 |-> (retval_4))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (nl))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ (retval_4 <= ((ho + hl) - (((base + ho) + start) + ((-base) * sizeof(UCHAR))))) ”

noncomputable def strstr_partial_solve_wit_13_pure_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : (nl <= 18446744073709551615)) (PreH2 : (retval_4 <= 18446744073709551615)) (PreH3 : (nl >= (0 : Int))) (PreH4 : (retval_4 >= (0 : Int))) (PreH5 : (nl <= 256)) (PreH6 : (retval_5 ≠ (0 : Int))) (PreH7 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5)) (PreH8 : (retval_4 >= nl)) (PreH9 : ( SimpleC.stdlib.glibc.strstr_lib.gs_probe  ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) (Z.lor nl 512) retval_4)) (PreH10 : (retval_3 ≠ (0 : Int))) (PreH11 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH12 : ((0 : Int) <= retval_3)) (PreH13 : (retval_3 < 256)) (PreH14 : (retval_2 ≠ (0 : Int))) (PreH15 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH16 : ((0 : Int) <= retval_2)) (PreH17 : (retval_2 < 256)) (PreH18 : (retval ≠ (0 : Int))) (PreH19 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH20 : ((0 : Int) <= retval)) (PreH21 : (retval < 256)) (PreH22 : (haystack = (base + ho))) (PreH23 : (needle = (base + no))) (PreH24 : (ne = needle)) (PreH25 : (hs = ((base + ho) + start))) (PreH26 : ((0 : Int) < base)) (PreH27 : ((base + length) <= UINT_MAX)) (PreH28 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH29 : ((0 : Int) < nl)) (PreH30 : ((0 : Int) <= start)) (PreH31 : (start < hl)) (PreH32 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH33 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "hs_len" ) )) # UInt64 |-> (retval_4))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (nl))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes (((base + ho) + start) + ((-base) * sizeof(UCHAR))) ((ho + hl) - (((base + ho) + start) + ((-base) * sizeof(UCHAR))))) ”

noncomputable def strstr_partial_solve_wit_13_pure_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : (nl <= 18446744073709551615)) (PreH2 : (retval_4 <= 18446744073709551615)) (PreH3 : (nl >= (0 : Int))) (PreH4 : (retval_4 >= (0 : Int))) (PreH5 : (nl <= 256)) (PreH6 : (retval_5 ≠ (0 : Int))) (PreH7 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5)) (PreH8 : (retval_4 >= nl)) (PreH9 : ( SimpleC.stdlib.glibc.strstr_lib.gs_probe  ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) (Z.lor nl 512) retval_4)) (PreH10 : (retval_3 ≠ (0 : Int))) (PreH11 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH12 : ((0 : Int) <= retval_3)) (PreH13 : (retval_3 < 256)) (PreH14 : (retval_2 ≠ (0 : Int))) (PreH15 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH16 : ((0 : Int) <= retval_2)) (PreH17 : (retval_2 < 256)) (PreH18 : (retval ≠ (0 : Int))) (PreH19 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH20 : ((0 : Int) <= retval)) (PreH21 : (retval < 256)) (PreH22 : (haystack = (base + ho))) (PreH23 : (needle = (base + no))) (PreH24 : (ne = needle)) (PreH25 : (hs = ((base + ho) + start))) (PreH26 : ((0 : Int) < base)) (PreH27 : ((base + length) <= UINT_MAX)) (PreH28 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH29 : ((0 : Int) < nl)) (PreH30 : ((0 : Int) <= start)) (PreH31 : (start < hl)) (PreH32 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH33 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "hs_len" ) )) # UInt64 |-> (retval_4))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (nl))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ (3 <= nl) ”

noncomputable def strstr_partial_solve_wit_13_pure_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : (nl <= 18446744073709551615)) (PreH2 : (retval_4 <= 18446744073709551615)) (PreH3 : (nl >= (0 : Int))) (PreH4 : (retval_4 >= (0 : Int))) (PreH5 : (nl <= 256)) (PreH6 : (retval_5 ≠ (0 : Int))) (PreH7 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5)) (PreH8 : (retval_4 >= nl)) (PreH9 : ( SimpleC.stdlib.glibc.strstr_lib.gs_probe  ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) (Z.lor nl 512) retval_4)) (PreH10 : (retval_3 ≠ (0 : Int))) (PreH11 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH12 : ((0 : Int) <= retval_3)) (PreH13 : (retval_3 < 256)) (PreH14 : (retval_2 ≠ (0 : Int))) (PreH15 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH16 : ((0 : Int) <= retval_2)) (PreH17 : (retval_2 < 256)) (PreH18 : (retval ≠ (0 : Int))) (PreH19 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH20 : ((0 : Int) <= retval)) (PreH21 : (retval < 256)) (PreH22 : (haystack = (base + ho))) (PreH23 : (needle = (base + no))) (PreH24 : (ne = needle)) (PreH25 : (hs = ((base + ho) + start))) (PreH26 : ((0 : Int) < base)) (PreH27 : ((base + length) <= UINT_MAX)) (PreH28 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH29 : ((0 : Int) < nl)) (PreH30 : ((0 : Int) <= start)) (PreH31 : (start < hl)) (PreH32 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH33 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "hs_len" ) )) # UInt64 |-> (retval_4))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (nl))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ (((((base + ho) + start) + ((-base) * sizeof(UCHAR))) + ((ho + hl) - (((base + ho) + start) + ((-base) * sizeof(UCHAR))))) < length) ”

noncomputable def strstr_partial_solve_wit_13_pure_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : (nl <= 18446744073709551615)) (PreH2 : (retval_4 <= 18446744073709551615)) (PreH3 : (nl >= (0 : Int))) (PreH4 : (retval_4 >= (0 : Int))) (PreH5 : (nl <= 256)) (PreH6 : (retval_5 ≠ (0 : Int))) (PreH7 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5)) (PreH8 : (retval_4 >= nl)) (PreH9 : ( SimpleC.stdlib.glibc.strstr_lib.gs_probe  ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) (Z.lor nl 512) retval_4)) (PreH10 : (retval_3 ≠ (0 : Int))) (PreH11 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH12 : ((0 : Int) <= retval_3)) (PreH13 : (retval_3 < 256)) (PreH14 : (retval_2 ≠ (0 : Int))) (PreH15 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH16 : ((0 : Int) <= retval_2)) (PreH17 : (retval_2 < 256)) (PreH18 : (retval ≠ (0 : Int))) (PreH19 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH20 : ((0 : Int) <= retval)) (PreH21 : (retval < 256)) (PreH22 : (haystack = (base + ho))) (PreH23 : (needle = (base + no))) (PreH24 : (ne = needle)) (PreH25 : (hs = ((base + ho) + start))) (PreH26 : ((0 : Int) < base)) (PreH27 : ((base + length) <= UINT_MAX)) (PreH28 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH29 : ((0 : Int) < nl)) (PreH30 : ((0 : Int) <= start)) (PreH31 : (start < hl)) (PreH32 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH33 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "hs_len" ) )) # UInt64 |-> (retval_4))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (nl))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ ((no + nl) <= length) ”

noncomputable def strstr_partial_solve_wit_13_pure_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : (nl <= 18446744073709551615)) (PreH2 : (retval_4 <= 18446744073709551615)) (PreH3 : (nl >= (0 : Int))) (PreH4 : (retval_4 >= (0 : Int))) (PreH5 : (nl <= 256)) (PreH6 : (retval_5 ≠ (0 : Int))) (PreH7 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5)) (PreH8 : (retval_4 >= nl)) (PreH9 : ( SimpleC.stdlib.glibc.strstr_lib.gs_probe  ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) (Z.lor nl 512) retval_4)) (PreH10 : (retval_3 ≠ (0 : Int))) (PreH11 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH12 : ((0 : Int) <= retval_3)) (PreH13 : (retval_3 < 256)) (PreH14 : (retval_2 ≠ (0 : Int))) (PreH15 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH16 : ((0 : Int) <= retval_2)) (PreH17 : (retval_2 < 256)) (PreH18 : (retval ≠ (0 : Int))) (PreH19 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH20 : ((0 : Int) <= retval)) (PreH21 : (retval < 256)) (PreH22 : (haystack = (base + ho))) (PreH23 : (needle = (base + no))) (PreH24 : (ne = needle)) (PreH25 : (hs = ((base + ho) + start))) (PreH26 : ((0 : Int) < base)) (PreH27 : ((base + length) <= UINT_MAX)) (PreH28 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH29 : ((0 : Int) < nl)) (PreH30 : ((0 : Int) <= start)) (PreH31 : (start < hl)) (PreH32 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH33 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "hs_len" ) )) # UInt64 |-> (retval_4))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (nl))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ (length <= INT_MAX) ”

noncomputable def strstr_partial_solve_wit_13_pure_split_goal_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : (nl <= 18446744073709551615)) (PreH2 : (retval_4 <= 18446744073709551615)) (PreH3 : (nl >= (0 : Int))) (PreH4 : (retval_4 >= (0 : Int))) (PreH5 : (nl <= 256)) (PreH6 : (retval_5 ≠ (0 : Int))) (PreH7 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5)) (PreH8 : (retval_4 >= nl)) (PreH9 : ( SimpleC.stdlib.glibc.strstr_lib.gs_probe  ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) (Z.lor nl 512) retval_4)) (PreH10 : (retval_3 ≠ (0 : Int))) (PreH11 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH12 : ((0 : Int) <= retval_3)) (PreH13 : (retval_3 < 256)) (PreH14 : (retval_2 ≠ (0 : Int))) (PreH15 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH16 : ((0 : Int) <= retval_2)) (PreH17 : (retval_2 < 256)) (PreH18 : (retval ≠ (0 : Int))) (PreH19 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH20 : ((0 : Int) <= retval)) (PreH21 : (retval < 256)) (PreH22 : (haystack = (base + ho))) (PreH23 : (needle = (base + no))) (PreH24 : (ne = needle)) (PreH25 : (hs = ((base + ho) + start))) (PreH26 : ((0 : Int) < base)) (PreH27 : ((base + length) <= UINT_MAX)) (PreH28 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH29 : ((0 : Int) < nl)) (PreH30 : ((0 : Int) <= start)) (PreH31 : (start < hl)) (PreH32 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH33 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "hs_len" ) )) # UInt64 |-> (retval_4))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (nl))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
|--
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length (((base + ho) + start) + ((-base) * sizeof(UCHAR))) ((ho + hl) - (((base + ho) + start) + ((-base) * sizeof(UCHAR)))) no nl) ”

noncomputable def strstr_partial_solve_wit_13_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (start : Int) (haystack : Int) (needle : Int) (ne : Int) (hs : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : (nl <= 256)) (PreH2 : (retval_5 ≠ (0 : Int))) (PreH3 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5)) (PreH4 : (retval_4 >= nl)) (PreH5 : ( SimpleC.stdlib.glibc.strstr_lib.gs_probe  ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) (Z.lor nl 512) retval_4)) (PreH6 : (retval_3 ≠ (0 : Int))) (PreH7 : (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int))))) (PreH8 : ((0 : Int) <= retval_3)) (PreH9 : (retval_3 < 256)) (PreH10 : (retval_2 ≠ (0 : Int))) (PreH11 : (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int))))) (PreH12 : ((0 : Int) <= retval_2)) (PreH13 : (retval_2 < 256)) (PreH14 : (retval ≠ (0 : Int))) (PreH15 : (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int))))) (PreH16 : ((0 : Int) <= retval)) (PreH17 : (retval < 256)) (PreH18 : (haystack = (base + ho))) (PreH19 : (needle = (base + no))) (PreH20 : (ne = needle)) (PreH21 : (hs = ((base + ho) + start))) (PreH22 : ((0 : Int) < base)) (PreH23 : ((base + length) <= UINT_MAX)) (PreH24 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH25 : ((0 : Int) < nl)) (PreH26 : ((0 : Int) <= start)) (PreH27 : (start < hl)) (PreH28 : (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int))))) (PreH29 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start)) ,
  (ucharArray.full base length bytes)
|--
  “ (hs = (base + ((hs + ((-base) * sizeof(UCHAR))) * sizeof(UCHAR)))) ” &&
  “ (ne = (base + (no * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ((0 : Int) <= (hs + ((-base) * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) <= no) ” &&
  “ (nl <= retval_4) ” &&
  “ (retval_4 <= ((ho + hl) - (hs + ((-base) * sizeof(UCHAR))))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes (hs + ((-base) * sizeof(UCHAR))) ((ho + hl) - (hs + ((-base) * sizeof(UCHAR))))) ” &&
  “ (3 <= nl) ” &&
  “ (nl <= 256) ” &&
  “ (((hs + ((-base) * sizeof(UCHAR))) + ((ho + hl) - (hs + ((-base) * sizeof(UCHAR))))) < length) ” &&
  “ ((no + nl) <= length) ” &&
  “ (length <= INT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length (hs + ((-base) * sizeof(UCHAR))) ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) no nl) ” &&
  “ (nl <= 256) ” &&
  “ (retval_5 ≠ (0 : Int)) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5) ” &&
  “ (retval_4 >= nl) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_probe  ((ho + hl) - (hs + ((-base) * sizeof(UCHAR)))) (Z.lor nl 512) retval_4) ” &&
  “ (retval_3 ≠ (0 : Int)) ” &&
  “ (retval_3 = ((@Znth Int) ((no + 3)) (bytes) ((0 : Int)))) ” &&
  “ ((0 : Int) <= retval_3) ” &&
  “ (retval_3 < 256) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (retval_2 = ((@Znth Int) ((no + 2)) (bytes) ((0 : Int)))) ” &&
  “ ((0 : Int) <= retval_2) ” &&
  “ (retval_2 < 256) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval = ((@Znth Int) ((no + 1)) (bytes) ((0 : Int)))) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < 256) ” &&
  “ (haystack = (base + ho)) ” &&
  “ (needle = (base + no)) ” &&
  “ (ne = needle) ” &&
  “ (hs = ((base + ho) + start)) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl) ” &&
  “ ((0 : Int) < nl) ” &&
  “ ((0 : Int) <= start) ” &&
  “ (start < hl) ” &&
  “ (((@Znth Int) ((ho + start)) (bytes) ((0 : Int))) = ((@Znth Int) (no) (bytes) ((0 : Int)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes ho hl no nl start) ”
  &&  (ucharArray.full base length bytes)

noncomputable def strstr_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  strstr_partial_solve_wit_13_pure (programVariables := programVariables) -> strstr_partial_solve_wit_13_aux (programVariables := programVariables)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_gs_read_safety_wit_1 : gs_read_safety_wit_1 (programVariables := programVariables)
  proof_of_gs_read_partial_solve_wit_1 : gs_read_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_strstr2_safety_wit_2 : strstr2_safety_wit_2 (programVariables := programVariables)
  proof_of_strstr2_safety_wit_3 : strstr2_safety_wit_3 (programVariables := programVariables)
  proof_of_strstr2_safety_wit_4 : strstr2_safety_wit_4 (programVariables := programVariables)
  proof_of_strstr2_safety_wit_5 : strstr2_safety_wit_5 (programVariables := programVariables)
  proof_of_strstr2_safety_wit_6 : strstr2_safety_wit_6 (programVariables := programVariables)
  proof_of_strstr2_safety_wit_7 : strstr2_safety_wit_7 (programVariables := programVariables)
  proof_of_strstr2_safety_wit_8 : strstr2_safety_wit_8 (programVariables := programVariables)
  proof_of_strstr2_safety_wit_9 : strstr2_safety_wit_9 (programVariables := programVariables)
  proof_of_strstr2_safety_wit_10 : strstr2_safety_wit_10 (programVariables := programVariables)
  proof_of_strstr2_safety_wit_11 : strstr2_safety_wit_11 (programVariables := programVariables)
  proof_of_strstr2_safety_wit_12 : strstr2_safety_wit_12 (programVariables := programVariables)
  proof_of_strstr2_partial_solve_wit_1 : strstr2_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_strstr2_partial_solve_wit_2 : strstr2_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_strstr2_partial_solve_wit_3 : strstr2_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_strstr2_partial_solve_wit_4 : strstr2_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_strstr3_safety_wit_3 : strstr3_safety_wit_3 (programVariables := programVariables)
  proof_of_strstr3_safety_wit_4 : strstr3_safety_wit_4 (programVariables := programVariables)
  proof_of_strstr3_safety_wit_5 : strstr3_safety_wit_5 (programVariables := programVariables)
  proof_of_strstr3_safety_wit_6 : strstr3_safety_wit_6 (programVariables := programVariables)
  proof_of_strstr3_safety_wit_7 : strstr3_safety_wit_7 (programVariables := programVariables)
  proof_of_strstr3_safety_wit_8 : strstr3_safety_wit_8 (programVariables := programVariables)
  proof_of_strstr3_safety_wit_9 : strstr3_safety_wit_9 (programVariables := programVariables)
  proof_of_strstr3_safety_wit_10 : strstr3_safety_wit_10 (programVariables := programVariables)
  proof_of_strstr3_safety_wit_11 : strstr3_safety_wit_11 (programVariables := programVariables)
  proof_of_strstr3_safety_wit_12 : strstr3_safety_wit_12 (programVariables := programVariables)
  proof_of_strstr3_safety_wit_13 : strstr3_safety_wit_13 (programVariables := programVariables)
  proof_of_strstr3_safety_wit_14 : strstr3_safety_wit_14 (programVariables := programVariables)
  proof_of_strstr3_safety_wit_15 : strstr3_safety_wit_15 (programVariables := programVariables)
  proof_of_strstr3_safety_wit_16 : strstr3_safety_wit_16 (programVariables := programVariables)
  proof_of_strstr3_safety_wit_17 : strstr3_safety_wit_17 (programVariables := programVariables)
  proof_of_strstr3_partial_solve_wit_1 : strstr3_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_strstr3_partial_solve_wit_2 : strstr3_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_strstr3_partial_solve_wit_3 : strstr3_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_strstr3_partial_solve_wit_4 : strstr3_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_strstr3_partial_solve_wit_5 : strstr3_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_strstr_safety_wit_1 : strstr_safety_wit_1 (programVariables := programVariables)
  proof_of_strstr_safety_wit_2 : strstr_safety_wit_2 (programVariables := programVariables)
  proof_of_strstr_safety_wit_3 : strstr_safety_wit_3 (programVariables := programVariables)
  proof_of_strstr_safety_wit_4 : strstr_safety_wit_4 (programVariables := programVariables)
  proof_of_strstr_safety_wit_5 : strstr_safety_wit_5 (programVariables := programVariables)
  proof_of_strstr_safety_wit_6 : strstr_safety_wit_6 (programVariables := programVariables)
  proof_of_strstr_safety_wit_7 : strstr_safety_wit_7 (programVariables := programVariables)
  proof_of_strstr_safety_wit_8 : strstr_safety_wit_8 (programVariables := programVariables)
  proof_of_strstr_safety_wit_9 : strstr_safety_wit_9 (programVariables := programVariables)
  proof_of_strstr_safety_wit_10 : strstr_safety_wit_10 (programVariables := programVariables)
  proof_of_strstr_safety_wit_11 : strstr_safety_wit_11 (programVariables := programVariables)
  proof_of_strstr_safety_wit_12 : strstr_safety_wit_12 (programVariables := programVariables)
  proof_of_strstr_partial_solve_wit_1 : strstr_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_strstr_partial_solve_wit_2 : strstr_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_strstr_partial_solve_wit_3 : strstr_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_strstr_partial_solve_wit_4 : strstr_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_strstr_partial_solve_wit_5 : strstr_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_strstr_partial_solve_wit_6 : strstr_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_strstr_partial_solve_wit_7 : strstr_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_strstr_partial_solve_wit_8 : strstr_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_strstr_partial_solve_wit_9 : strstr_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_strstr_partial_solve_wit_10 : strstr_partial_solve_wit_10 (programVariables := programVariables)
  proof_of_strstr_partial_solve_wit_11 : strstr_partial_solve_wit_11 (programVariables := programVariables)
  proof_of_strstr_partial_solve_wit_12 : strstr_partial_solve_wit_12 (programVariables := programVariables)
  proof_of_strstr_partial_solve_wit_13 : strstr_partial_solve_wit_13 (programVariables := programVariables)
  proof_of_gs_read_entail_wit_1 : gs_read_entail_wit_1 (programVariables := programVariables)
  proof_of_gs_read_return_wit_1 : gs_read_return_wit_1 (programVariables := programVariables)
  proof_of_strstr2_safety_wit_1 : strstr2_safety_wit_1 (programVariables := programVariables)
  proof_of_strstr2_entail_wit_1 : strstr2_entail_wit_1 (programVariables := programVariables)
  proof_of_strstr2_entail_wit_2 : strstr2_entail_wit_2 (programVariables := programVariables)
  proof_of_strstr2_return_wit_1 : strstr2_return_wit_1 (programVariables := programVariables)
  proof_of_strstr2_return_wit_2 : strstr2_return_wit_2 (programVariables := programVariables)
  proof_of_strstr2_partial_solve_wit_1_pure : strstr2_partial_solve_wit_1_pure (programVariables := programVariables)
  proof_of_strstr2_partial_solve_wit_2_pure : strstr2_partial_solve_wit_2_pure (programVariables := programVariables)
  proof_of_strstr2_partial_solve_wit_3_pure : strstr2_partial_solve_wit_3_pure (programVariables := programVariables)
  proof_of_strstr2_partial_solve_wit_4_pure : strstr2_partial_solve_wit_4_pure (programVariables := programVariables)
  proof_of_strstr3_safety_wit_1 : strstr3_safety_wit_1 (programVariables := programVariables)
  proof_of_strstr3_safety_wit_2 : strstr3_safety_wit_2 (programVariables := programVariables)
  proof_of_strstr3_entail_wit_1 : strstr3_entail_wit_1 (programVariables := programVariables)
  proof_of_strstr3_entail_wit_2 : strstr3_entail_wit_2 (programVariables := programVariables)
  proof_of_strstr3_return_wit_1 : strstr3_return_wit_1 (programVariables := programVariables)
  proof_of_strstr3_return_wit_2 : strstr3_return_wit_2 (programVariables := programVariables)
  proof_of_strstr3_partial_solve_wit_1_pure : strstr3_partial_solve_wit_1_pure (programVariables := programVariables)
  proof_of_strstr3_partial_solve_wit_2_pure : strstr3_partial_solve_wit_2_pure (programVariables := programVariables)
  proof_of_strstr3_partial_solve_wit_3_pure : strstr3_partial_solve_wit_3_pure (programVariables := programVariables)
  proof_of_strstr3_partial_solve_wit_4_pure : strstr3_partial_solve_wit_4_pure (programVariables := programVariables)
  proof_of_strstr3_partial_solve_wit_5_pure : strstr3_partial_solve_wit_5_pure (programVariables := programVariables)
  proof_of_strstr_entail_wit_1 : strstr_entail_wit_1 (programVariables := programVariables)
  proof_of_strstr_return_wit_1 : strstr_return_wit_1 (programVariables := programVariables)
  proof_of_strstr_return_wit_2 : strstr_return_wit_2 (programVariables := programVariables)
  proof_of_strstr_return_wit_3 : strstr_return_wit_3 (programVariables := programVariables)
  proof_of_strstr_return_wit_4 : strstr_return_wit_4 (programVariables := programVariables)
  proof_of_strstr_return_wit_5 : strstr_return_wit_5 (programVariables := programVariables)
  proof_of_strstr_return_wit_6 : strstr_return_wit_6 (programVariables := programVariables)
  proof_of_strstr_return_wit_7 : strstr_return_wit_7 (programVariables := programVariables)
  proof_of_strstr_return_wit_8 : strstr_return_wit_8 (programVariables := programVariables)
  proof_of_strstr_return_wit_9 : strstr_return_wit_9 (programVariables := programVariables)
  proof_of_strstr_partial_solve_wit_1_pure : strstr_partial_solve_wit_1_pure (programVariables := programVariables)
  proof_of_strstr_partial_solve_wit_2_pure : strstr_partial_solve_wit_2_pure (programVariables := programVariables)
  proof_of_strstr_partial_solve_wit_3_pure : strstr_partial_solve_wit_3_pure (programVariables := programVariables)
  proof_of_strstr_partial_solve_wit_4_pure : strstr_partial_solve_wit_4_pure (programVariables := programVariables)
  proof_of_strstr_partial_solve_wit_5_pure : strstr_partial_solve_wit_5_pure (programVariables := programVariables)
  proof_of_strstr_partial_solve_wit_6_pure : strstr_partial_solve_wit_6_pure (programVariables := programVariables)
  proof_of_strstr_partial_solve_wit_7_pure : strstr_partial_solve_wit_7_pure (programVariables := programVariables)
  proof_of_strstr_partial_solve_wit_8_pure : strstr_partial_solve_wit_8_pure (programVariables := programVariables)
  proof_of_strstr_partial_solve_wit_9_pure : strstr_partial_solve_wit_9_pure (programVariables := programVariables)
  proof_of_strstr_partial_solve_wit_10_pure : strstr_partial_solve_wit_10_pure (programVariables := programVariables)
  proof_of_strstr_partial_solve_wit_11_pure : strstr_partial_solve_wit_11_pure (programVariables := programVariables)
  proof_of_strstr_partial_solve_wit_12_pure : strstr_partial_solve_wit_12_pure (programVariables := programVariables)
  proof_of_strstr_partial_solve_wit_13_pure : strstr_partial_solve_wit_13_pure (programVariables := programVariables)

end SimpleC.stdlib.glibc.strstr_RL_goal
