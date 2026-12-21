import SimpleC.SL.LeanPrinterPrelude
import SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program
import SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program_spec
import MonadLib.MonadErr.monadesafe_lib
import SimpleC.stdlib.glibc.horspool_dynamic_lib
import SimpleC.stdlib.glibc.horspool_memmem_lib
import SimpleC.stdlib.glibc.horspool_memmem_rel_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.stdlib.glibc.horspool_dynamic_RL_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance horspool_dynamic_RL_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def hp_hash2_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (index : Int) (pointer : Int) ,
forall (PreH1 : (pointer = (base + (index * sizeof(UCHAR))))) (PreH2 : (1 <= index)) (PreH3 : (index < length)) ,
  (ucharArray.seg pointer ((0 : Int) - index) (length - index) bytes)
  ** ((( &( "pointer" ) )) # Ptr |-> (pointer))
|--
  “ (256 ≠ (0 : Int)) ”

noncomputable def hp_hash2_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (index : Int) (pointer : Int) ,
forall (PreH1 : (pointer = (base + (index * sizeof(UCHAR))))) (PreH2 : (1 <= index)) (PreH3 : (index < length)) ,
  (ucharArray.seg pointer ((0 : Int) - index) (length - index) bytes)
  ** ((( &( "pointer" ) )) # Ptr |-> (pointer))
|--
  “ (3 <= 63) ” &&
  “ ((0 : Int) <= 3) ”

noncomputable def hp_hash2_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (index : Int) (pointer : Int) ,
forall (PreH1 : (pointer = (base + (index * sizeof(UCHAR))))) (PreH2 : (1 <= index)) (PreH3 : (index < length)) ,
  (ucharArray.seg pointer ((0 : Int) - index) (length - index) bytes)
  ** ((( &( "pointer" ) )) # Ptr |-> (pointer))
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def hp_hash2_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (index : Int) (pointer : Int) ,
forall (PreH1 : (pointer = (base + (index * sizeof(UCHAR))))) (PreH2 : (1 <= index)) (PreH3 : (index < length)) ,
  ((( &( "pointer" ) )) # Ptr |-> (pointer))
  ** (ucharArray.seg pointer ((0 : Int) - index) (length - index) bytes)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def hp_hash2_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (index : Int) (pointer : Int) ,
forall (PreH1 : (pointer = (base + (index * sizeof(UCHAR))))) (PreH2 : (1 <= index)) (PreH3 : (index < length)) ,
  (ucharArray.seg pointer ((0 : Int) - index) (length - index) bytes)
  ** ((( &( "pointer" ) )) # Ptr |-> (pointer))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def hp_hash2_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (index : Int) (pointer : Int) ,
forall (PreH1 : (pointer = (base + (index * sizeof(UCHAR))))) (PreH2 : (1 <= index)) (PreH3 : (index < length)) ,
  (ucharArray.seg pointer ((0 : Int) - index) (length - index) bytes)
  ** ((( &( "pointer" ) )) # Ptr |-> (pointer))
|--
  “ (3 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 3) ”

noncomputable def hp_hash2_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (index : Int) (pointer : Int) ,
forall (PreH1 : (pointer = (base + (index * sizeof(UCHAR))))) (PreH2 : (1 <= index)) (PreH3 : (index < length)) ,
  (ucharArray.seg pointer ((0 : Int) - index) (length - index) bytes)
  ** ((( &( "pointer" ) )) # Ptr |-> (pointer))
|--
  “ (256 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 256) ”

noncomputable def hp_hash2_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (index : Int) (pointer : Int) ,
forall (PreH1 : (pointer = (base + (index * sizeof(UCHAR))))) (PreH2 : (1 <= index)) (PreH3 : (index < length)) ,
  (ucharArray.full base length bytes)
|--
  “ (pointer = (base + (index * sizeof(UCHAR)))) ” &&
  “ (1 <= index) ” &&
  “ (index < length) ”
  &&  (ucharArray.seg pointer ((0 : Int) - index) (length - index) bytes)
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (index : Int) (pointer : Int) ,
forall (PreH1 : (pointer = (base + (index * sizeof(UCHAR))))) (PreH2 : (1 <= index)) (PreH3 : (index < length)) ,
  (ucharArray.full base length bytes)
|--
  (ucharArray.seg pointer ((0 : Int) - index) (length - index) bytes)
)

noncomputable def hp_hash2_entail_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (index : Int) (pointer : Int) ,
forall (PreH1 : (pointer = (base + (index * sizeof(UCHAR))))) (PreH2 : (1 <= index)) (PreH3 : (index < length)) ,
  (ucharArray.full base length bytes)
|--
  (ucharArray.seg pointer ((0 : Int) - index) (length - index) bytes)

noncomputable def hp_hash2_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (index : Int) (pointer : Int) ,
forall (PreH1 : (pointer = (base + (index * sizeof(UCHAR))))) (PreH2 : (1 <= index)) (PreH3 : (index < length)) ,
  (ucharArray.seg pointer ((0 : Int) - index) (length - index) bytes)
|--
  “ ((Z.rem (unsigned_last_nbits (((Znth ((0 : Int) - ((0 : Int) - index)) bytes (0 : Int)) - (unsigned_last_nbits ((Z.shiftl (Znth ((-1) - ((0 : Int) - index)) bytes (0 : Int)) 3)) (64)))) (64)) 256) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (index))) ” &&
  “ ((0 : Int) <= (Z.rem (unsigned_last_nbits (((Znth ((0 : Int) - ((0 : Int) - index)) bytes (0 : Int)) - (unsigned_last_nbits ((Z.shiftl (Znth ((-1) - ((0 : Int) - index)) bytes (0 : Int)) 3)) (64)))) (64)) 256)) ” &&
  “ ((Z.rem (unsigned_last_nbits (((Znth ((0 : Int) - ((0 : Int) - index)) bytes (0 : Int)) - (unsigned_last_nbits ((Z.shiftl (Znth ((-1) - ((0 : Int) - index)) bytes (0 : Int)) 3)) (64)))) (64)) 256) < 256) ”
  &&  (ucharArray.full base length bytes)
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (index : Int) (pointer : Int) ,
forall (PreH1 : (pointer = (base + (index * sizeof(UCHAR))))) (PreH2 : (1 <= index)) (PreH3 : (index < length)) ,
  (ucharArray.seg pointer ((0 : Int) - index) (length - index) bytes)
|--
  “ ((Z.rem (unsigned_last_nbits (((Znth ((0 : Int) - ((0 : Int) - index)) bytes (0 : Int)) - (unsigned_last_nbits ((Z.shiftl (Znth ((-1) - ((0 : Int) - index)) bytes (0 : Int)) 3)) (64)))) (64)) 256) < 256) ” &&
  “ ((0 : Int) <= (Z.rem (unsigned_last_nbits (((Znth ((0 : Int) - ((0 : Int) - index)) bytes (0 : Int)) - (unsigned_last_nbits ((Z.shiftl (Znth ((-1) - ((0 : Int) - index)) bytes (0 : Int)) 3)) (64)))) (64)) 256)) ” &&
  “ ((Z.rem (unsigned_last_nbits (((Znth ((0 : Int) - ((0 : Int) - index)) bytes (0 : Int)) - (unsigned_last_nbits ((Z.shiftl (Znth ((-1) - ((0 : Int) - index)) bytes (0 : Int)) 3)) (64)))) (64)) 256) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (index))) ”
  &&  (ucharArray.full base length bytes)
)

noncomputable def hp_hash2_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (index : Int) (pointer : Int) ,
forall (PreH1 : (pointer = (base + (index * sizeof(UCHAR))))) (PreH2 : (1 <= index)) (PreH3 : (index < length)) ,
  (ucharArray.seg pointer ((0 : Int) - index) (length - index) bytes)
|--
  “ ((Z.rem (unsigned_last_nbits (((Znth ((0 : Int) - ((0 : Int) - index)) bytes (0 : Int)) - (unsigned_last_nbits ((Z.shiftl (Znth ((-1) - ((0 : Int) - index)) bytes (0 : Int)) 3)) (64)))) (64)) 256) < 256) ”

noncomputable def hp_hash2_return_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (index : Int) (pointer : Int) ,
forall (PreH1 : (pointer = (base + (index * sizeof(UCHAR))))) (PreH2 : (1 <= index)) (PreH3 : (index < length)) ,
  (ucharArray.seg pointer ((0 : Int) - index) (length - index) bytes)
|--
  “ ((0 : Int) <= (Z.rem (unsigned_last_nbits (((Znth ((0 : Int) - ((0 : Int) - index)) bytes (0 : Int)) - (unsigned_last_nbits ((Z.shiftl (Znth ((-1) - ((0 : Int) - index)) bytes (0 : Int)) 3)) (64)))) (64)) 256)) ”

noncomputable def hp_hash2_return_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (index : Int) (pointer : Int) ,
forall (PreH1 : (pointer = (base + (index * sizeof(UCHAR))))) (PreH2 : (1 <= index)) (PreH3 : (index < length)) ,
  (ucharArray.seg pointer ((0 : Int) - index) (length - index) bytes)
|--
  “ ((Z.rem (unsigned_last_nbits (((Znth ((0 : Int) - ((0 : Int) - index)) bytes (0 : Int)) - (unsigned_last_nbits ((Z.shiftl (Znth ((-1) - ((0 : Int) - index)) bytes (0 : Int)) 3)) (64)))) (64)) 256) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (index))) ”

noncomputable def hp_hash2_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (index : Int) (pointer : Int) ,
forall (PreH1 : (pointer = (base + (index * sizeof(UCHAR))))) (PreH2 : (1 <= index)) (PreH3 : (index < length)) ,
  (ucharArray.seg pointer ((0 : Int) - index) (length - index) bytes)
|--
  (ucharArray.full base length bytes)

noncomputable def hp_hash2_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (index : Int) (pointer : Int) ,
forall (PreH1 : (pointer = (base + (index * sizeof(UCHAR))))) (PreH2 : (1 <= index)) (PreH3 : (index < length)) ,
  (ucharArray.seg pointer ((0 : Int) - index) (length - index) bytes)
|--
  “ (pointer = (base + (index * sizeof(UCHAR)))) ” &&
  “ (1 <= index) ” &&
  “ (index < length) ”
  &&  (((pointer + ((0 : Int) * sizeof(UCHAR)))) # UChar |-> ((Znth ((0 : Int) - ((0 : Int) - index)) bytes (0 : Int))))
  ** (ucharArray.missing_i pointer (0 : Int) ((0 : Int) - index) (length - index) bytes)

noncomputable def hp_hash2_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (index : Int) (pointer : Int) ,
forall (PreH1 : (pointer = (base + (index * sizeof(UCHAR))))) (PreH2 : (1 <= index)) (PreH3 : (index < length)) ,
  (ucharArray.seg pointer ((0 : Int) - index) (length - index) bytes)
|--
  “ (pointer = (base + (index * sizeof(UCHAR)))) ” &&
  “ (1 <= index) ” &&
  “ (index < length) ”
  &&  (((pointer + ((-1) * sizeof(UCHAR)))) # UChar |-> ((Znth ((-1) - ((0 : Int) - index)) bytes (0 : Int))))
  ** (ucharArray.missing_i pointer (-1) ((0 : Int) - index) (length - index) bytes)

noncomputable def horspool_memmem_refinement_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) ,
forall (PreH1 : (hs_len < ne_len)) (PreH2 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH3 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH4 : ((0 : Int) < base)) (PreH5 : ((base + length) <= UINT_MAX)) (PreH6 : ((0 : Int) <= hayoff)) (PreH7 : ((0 : Int) <= needleoff)) (PreH8 : (ne_len <= hs_len)) (PreH9 : (hs_len <= haylen)) (PreH10 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH11 : (3 <= ne_len)) (PreH12 : (ne_len <= 256)) (PreH13 : ((hayoff + haylen) < length)) (PreH14 : ((needleoff + ne_len) <= length)) (PreH15 : (length <= INT_MAX)) (PreH16 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH17 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((0 : Int))) X)) ,
  ((( &( "ne" ) )) # Ptr |-> (needle))
  ** ((( &( "hs" ) )) # Ptr |-> (haystack))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** (ucharArray.full base length bytes)
|--
  “ False ”

noncomputable def horspool_memmem_refinement_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) ,
forall (PreH1 : (hs_len >= ne_len)) (PreH2 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH3 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH4 : ((0 : Int) < base)) (PreH5 : ((base + length) <= UINT_MAX)) (PreH6 : ((0 : Int) <= hayoff)) (PreH7 : ((0 : Int) <= needleoff)) (PreH8 : (ne_len <= hs_len)) (PreH9 : (hs_len <= haylen)) (PreH10 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH11 : (3 <= ne_len)) (PreH12 : (ne_len <= 256)) (PreH13 : ((hayoff + haylen) < length)) (PreH14 : ((needleoff + ne_len) <= length)) (PreH15 : (length <= INT_MAX)) (PreH16 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH17 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((0 : Int))) X)) ,
  ((( &( "shift1" ) )) # UInt64 |->_)
  ** ((( &( "tmp" ) )) # UInt64 |-> ((0 : Int)))
  ** (ucharArray.undef_full ( &( "shift" ) ) 256)
  ** ((( &( "search_end" ) )) # Ptr |-> ((haystack + ((hs_len + (-ne_len)) * sizeof(UCHAR)))))
  ** ((( &( "ne" ) )) # Ptr |-> (needle))
  ** ((( &( "hs" ) )) # Ptr |-> (haystack))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** (ucharArray.full base length bytes)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def horspool_memmem_refinement_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) ,
forall (PreH1 : (hs_len >= ne_len)) (PreH2 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH3 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH4 : ((0 : Int) < base)) (PreH5 : ((base + length) <= UINT_MAX)) (PreH6 : ((0 : Int) <= hayoff)) (PreH7 : ((0 : Int) <= needleoff)) (PreH8 : (ne_len <= hs_len)) (PreH9 : (hs_len <= haylen)) (PreH10 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH11 : (3 <= ne_len)) (PreH12 : (ne_len <= 256)) (PreH13 : ((hayoff + haylen) < length)) (PreH14 : ((needleoff + ne_len) <= length)) (PreH15 : (length <= INT_MAX)) (PreH16 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH17 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((0 : Int))) X)) ,
  ((( &( "tmp" ) )) # UInt64 |->_)
  ** (ucharArray.undef_full ( &( "shift" ) ) 256)
  ** ((( &( "search_end" ) )) # Ptr |-> ((haystack + ((hs_len + (-ne_len)) * sizeof(UCHAR)))))
  ** ((( &( "ne" ) )) # Ptr |-> (needle))
  ** ((( &( "hs" ) )) # Ptr |-> (haystack))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** (ucharArray.full base length bytes)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def horspool_memmem_refinement_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) ,
forall (PreH1 : (hs_len >= ne_len)) (PreH2 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH3 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH4 : ((0 : Int) < base)) (PreH5 : ((base + length) <= UINT_MAX)) (PreH6 : ((0 : Int) <= hayoff)) (PreH7 : ((0 : Int) <= needleoff)) (PreH8 : (ne_len <= hs_len)) (PreH9 : (hs_len <= haylen)) (PreH10 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH11 : (3 <= ne_len)) (PreH12 : (ne_len <= 256)) (PreH13 : ((hayoff + haylen) < length)) (PreH14 : ((needleoff + ne_len) <= length)) (PreH15 : (length <= INT_MAX)) (PreH16 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH17 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((0 : Int))) X)) ,
  ((( &( "m1" ) )) # UInt64 |->_)
  ** ((( &( "shift1" ) )) # UInt64 |-> ((0 : Int)))
  ** ((( &( "tmp" ) )) # UInt64 |-> ((0 : Int)))
  ** (ucharArray.undef_full ( &( "shift" ) ) 256)
  ** ((( &( "search_end" ) )) # Ptr |-> ((haystack + ((hs_len + (-ne_len)) * sizeof(UCHAR)))))
  ** ((( &( "ne" ) )) # Ptr |-> (needle))
  ** ((( &( "hs" ) )) # Ptr |-> (haystack))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** (ucharArray.full base length bytes)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def horspool_memmem_refinement_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) ,
forall (PreH1 : (hs_len >= ne_len)) (PreH2 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH3 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH4 : ((0 : Int) < base)) (PreH5 : ((base + length) <= UINT_MAX)) (PreH6 : ((0 : Int) <= hayoff)) (PreH7 : ((0 : Int) <= needleoff)) (PreH8 : (ne_len <= hs_len)) (PreH9 : (hs_len <= haylen)) (PreH10 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH11 : (3 <= ne_len)) (PreH12 : (ne_len <= 256)) (PreH13 : ((hayoff + haylen) < length)) (PreH14 : ((needleoff + ne_len) <= length)) (PreH15 : (length <= INT_MAX)) (PreH16 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH17 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((0 : Int))) X)) ,
  ((( &( "offset" ) )) # UInt64 |->_)
  ** ((( &( "m1" ) )) # UInt64 |-> ((ne_len - 1)))
  ** ((( &( "shift1" ) )) # UInt64 |-> ((0 : Int)))
  ** ((( &( "tmp" ) )) # UInt64 |-> ((0 : Int)))
  ** (ucharArray.undef_full ( &( "shift" ) ) 256)
  ** ((( &( "search_end" ) )) # Ptr |-> ((haystack + ((hs_len + (-ne_len)) * sizeof(UCHAR)))))
  ** ((( &( "ne" ) )) # Ptr |-> (needle))
  ** ((( &( "hs" ) )) # Ptr |-> (haystack))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** (ucharArray.full base length bytes)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def horspool_memmem_refinement_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) ,
forall (PreH1 : (hs_len >= ne_len)) (PreH2 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH3 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH4 : ((0 : Int) < base)) (PreH5 : ((base + length) <= UINT_MAX)) (PreH6 : ((0 : Int) <= hayoff)) (PreH7 : ((0 : Int) <= needleoff)) (PreH8 : (ne_len <= hs_len)) (PreH9 : (hs_len <= haylen)) (PreH10 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH11 : (3 <= ne_len)) (PreH12 : (ne_len <= 256)) (PreH13 : ((hayoff + haylen) < length)) (PreH14 : ((needleoff + ne_len) <= length)) (PreH15 : (length <= INT_MAX)) (PreH16 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH17 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((0 : Int))) X)) ,
  ((( &( "offset" ) )) # UInt64 |-> ((0 : Int)))
  ** ((( &( "m1" ) )) # UInt64 |-> ((ne_len - 1)))
  ** ((( &( "shift1" ) )) # UInt64 |-> ((0 : Int)))
  ** ((( &( "tmp" ) )) # UInt64 |-> ((0 : Int)))
  ** (ucharArray.undef_full ( &( "shift" ) ) 256)
  ** ((( &( "search_end" ) )) # Ptr |-> ((haystack + ((hs_len + (-ne_len)) * sizeof(UCHAR)))))
  ** ((( &( "ne" ) )) # Ptr |-> (needle))
  ** ((( &( "hs" ) )) # Ptr |-> (haystack))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** (ucharArray.full base length bytes)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def horspool_memmem_refinement_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) ,
forall (PreH1 : (hs_len >= ne_len)) (PreH2 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH3 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH4 : ((0 : Int) < base)) (PreH5 : ((base + length) <= UINT_MAX)) (PreH6 : ((0 : Int) <= hayoff)) (PreH7 : ((0 : Int) <= needleoff)) (PreH8 : (ne_len <= hs_len)) (PreH9 : (hs_len <= haylen)) (PreH10 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH11 : (3 <= ne_len)) (PreH12 : (ne_len <= 256)) (PreH13 : ((hayoff + haylen) < length)) (PreH14 : ((needleoff + ne_len) <= length)) (PreH15 : (length <= INT_MAX)) (PreH16 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH17 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((0 : Int))) X)) ,
  ((( &( "offset" ) )) # UInt64 |-> ((0 : Int)))
  ** ((( &( "m1" ) )) # UInt64 |-> ((ne_len - 1)))
  ** ((( &( "shift1" ) )) # UInt64 |-> ((0 : Int)))
  ** ((( &( "tmp" ) )) # UInt64 |-> ((0 : Int)))
  ** (ucharArray.undef_full ( &( "shift" ) ) 256)
  ** ((( &( "search_end" ) )) # Ptr |-> ((haystack + ((hs_len + (-ne_len)) * sizeof(UCHAR)))))
  ** ((( &( "ne" ) )) # Ptr |-> (needle))
  ** ((( &( "hs" ) )) # Ptr |-> (haystack))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** (ucharArray.full base length bytes)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def horspool_memmem_refinement_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) ,
forall (PreH1 : (hs_len >= ne_len)) (PreH2 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH3 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH4 : ((0 : Int) < base)) (PreH5 : ((base + length) <= UINT_MAX)) (PreH6 : ((0 : Int) <= hayoff)) (PreH7 : ((0 : Int) <= needleoff)) (PreH8 : (ne_len <= hs_len)) (PreH9 : (hs_len <= haylen)) (PreH10 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH11 : (3 <= ne_len)) (PreH12 : (ne_len <= 256)) (PreH13 : ((hayoff + haylen) < length)) (PreH14 : ((needleoff + ne_len) <= length)) (PreH15 : (length <= INT_MAX)) (PreH16 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH17 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((0 : Int))) X)) ,
  ((( &( "offset" ) )) # UInt64 |-> ((0 : Int)))
  ** ((( &( "m1" ) )) # UInt64 |-> ((ne_len - 1)))
  ** ((( &( "shift1" ) )) # UInt64 |-> ((0 : Int)))
  ** ((( &( "tmp" ) )) # UInt64 |-> ((0 : Int)))
  ** (ucharArray.undef_full ( &( "shift" ) ) 256)
  ** ((( &( "search_end" ) )) # Ptr |-> ((haystack + ((hs_len + (-ne_len)) * sizeof(UCHAR)))))
  ** ((( &( "ne" ) )) # Ptr |-> (needle))
  ** ((( &( "hs" ) )) # Ptr |-> (haystack))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** (ucharArray.full base length bytes)
|--
  “ (256 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 256) ”

noncomputable def horspool_memmem_refinement_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (ne : Int) (m1 : Int) (search_end : Int) (hs : Int) (offset : Int) (tmp : Int) (shift1 : Int) ,
forall (PreH1 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH2 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH3 : ((0 : Int) < base)) (PreH4 : ((base + length) <= UINT_MAX)) (PreH5 : ((0 : Int) <= hayoff)) (PreH6 : ((0 : Int) <= needleoff)) (PreH7 : (3 <= ne_len)) (PreH8 : (ne_len <= 256)) (PreH9 : (ne_len <= hs_len)) (PreH10 : (hs_len <= haylen)) (PreH11 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH12 : ((hayoff + haylen) < length)) (PreH13 : ((needleoff + ne_len) <= length)) (PreH14 : (length <= INT_MAX)) (PreH15 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH16 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((0 : Int))) X)) (PreH17 : (ne = needle)) (PreH18 : (m1 = (ne_len - 1))) (PreH19 : (2 <= m1)) (PreH20 : (m1 <= 255)) (PreH21 : (search_end = (haystack + (((hs_len - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH22 : (hs = haystack)) (PreH23 : (offset = (0 : Int))) (PreH24 : (tmp = (0 : Int))) (PreH25 : (shift1 = (0 : Int))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "m1" ) )) # UInt64 |-> (m1))
  ** ((( &( "search_end" ) )) # Ptr |-> (search_end))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "offset" ) )) # UInt64 |-> (offset))
  ** (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 ((@repeat_Z Int) ((0 : Int)) (256)))
  ** ((( &( "tmp" ) )) # UInt64 |-> (tmp))
  ** ((( &( "shift1" ) )) # UInt64 |-> (shift1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def horspool_memmem_refinement_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (ne : Int) (m1 : Int) (search_end : Int) (hs : Int) (offset : Int) (i : Int) (tmp : Int) (shift1 : Int) (retval : Int) ,
forall (PreH1 : (retval = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + i))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 256)) (PreH4 : (i < m1)) (PreH5 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH6 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH7 : ((0 : Int) < base)) (PreH8 : ((base + length) <= UINT_MAX)) (PreH9 : ((0 : Int) <= hayoff)) (PreH10 : ((0 : Int) <= needleoff)) (PreH11 : (3 <= ne_len)) (PreH12 : (ne_len <= 256)) (PreH13 : (ne_len <= hs_len)) (PreH14 : (hs_len <= haylen)) (PreH15 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH16 : ((hayoff + haylen) < length)) (PreH17 : ((needleoff + ne_len) <= length)) (PreH18 : (length <= INT_MAX)) (PreH19 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH20 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((0 : Int))) X)) (PreH21 : (ne = needle)) (PreH22 : (m1 = (ne_len - 1))) (PreH23 : (2 <= m1)) (PreH24 : (m1 <= 255)) (PreH25 : (search_end = (haystack + (((hs_len - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH26 : (hs = haystack)) (PreH27 : (offset = (0 : Int))) (PreH28 : (1 <= i)) (PreH29 : (i <= m1)) (PreH30 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_prefix  bytes needleoff i table)) (PreH31 : (tmp = (0 : Int))) (PreH32 : (shift1 = (0 : Int))) ,
  (ucharArray.full ( &( "shift" ) ) 256 ((@replace_Znth Int) (retval) (i) (table)))
  ** (ucharArray.full base length bytes)
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "m1" ) )) # UInt64 |-> (m1))
  ** ((( &( "search_end" ) )) # Ptr |-> (search_end))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "offset" ) )) # UInt64 |-> (offset))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "tmp" ) )) # UInt64 |-> (tmp))
  ** ((( &( "shift1" ) )) # UInt64 |-> (shift1))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def horspool_memmem_refinement_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (ne : Int) (m1 : Int) (search_end : Int) (hs : Int) (offset : Int) (i : Int) (tmp : Int) (shift1 : Int) (retval : Int) ,
forall (PreH1 : (retval = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + i))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 256)) (PreH4 : (i < m1)) (PreH5 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH6 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH7 : ((0 : Int) < base)) (PreH8 : ((base + length) <= UINT_MAX)) (PreH9 : ((0 : Int) <= hayoff)) (PreH10 : ((0 : Int) <= needleoff)) (PreH11 : (3 <= ne_len)) (PreH12 : (ne_len <= 256)) (PreH13 : (ne_len <= hs_len)) (PreH14 : (hs_len <= haylen)) (PreH15 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH16 : ((hayoff + haylen) < length)) (PreH17 : ((needleoff + ne_len) <= length)) (PreH18 : (length <= INT_MAX)) (PreH19 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH20 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((0 : Int))) X)) (PreH21 : (ne = needle)) (PreH22 : (m1 = (ne_len - 1))) (PreH23 : (2 <= m1)) (PreH24 : (m1 <= 255)) (PreH25 : (search_end = (haystack + (((hs_len - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH26 : (hs = haystack)) (PreH27 : (offset = (0 : Int))) (PreH28 : (1 <= i)) (PreH29 : (i <= m1)) (PreH30 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_prefix  bytes needleoff i table)) (PreH31 : (tmp = (0 : Int))) (PreH32 : (shift1 = (0 : Int))) ,
  (ucharArray.full ( &( "shift" ) ) 256 ((@replace_Znth Int) (retval) (i) (table)))
  ** (ucharArray.full base length bytes)
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "m1" ) )) # UInt64 |-> (m1))
  ** ((( &( "search_end" ) )) # Ptr |-> (search_end))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "offset" ) )) # UInt64 |-> (offset))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "tmp" ) )) # UInt64 |-> (tmp))
  ** ((( &( "shift1" ) )) # UInt64 |-> (shift1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def horspool_memmem_refinement_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) ,
forall (PreH1 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH2 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH3 : ((0 : Int) < base)) (PreH4 : ((base + length) <= UINT_MAX)) (PreH5 : ((0 : Int) <= hayoff)) (PreH6 : ((0 : Int) <= needleoff)) (PreH7 : (3 <= ne_len)) (PreH8 : (ne_len <= 256)) (PreH9 : (ne_len <= hs_len)) (PreH10 : (hs_len <= known)) (PreH11 : (known <= haylen)) (PreH12 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH13 : ((hayoff + haylen) < length)) (PreH14 : ((needleoff + ne_len) <= length)) (PreH15 : (length <= INT_MAX)) (PreH16 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH17 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH18 : (ne = needle)) (PreH19 : (m1 = (ne_len - 1))) (PreH20 : (2 <= m1)) (PreH21 : (m1 <= 255)) (PreH22 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH23 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH24 : (1 <= shift1)) (PreH25 : (shift1 <= m1)) (PreH26 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH27 : ((0 : Int) <= position)) (PreH28 : (position <= known)) (PreH29 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH30 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH31 : ((0 : Int) <= tmp)) (PreH32 : (tmp <= m1)) ,
  ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "m1" ) )) # UInt64 |-> (m1))
  ** ((( &( "search_end" ) )) # Ptr |-> (search_end))
  ** ((( &( "shift1" ) )) # UInt64 |-> (shift1))
  ** ((( &( "offset" ) )) # UInt64 |-> (offset))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
  ** ((( &( "tmp" ) )) # UInt64 |-> (tmp))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def horspool_memmem_refinement_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) ,
forall (PreH1 : (hs > search_end)) (PreH2 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH3 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH4 : ((0 : Int) < base)) (PreH5 : ((base + length) <= UINT_MAX)) (PreH6 : ((0 : Int) <= hayoff)) (PreH7 : ((0 : Int) <= needleoff)) (PreH8 : (3 <= ne_len)) (PreH9 : (ne_len <= 256)) (PreH10 : (ne_len <= hs_len)) (PreH11 : (hs_len <= known)) (PreH12 : (known <= haylen)) (PreH13 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH14 : ((hayoff + haylen) < length)) (PreH15 : ((needleoff + ne_len) <= length)) (PreH16 : (length <= INT_MAX)) (PreH17 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH18 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH19 : (ne = needle)) (PreH20 : (m1 = (ne_len - 1))) (PreH21 : (2 <= m1)) (PreH22 : (m1 <= 255)) (PreH23 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH24 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH25 : (1 <= shift1)) (PreH26 : (shift1 <= m1)) (PreH27 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH28 : ((0 : Int) <= position)) (PreH29 : (position <= known)) (PreH30 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH31 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH32 : ((0 : Int) <= tmp)) (PreH33 : (tmp <= m1)) ,
  ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "m1" ) )) # UInt64 |-> (m1))
  ** ((( &( "search_end" ) )) # Ptr |-> (search_end))
  ** ((( &( "shift1" ) )) # UInt64 |-> (shift1))
  ** ((( &( "offset" ) )) # UInt64 |-> (offset))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
  ** ((( &( "tmp" ) )) # UInt64 |-> (tmp))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def horspool_memmem_refinement_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) ,
forall (PreH1 : (hs > search_end)) (PreH2 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH3 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH4 : ((0 : Int) < base)) (PreH5 : ((base + length) <= UINT_MAX)) (PreH6 : ((0 : Int) <= hayoff)) (PreH7 : ((0 : Int) <= needleoff)) (PreH8 : (3 <= ne_len)) (PreH9 : (ne_len <= 256)) (PreH10 : (ne_len <= hs_len)) (PreH11 : (hs_len <= known)) (PreH12 : (known <= haylen)) (PreH13 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH14 : ((hayoff + haylen) < length)) (PreH15 : ((needleoff + ne_len) <= length)) (PreH16 : (length <= INT_MAX)) (PreH17 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH18 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH19 : (ne = needle)) (PreH20 : (m1 = (ne_len - 1))) (PreH21 : (2 <= m1)) (PreH22 : (m1 <= 255)) (PreH23 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH24 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH25 : (1 <= shift1)) (PreH26 : (shift1 <= m1)) (PreH27 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH28 : ((0 : Int) <= position)) (PreH29 : (position <= known)) (PreH30 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH31 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH32 : ((0 : Int) <= tmp)) (PreH33 : (tmp <= m1)) ,
  ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "m1" ) )) # UInt64 |-> (m1))
  ** ((( &( "search_end" ) )) # Ptr |-> (search_end))
  ** ((( &( "shift1" ) )) # UInt64 |-> (shift1))
  ** ((( &( "offset" ) )) # UInt64 |-> (offset))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
  ** ((( &( "tmp" ) )) # UInt64 |-> (tmp))
|--
  “ (2048 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2048) ”

noncomputable def horspool_memmem_refinement_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) (retval : Int) ,
forall (PreH1 : (hs > (search_end + (retval * sizeof(UCHAR))))) (PreH2 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_probe_result  haylen (search_end + (((m1 + 1) + (-haystack)) * sizeof(UCHAR))) 2048 retval)) (PreH3 : (hs > search_end)) (PreH4 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH5 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH6 : ((0 : Int) < base)) (PreH7 : ((base + length) <= UINT_MAX)) (PreH8 : ((0 : Int) <= hayoff)) (PreH9 : ((0 : Int) <= needleoff)) (PreH10 : (3 <= ne_len)) (PreH11 : (ne_len <= 256)) (PreH12 : (ne_len <= hs_len)) (PreH13 : (hs_len <= known)) (PreH14 : (known <= haylen)) (PreH15 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH16 : ((hayoff + haylen) < length)) (PreH17 : ((needleoff + ne_len) <= length)) (PreH18 : (length <= INT_MAX)) (PreH19 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH20 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH21 : (ne = needle)) (PreH22 : (m1 = (ne_len - 1))) (PreH23 : (2 <= m1)) (PreH24 : (m1 <= 255)) (PreH25 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH26 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH27 : (1 <= shift1)) (PreH28 : (shift1 <= m1)) (PreH29 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH30 : ((0 : Int) <= position)) (PreH31 : (position <= known)) (PreH32 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH33 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH34 : ((0 : Int) <= tmp)) (PreH35 : (tmp <= m1)) ,
  (ucharArray.full base length bytes)
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "m1" ) )) # UInt64 |-> (m1))
  ** ((( &( "search_end" ) )) # Ptr |-> ((search_end + (retval * sizeof(UCHAR)))))
  ** ((( &( "shift1" ) )) # UInt64 |-> (shift1))
  ** ((( &( "offset" ) )) # UInt64 |-> (offset))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
  ** ((( &( "tmp" ) )) # UInt64 |-> (tmp))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def horspool_memmem_refinement_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (m1 : Int) (ne : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) ,
forall (PreH1 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH2 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH3 : ((0 : Int) < base)) (PreH4 : ((base + length) <= UINT_MAX)) (PreH5 : ((0 : Int) <= hayoff)) (PreH6 : ((0 : Int) <= needleoff)) (PreH7 : (3 <= ne_len)) (PreH8 : (ne_len <= 256)) (PreH9 : (ne_len <= hs_len)) (PreH10 : (hs_len <= known)) (PreH11 : (known <= haylen)) (PreH12 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH13 : ((hayoff + haylen) < length)) (PreH14 : ((needleoff + ne_len) <= length)) (PreH15 : (length <= INT_MAX)) (PreH16 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH17 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position - m1))) X)) (PreH18 : (ne = needle)) (PreH19 : (m1 = (ne_len - 1))) (PreH20 : (2 <= m1)) (PreH21 : (m1 <= 255)) (PreH22 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH23 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH24 : (1 <= shift1)) (PreH25 : (shift1 <= m1)) (PreH26 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH27 : (m1 <= position)) (PreH28 : (position < known)) (PreH29 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH30 : ((0 : Int) <= tmp)) (PreH31 : (tmp <= m1)) (PreH32 : (tmp = (Znth ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((hayoff + position))) table (0 : Int)))) (PreH33 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len (position - m1))) ,
  ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** ((( &( "m1" ) )) # UInt64 |-> (m1))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "search_end" ) )) # Ptr |-> (search_end))
  ** ((( &( "shift1" ) )) # UInt64 |-> (shift1))
  ** ((( &( "offset" ) )) # UInt64 |-> (offset))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "tmp" ) )) # UInt64 |-> (tmp))
  ** (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def horspool_memmem_refinement_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) ,
forall (PreH1 : (tmp >= m1)) (PreH2 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH3 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH4 : ((0 : Int) < base)) (PreH5 : ((base + length) <= UINT_MAX)) (PreH6 : ((0 : Int) <= hayoff)) (PreH7 : ((0 : Int) <= needleoff)) (PreH8 : (3 <= ne_len)) (PreH9 : (ne_len <= 256)) (PreH10 : (ne_len <= hs_len)) (PreH11 : (hs_len <= known)) (PreH12 : (known <= haylen)) (PreH13 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH14 : ((hayoff + haylen) < length)) (PreH15 : ((needleoff + ne_len) <= length)) (PreH16 : (length <= INT_MAX)) (PreH17 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH18 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH19 : (ne = needle)) (PreH20 : (m1 = (ne_len - 1))) (PreH21 : (2 <= m1)) (PreH22 : (m1 <= 255)) (PreH23 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH24 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH25 : (1 <= shift1)) (PreH26 : (shift1 <= m1)) (PreH27 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH28 : ((0 : Int) <= position)) (PreH29 : (position <= known)) (PreH30 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH31 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH32 : ((0 : Int) <= tmp)) (PreH33 : (tmp <= m1)) (PreH34 : ((tmp = m1) -> (((position + ne_len) <= known) ∧ (( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((hayoff + position) + m1))) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))))) ,
  ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "m1" ) )) # UInt64 |-> (m1))
  ** ((( &( "search_end" ) )) # Ptr |-> (search_end))
  ** ((( &( "shift1" ) )) # UInt64 |-> (shift1))
  ** ((( &( "offset" ) )) # UInt64 |-> (offset))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
  ** ((( &( "tmp" ) )) # UInt64 |-> (tmp))
|--
  “ (15 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 15) ”

noncomputable def horspool_memmem_refinement_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) ,
forall (PreH1 : (m1 >= 15)) (PreH2 : (tmp >= m1)) (PreH3 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH4 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH5 : ((0 : Int) < base)) (PreH6 : ((base + length) <= UINT_MAX)) (PreH7 : ((0 : Int) <= hayoff)) (PreH8 : ((0 : Int) <= needleoff)) (PreH9 : (3 <= ne_len)) (PreH10 : (ne_len <= 256)) (PreH11 : (ne_len <= hs_len)) (PreH12 : (hs_len <= known)) (PreH13 : (known <= haylen)) (PreH14 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH15 : ((hayoff + haylen) < length)) (PreH16 : ((needleoff + ne_len) <= length)) (PreH17 : (length <= INT_MAX)) (PreH18 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH19 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH20 : (ne = needle)) (PreH21 : (m1 = (ne_len - 1))) (PreH22 : (2 <= m1)) (PreH23 : (m1 <= 255)) (PreH24 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH25 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH26 : (1 <= shift1)) (PreH27 : (shift1 <= m1)) (PreH28 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH29 : ((0 : Int) <= position)) (PreH30 : (position <= known)) (PreH31 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH32 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH33 : ((0 : Int) <= tmp)) (PreH34 : (tmp <= m1)) (PreH35 : ((tmp = m1) -> (((position + ne_len) <= known) ∧ (( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((hayoff + position) + m1))) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))))) ,
  ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "m1" ) )) # UInt64 |-> (m1))
  ** ((( &( "search_end" ) )) # Ptr |-> (search_end))
  ** ((( &( "shift1" ) )) # UInt64 |-> (shift1))
  ** ((( &( "offset" ) )) # UInt64 |-> (offset))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
  ** ((( &( "tmp" ) )) # UInt64 |-> (tmp))
|--
  “ (8 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 8) ”

noncomputable def horspool_memmem_refinement_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) (retval : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + (((-base) + offset) * sizeof(UCHAR))) (needleoff + offset) 8 retval)) (PreH2 : (INT_MIN <= retval)) (PreH3 : (retval <= INT_MAX)) (PreH4 : (m1 >= 15)) (PreH5 : (tmp >= m1)) (PreH6 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH7 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH8 : ((0 : Int) < base)) (PreH9 : ((base + length) <= UINT_MAX)) (PreH10 : ((0 : Int) <= hayoff)) (PreH11 : ((0 : Int) <= needleoff)) (PreH12 : (3 <= ne_len)) (PreH13 : (ne_len <= 256)) (PreH14 : (ne_len <= hs_len)) (PreH15 : (hs_len <= known)) (PreH16 : (known <= haylen)) (PreH17 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH18 : ((hayoff + haylen) < length)) (PreH19 : ((needleoff + ne_len) <= length)) (PreH20 : (length <= INT_MAX)) (PreH21 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH22 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH23 : (ne = needle)) (PreH24 : (m1 = (ne_len - 1))) (PreH25 : (2 <= m1)) (PreH26 : (m1 <= 255)) (PreH27 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH28 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH29 : (1 <= shift1)) (PreH30 : (shift1 <= m1)) (PreH31 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH32 : ((0 : Int) <= position)) (PreH33 : (position <= known)) (PreH34 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH35 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH36 : ((0 : Int) <= tmp)) (PreH37 : (tmp <= m1)) (PreH38 : ((tmp = m1) -> (((position + ne_len) <= known) ∧ (( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((hayoff + position) + m1))) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))))) ,
  (ucharArray.full base length bytes)
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "m1" ) )) # UInt64 |-> (m1))
  ** ((( &( "search_end" ) )) # Ptr |-> (search_end))
  ** ((( &( "shift1" ) )) # UInt64 |-> (shift1))
  ** ((( &( "offset" ) )) # UInt64 |-> (offset))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
  ** ((( &( "tmp" ) )) # UInt64 |-> (tmp))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def horspool_memmem_refinement_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) (retval : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + ((-base) * sizeof(UCHAR))) needleoff m1 retval)) (PreH2 : (INT_MIN <= retval)) (PreH3 : (retval <= INT_MAX)) (PreH4 : (m1 < 15)) (PreH5 : (tmp >= m1)) (PreH6 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH7 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH8 : ((0 : Int) < base)) (PreH9 : ((base + length) <= UINT_MAX)) (PreH10 : ((0 : Int) <= hayoff)) (PreH11 : ((0 : Int) <= needleoff)) (PreH12 : (3 <= ne_len)) (PreH13 : (ne_len <= 256)) (PreH14 : (ne_len <= hs_len)) (PreH15 : (hs_len <= known)) (PreH16 : (known <= haylen)) (PreH17 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH18 : ((hayoff + haylen) < length)) (PreH19 : ((needleoff + ne_len) <= length)) (PreH20 : (length <= INT_MAX)) (PreH21 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH22 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH23 : (ne = needle)) (PreH24 : (m1 = (ne_len - 1))) (PreH25 : (2 <= m1)) (PreH26 : (m1 <= 255)) (PreH27 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH28 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH29 : (1 <= shift1)) (PreH30 : (shift1 <= m1)) (PreH31 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH32 : ((0 : Int) <= position)) (PreH33 : (position <= known)) (PreH34 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH35 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH36 : ((0 : Int) <= tmp)) (PreH37 : (tmp <= m1)) (PreH38 : ((tmp = m1) -> (((position + ne_len) <= known) ∧ (( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((hayoff + position) + m1))) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))))) ,
  (ucharArray.full base length bytes)
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "m1" ) )) # UInt64 |-> (m1))
  ** ((( &( "search_end" ) )) # Ptr |-> (search_end))
  ** ((( &( "shift1" ) )) # UInt64 |-> (shift1))
  ** ((( &( "offset" ) )) # UInt64 |-> (offset))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
  ** ((( &( "tmp" ) )) # UInt64 |-> (tmp))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def horspool_memmem_refinement_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + ((-base) * sizeof(UCHAR))) needleoff m1 retval_2)) (PreH2 : (INT_MIN <= retval_2)) (PreH3 : (retval_2 <= INT_MAX)) (PreH4 : (retval = (0 : Int))) (PreH5 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + (((-base) + offset) * sizeof(UCHAR))) (needleoff + offset) 8 retval)) (PreH6 : (INT_MIN <= retval)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (m1 >= 15)) (PreH9 : (tmp >= m1)) (PreH10 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH11 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH12 : ((0 : Int) < base)) (PreH13 : ((base + length) <= UINT_MAX)) (PreH14 : ((0 : Int) <= hayoff)) (PreH15 : ((0 : Int) <= needleoff)) (PreH16 : (3 <= ne_len)) (PreH17 : (ne_len <= 256)) (PreH18 : (ne_len <= hs_len)) (PreH19 : (hs_len <= known)) (PreH20 : (known <= haylen)) (PreH21 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH22 : ((hayoff + haylen) < length)) (PreH23 : ((needleoff + ne_len) <= length)) (PreH24 : (length <= INT_MAX)) (PreH25 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH26 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH27 : (ne = needle)) (PreH28 : (m1 = (ne_len - 1))) (PreH29 : (2 <= m1)) (PreH30 : (m1 <= 255)) (PreH31 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH32 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH33 : (1 <= shift1)) (PreH34 : (shift1 <= m1)) (PreH35 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH36 : ((0 : Int) <= position)) (PreH37 : (position <= known)) (PreH38 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH39 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH40 : ((0 : Int) <= tmp)) (PreH41 : (tmp <= m1)) (PreH42 : ((tmp = m1) -> (((position + ne_len) <= known) ∧ (( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((hayoff + position) + m1))) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))))) ,
  (ucharArray.full base length bytes)
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "m1" ) )) # UInt64 |-> (m1))
  ** ((( &( "search_end" ) )) # Ptr |-> (search_end))
  ** ((( &( "shift1" ) )) # UInt64 |-> (shift1))
  ** ((( &( "offset" ) )) # UInt64 |-> (offset))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
  ** ((( &( "tmp" ) )) # UInt64 |-> (tmp))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def horspool_memmem_refinement_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + ((-base) * sizeof(UCHAR))) needleoff m1 retval)) (PreH3 : (INT_MIN <= retval)) (PreH4 : (retval <= INT_MAX)) (PreH5 : (m1 < 15)) (PreH6 : (tmp >= m1)) (PreH7 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH8 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH9 : ((0 : Int) < base)) (PreH10 : ((base + length) <= UINT_MAX)) (PreH11 : ((0 : Int) <= hayoff)) (PreH12 : ((0 : Int) <= needleoff)) (PreH13 : (3 <= ne_len)) (PreH14 : (ne_len <= 256)) (PreH15 : (ne_len <= hs_len)) (PreH16 : (hs_len <= known)) (PreH17 : (known <= haylen)) (PreH18 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH19 : ((hayoff + haylen) < length)) (PreH20 : ((needleoff + ne_len) <= length)) (PreH21 : (length <= INT_MAX)) (PreH22 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH23 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH24 : (ne = needle)) (PreH25 : (m1 = (ne_len - 1))) (PreH26 : (2 <= m1)) (PreH27 : (m1 <= 255)) (PreH28 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH29 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH30 : (1 <= shift1)) (PreH31 : (shift1 <= m1)) (PreH32 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH33 : ((0 : Int) <= position)) (PreH34 : (position <= known)) (PreH35 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH36 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH37 : ((0 : Int) <= tmp)) (PreH38 : (tmp <= m1)) (PreH39 : ((tmp = m1) -> (((position + ne_len) <= known) ∧ (( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((hayoff + position) + m1))) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))))) ,
  (ucharArray.full base length bytes)
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "m1" ) )) # UInt64 |-> (m1))
  ** ((( &( "search_end" ) )) # Ptr |-> (search_end))
  ** ((( &( "shift1" ) )) # UInt64 |-> (shift1))
  ** ((( &( "offset" ) )) # UInt64 |-> (offset))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
  ** ((( &( "tmp" ) )) # UInt64 |-> (tmp))
|--
  “ (8 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 8) ”

noncomputable def horspool_memmem_refinement_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) (retval : Int) ,
forall (PreH1 : (offset >= 8)) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + ((-base) * sizeof(UCHAR))) needleoff m1 retval)) (PreH4 : (INT_MIN <= retval)) (PreH5 : (retval <= INT_MAX)) (PreH6 : (m1 < 15)) (PreH7 : (tmp >= m1)) (PreH8 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH9 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH10 : ((0 : Int) < base)) (PreH11 : ((base + length) <= UINT_MAX)) (PreH12 : ((0 : Int) <= hayoff)) (PreH13 : ((0 : Int) <= needleoff)) (PreH14 : (3 <= ne_len)) (PreH15 : (ne_len <= 256)) (PreH16 : (ne_len <= hs_len)) (PreH17 : (hs_len <= known)) (PreH18 : (known <= haylen)) (PreH19 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH20 : ((hayoff + haylen) < length)) (PreH21 : ((needleoff + ne_len) <= length)) (PreH22 : (length <= INT_MAX)) (PreH23 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH24 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH25 : (ne = needle)) (PreH26 : (m1 = (ne_len - 1))) (PreH27 : (2 <= m1)) (PreH28 : (m1 <= 255)) (PreH29 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH30 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH31 : (1 <= shift1)) (PreH32 : (shift1 <= m1)) (PreH33 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH34 : ((0 : Int) <= position)) (PreH35 : (position <= known)) (PreH36 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH37 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH38 : ((0 : Int) <= tmp)) (PreH39 : (tmp <= m1)) (PreH40 : ((tmp = m1) -> (((position + ne_len) <= known) ∧ (( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((hayoff + position) + m1))) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))))) ,
  (ucharArray.full base length bytes)
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "m1" ) )) # UInt64 |-> (m1))
  ** ((( &( "search_end" ) )) # Ptr |-> (search_end))
  ** ((( &( "shift1" ) )) # UInt64 |-> (shift1))
  ** ((( &( "offset" ) )) # UInt64 |-> (offset))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
  ** ((( &( "tmp" ) )) # UInt64 |-> (tmp))
|--
  “ (8 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 8) ”

noncomputable def horspool_memmem_refinement_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) (retval : Int) ,
forall (PreH1 : (offset < 8)) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + ((-base) * sizeof(UCHAR))) needleoff m1 retval)) (PreH4 : (INT_MIN <= retval)) (PreH5 : (retval <= INT_MAX)) (PreH6 : (m1 < 15)) (PreH7 : (tmp >= m1)) (PreH8 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH9 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH10 : ((0 : Int) < base)) (PreH11 : ((base + length) <= UINT_MAX)) (PreH12 : ((0 : Int) <= hayoff)) (PreH13 : ((0 : Int) <= needleoff)) (PreH14 : (3 <= ne_len)) (PreH15 : (ne_len <= 256)) (PreH16 : (ne_len <= hs_len)) (PreH17 : (hs_len <= known)) (PreH18 : (known <= haylen)) (PreH19 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH20 : ((hayoff + haylen) < length)) (PreH21 : ((needleoff + ne_len) <= length)) (PreH22 : (length <= INT_MAX)) (PreH23 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH24 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH25 : (ne = needle)) (PreH26 : (m1 = (ne_len - 1))) (PreH27 : (2 <= m1)) (PreH28 : (m1 <= 255)) (PreH29 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH30 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH31 : (1 <= shift1)) (PreH32 : (shift1 <= m1)) (PreH33 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH34 : ((0 : Int) <= position)) (PreH35 : (position <= known)) (PreH36 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH37 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH38 : ((0 : Int) <= tmp)) (PreH39 : (tmp <= m1)) (PreH40 : ((tmp = m1) -> (((position + ne_len) <= known) ∧ (( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((hayoff + position) + m1))) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))))) ,
  (ucharArray.full base length bytes)
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "m1" ) )) # UInt64 |-> (m1))
  ** ((( &( "search_end" ) )) # Ptr |-> (search_end))
  ** ((( &( "shift1" ) )) # UInt64 |-> (shift1))
  ** ((( &( "offset" ) )) # UInt64 |-> (offset))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
  ** ((( &( "tmp" ) )) # UInt64 |-> (tmp))
|--
  “ (8 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 8) ”

noncomputable def horspool_memmem_refinement_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + ((-base) * sizeof(UCHAR))) needleoff m1 retval_2)) (PreH3 : (INT_MIN <= retval_2)) (PreH4 : (retval_2 <= INT_MAX)) (PreH5 : (retval = (0 : Int))) (PreH6 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + (((-base) + offset) * sizeof(UCHAR))) (needleoff + offset) 8 retval)) (PreH7 : (INT_MIN <= retval)) (PreH8 : (retval <= INT_MAX)) (PreH9 : (m1 >= 15)) (PreH10 : (tmp >= m1)) (PreH11 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH12 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH13 : ((0 : Int) < base)) (PreH14 : ((base + length) <= UINT_MAX)) (PreH15 : ((0 : Int) <= hayoff)) (PreH16 : ((0 : Int) <= needleoff)) (PreH17 : (3 <= ne_len)) (PreH18 : (ne_len <= 256)) (PreH19 : (ne_len <= hs_len)) (PreH20 : (hs_len <= known)) (PreH21 : (known <= haylen)) (PreH22 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH23 : ((hayoff + haylen) < length)) (PreH24 : ((needleoff + ne_len) <= length)) (PreH25 : (length <= INT_MAX)) (PreH26 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH27 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH28 : (ne = needle)) (PreH29 : (m1 = (ne_len - 1))) (PreH30 : (2 <= m1)) (PreH31 : (m1 <= 255)) (PreH32 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH33 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH34 : (1 <= shift1)) (PreH35 : (shift1 <= m1)) (PreH36 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH37 : ((0 : Int) <= position)) (PreH38 : (position <= known)) (PreH39 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH40 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH41 : ((0 : Int) <= tmp)) (PreH42 : (tmp <= m1)) (PreH43 : ((tmp = m1) -> (((position + ne_len) <= known) ∧ (( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((hayoff + position) + m1))) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))))) ,
  (ucharArray.full base length bytes)
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "m1" ) )) # UInt64 |-> (m1))
  ** ((( &( "search_end" ) )) # Ptr |-> (search_end))
  ** ((( &( "shift1" ) )) # UInt64 |-> (shift1))
  ** ((( &( "offset" ) )) # UInt64 |-> (offset))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
  ** ((( &( "tmp" ) )) # UInt64 |-> (tmp))
|--
  “ (8 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 8) ”

noncomputable def horspool_memmem_refinement_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (offset >= 8)) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + ((-base) * sizeof(UCHAR))) needleoff m1 retval_2)) (PreH4 : (INT_MIN <= retval_2)) (PreH5 : (retval_2 <= INT_MAX)) (PreH6 : (retval = (0 : Int))) (PreH7 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + (((-base) + offset) * sizeof(UCHAR))) (needleoff + offset) 8 retval)) (PreH8 : (INT_MIN <= retval)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (m1 >= 15)) (PreH11 : (tmp >= m1)) (PreH12 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH13 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH14 : ((0 : Int) < base)) (PreH15 : ((base + length) <= UINT_MAX)) (PreH16 : ((0 : Int) <= hayoff)) (PreH17 : ((0 : Int) <= needleoff)) (PreH18 : (3 <= ne_len)) (PreH19 : (ne_len <= 256)) (PreH20 : (ne_len <= hs_len)) (PreH21 : (hs_len <= known)) (PreH22 : (known <= haylen)) (PreH23 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH24 : ((hayoff + haylen) < length)) (PreH25 : ((needleoff + ne_len) <= length)) (PreH26 : (length <= INT_MAX)) (PreH27 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH28 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH29 : (ne = needle)) (PreH30 : (m1 = (ne_len - 1))) (PreH31 : (2 <= m1)) (PreH32 : (m1 <= 255)) (PreH33 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH34 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH35 : (1 <= shift1)) (PreH36 : (shift1 <= m1)) (PreH37 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH38 : ((0 : Int) <= position)) (PreH39 : (position <= known)) (PreH40 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH41 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH42 : ((0 : Int) <= tmp)) (PreH43 : (tmp <= m1)) (PreH44 : ((tmp = m1) -> (((position + ne_len) <= known) ∧ (( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((hayoff + position) + m1))) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))))) ,
  (ucharArray.full base length bytes)
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "m1" ) )) # UInt64 |-> (m1))
  ** ((( &( "search_end" ) )) # Ptr |-> (search_end))
  ** ((( &( "shift1" ) )) # UInt64 |-> (shift1))
  ** ((( &( "offset" ) )) # UInt64 |-> (offset))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
  ** ((( &( "tmp" ) )) # UInt64 |-> (tmp))
|--
  “ (8 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 8) ”

noncomputable def horspool_memmem_refinement_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (offset < 8)) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + ((-base) * sizeof(UCHAR))) needleoff m1 retval_2)) (PreH4 : (INT_MIN <= retval_2)) (PreH5 : (retval_2 <= INT_MAX)) (PreH6 : (retval = (0 : Int))) (PreH7 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + (((-base) + offset) * sizeof(UCHAR))) (needleoff + offset) 8 retval)) (PreH8 : (INT_MIN <= retval)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (m1 >= 15)) (PreH11 : (tmp >= m1)) (PreH12 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH13 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH14 : ((0 : Int) < base)) (PreH15 : ((base + length) <= UINT_MAX)) (PreH16 : ((0 : Int) <= hayoff)) (PreH17 : ((0 : Int) <= needleoff)) (PreH18 : (3 <= ne_len)) (PreH19 : (ne_len <= 256)) (PreH20 : (ne_len <= hs_len)) (PreH21 : (hs_len <= known)) (PreH22 : (known <= haylen)) (PreH23 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH24 : ((hayoff + haylen) < length)) (PreH25 : ((needleoff + ne_len) <= length)) (PreH26 : (length <= INT_MAX)) (PreH27 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH28 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH29 : (ne = needle)) (PreH30 : (m1 = (ne_len - 1))) (PreH31 : (2 <= m1)) (PreH32 : (m1 <= 255)) (PreH33 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH34 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH35 : (1 <= shift1)) (PreH36 : (shift1 <= m1)) (PreH37 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH38 : ((0 : Int) <= position)) (PreH39 : (position <= known)) (PreH40 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH41 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH42 : ((0 : Int) <= tmp)) (PreH43 : (tmp <= m1)) (PreH44 : ((tmp = m1) -> (((position + ne_len) <= known) ∧ (( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((hayoff + position) + m1))) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))))) ,
  (ucharArray.full base length bytes)
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "m1" ) )) # UInt64 |-> (m1))
  ** ((( &( "search_end" ) )) # Ptr |-> (search_end))
  ** ((( &( "shift1" ) )) # UInt64 |-> (shift1))
  ** ((( &( "offset" ) )) # UInt64 |-> (offset))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
  ** ((( &( "tmp" ) )) # UInt64 |-> (tmp))
|--
  “ (8 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 8) ”

noncomputable def horspool_memmem_refinement_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (retval : Int) ,
forall (PreH1 : (retval = (( &( "shift" ) ) + ((0 : Int) * sizeof(UCHAR))))) (PreH2 : (hs_len >= ne_len)) (PreH3 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH4 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH5 : ((0 : Int) < base)) (PreH6 : ((base + length) <= UINT_MAX)) (PreH7 : ((0 : Int) <= hayoff)) (PreH8 : ((0 : Int) <= needleoff)) (PreH9 : (ne_len <= hs_len)) (PreH10 : (hs_len <= haylen)) (PreH11 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH12 : (3 <= ne_len)) (PreH13 : (ne_len <= 256)) (PreH14 : ((hayoff + haylen) < length)) (PreH15 : ((needleoff + ne_len) <= length)) (PreH16 : (length <= INT_MAX)) (PreH17 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH18 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((0 : Int))) X)) ,
  (ucharArray.full ( &( "shift" ) ) 256 ((@repeat_Z Int) ((0 : Int)) (256)))
  ** (ucharArray.full base length bytes)
|--
  “ (haystack = (base + (hayoff * sizeof(UCHAR)))) ” &&
  “ (needle = (base + (needleoff * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ((0 : Int) <= hayoff) ” &&
  “ ((0 : Int) <= needleoff) ” &&
  “ (3 <= ne_len) ” &&
  “ (ne_len <= 256) ” &&
  “ (ne_len <= hs_len) ” &&
  “ (hs_len <= haylen) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen) ” &&
  “ ((hayoff + haylen) < length) ” &&
  “ ((needleoff + ne_len) <= length) ” &&
  “ (length <= INT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((0 : Int))) X) ” &&
  “ (needle = needle) ” &&
  “ ((ne_len - 1) = (ne_len - 1)) ” &&
  “ (2 <= (ne_len - 1)) ” &&
  “ ((ne_len - 1) <= 255) ” &&
  “ ((haystack + ((hs_len + (-ne_len)) * sizeof(UCHAR))) = (haystack + (((hs_len - ne_len) * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ (haystack = haystack) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ((0 : Int) = (0 : Int)) ”
  &&  (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 ((@repeat_Z Int) ((0 : Int)) (256)))

noncomputable def horspool_memmem_refinement_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (ne : Int) (m1 : Int) (search_end : Int) (hs : Int) (offset : Int) (tmp : Int) (shift1 : Int) ,
forall (PreH1 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH2 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH3 : ((0 : Int) < base)) (PreH4 : ((base + length) <= UINT_MAX)) (PreH5 : ((0 : Int) <= hayoff)) (PreH6 : ((0 : Int) <= needleoff)) (PreH7 : (3 <= ne_len)) (PreH8 : (ne_len <= 256)) (PreH9 : (ne_len <= hs_len)) (PreH10 : (hs_len <= haylen)) (PreH11 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH12 : ((hayoff + haylen) < length)) (PreH13 : ((needleoff + ne_len) <= length)) (PreH14 : (length <= INT_MAX)) (PreH15 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH16 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((0 : Int))) X)) (PreH17 : (ne = needle)) (PreH18 : (m1 = (ne_len - 1))) (PreH19 : (2 <= m1)) (PreH20 : (m1 <= 255)) (PreH21 : (search_end = (haystack + (((hs_len - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH22 : (hs = haystack)) (PreH23 : (offset = (0 : Int))) (PreH24 : (tmp = (0 : Int))) (PreH25 : (shift1 = (0 : Int))) ,
  (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 ((@repeat_Z Int) ((0 : Int)) (256)))
|--
  EX table : (List Int),
  “ (haystack = (base + (hayoff * sizeof(UCHAR)))) ” &&
  “ (needle = (base + (needleoff * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ((0 : Int) <= hayoff) ” &&
  “ ((0 : Int) <= needleoff) ” &&
  “ (3 <= ne_len) ” &&
  “ (ne_len <= 256) ” &&
  “ (ne_len <= hs_len) ” &&
  “ (hs_len <= haylen) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen) ” &&
  “ ((hayoff + haylen) < length) ” &&
  “ ((needleoff + ne_len) <= length) ” &&
  “ (length <= INT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((0 : Int))) X) ” &&
  “ (ne = needle) ” &&
  “ (m1 = (ne_len - 1)) ” &&
  “ (2 <= m1) ” &&
  “ (m1 <= 255) ” &&
  “ (search_end = (haystack + (((hs_len - ne_len) * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ (hs = haystack) ” &&
  “ (offset = (0 : Int)) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= m1) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_prefix  bytes needleoff 1 table) ” &&
  “ (tmp = (0 : Int)) ” &&
  “ (shift1 = (0 : Int)) ”
  &&  (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (ne : Int) (m1 : Int) (search_end : Int) (hs : Int) (offset : Int) (tmp : Int) (shift1 : Int) ,
forall (PreH1 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH2 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH3 : ((0 : Int) < base)) (PreH4 : ((base + length) <= UINT_MAX)) (PreH5 : ((0 : Int) <= hayoff)) (PreH6 : ((0 : Int) <= needleoff)) (PreH7 : (3 <= ne_len)) (PreH8 : (ne_len <= 256)) (PreH9 : (ne_len <= hs_len)) (PreH10 : (hs_len <= haylen)) (PreH11 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH12 : ((hayoff + haylen) < length)) (PreH13 : ((needleoff + ne_len) <= length)) (PreH14 : (length <= INT_MAX)) (PreH15 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH16 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((0 : Int))) X)) (PreH17 : (ne = needle)) (PreH18 : (m1 = (ne_len - 1))) (PreH19 : (2 <= m1)) (PreH20 : (m1 <= 255)) (PreH21 : (search_end = (haystack + (((hs_len - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH22 : (hs = haystack)) (PreH23 : (offset = (0 : Int))) (PreH24 : (tmp = (0 : Int))) (PreH25 : (shift1 = (0 : Int))) ,
  TT && emp 
|--
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_prefix  bytes needleoff 1 ((@repeat_Z Int) ((0 : Int)) (256))) ”
  &&  emp
)

noncomputable def horspool_memmem_refinement_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (ne : Int) (m1 : Int) (search_end : Int) (hs : Int) (offset : Int) (tmp : Int) (shift1 : Int) ,
forall (PreH1 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH2 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH3 : ((0 : Int) < base)) (PreH4 : ((base + length) <= UINT_MAX)) (PreH5 : ((0 : Int) <= hayoff)) (PreH6 : ((0 : Int) <= needleoff)) (PreH7 : (3 <= ne_len)) (PreH8 : (ne_len <= 256)) (PreH9 : (ne_len <= hs_len)) (PreH10 : (hs_len <= haylen)) (PreH11 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH12 : ((hayoff + haylen) < length)) (PreH13 : ((needleoff + ne_len) <= length)) (PreH14 : (length <= INT_MAX)) (PreH15 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH16 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((0 : Int))) X)) (PreH17 : (ne = needle)) (PreH18 : (m1 = (ne_len - 1))) (PreH19 : (2 <= m1)) (PreH20 : (m1 <= 255)) (PreH21 : (search_end = (haystack + (((hs_len - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH22 : (hs = haystack)) (PreH23 : (offset = (0 : Int))) (PreH24 : (tmp = (0 : Int))) (PreH25 : (shift1 = (0 : Int))) ,
  ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_prefix  bytes needleoff 1 ((@repeat_Z Int) ((0 : Int)) (256)))

noncomputable def horspool_memmem_refinement_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (ne : Int) (m1 : Int) (search_end : Int) (hs : Int) (offset : Int) (i : Int) (tmp : Int) (shift1 : Int) (retval : Int) ,
forall (PreH1 : (retval = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + i))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 256)) (PreH4 : (i < m1)) (PreH5 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH6 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH7 : ((0 : Int) < base)) (PreH8 : ((base + length) <= UINT_MAX)) (PreH9 : ((0 : Int) <= hayoff)) (PreH10 : ((0 : Int) <= needleoff)) (PreH11 : (3 <= ne_len)) (PreH12 : (ne_len <= 256)) (PreH13 : (ne_len <= hs_len)) (PreH14 : (hs_len <= haylen)) (PreH15 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH16 : ((hayoff + haylen) < length)) (PreH17 : ((needleoff + ne_len) <= length)) (PreH18 : (length <= INT_MAX)) (PreH19 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH20 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((0 : Int))) X)) (PreH21 : (ne = needle)) (PreH22 : (m1 = (ne_len - 1))) (PreH23 : (2 <= m1)) (PreH24 : (m1 <= 255)) (PreH25 : (search_end = (haystack + (((hs_len - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH26 : (hs = haystack)) (PreH27 : (offset = (0 : Int))) (PreH28 : (1 <= i)) (PreH29 : (i <= m1)) (PreH30 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_prefix  bytes needleoff i table)) (PreH31 : (tmp = (0 : Int))) (PreH32 : (shift1 = (0 : Int))) ,
  (ucharArray.full ( &( "shift" ) ) 256 ((@replace_Znth Int) (retval) (i) (table)))
  ** (ucharArray.full base length bytes)
|--
  EX table_2 : (List Int),
  “ (haystack = (base + (hayoff * sizeof(UCHAR)))) ” &&
  “ (needle = (base + (needleoff * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ((0 : Int) <= hayoff) ” &&
  “ ((0 : Int) <= needleoff) ” &&
  “ (3 <= ne_len) ” &&
  “ (ne_len <= 256) ” &&
  “ (ne_len <= hs_len) ” &&
  “ (hs_len <= haylen) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen) ” &&
  “ ((hayoff + haylen) < length) ” &&
  “ ((needleoff + ne_len) <= length) ” &&
  “ (length <= INT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((0 : Int))) X) ” &&
  “ (ne = needle) ” &&
  “ (m1 = (ne_len - 1)) ” &&
  “ (2 <= m1) ” &&
  “ (m1 <= 255) ” &&
  “ (search_end = (haystack + (((hs_len - ne_len) * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ (hs = haystack) ” &&
  “ (offset = (0 : Int)) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= m1) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_prefix  bytes needleoff (i + 1) table_2) ” &&
  “ (tmp = (0 : Int)) ” &&
  “ (shift1 = (0 : Int)) ”
  &&  (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table_2)
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (ne : Int) (m1 : Int) (search_end : Int) (hs : Int) (offset : Int) (i : Int) (tmp : Int) (shift1 : Int) (retval : Int) ,
forall (PreH1 : (retval = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + i))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 256)) (PreH4 : (i < m1)) (PreH5 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH6 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH7 : ((0 : Int) < base)) (PreH8 : ((base + length) <= UINT_MAX)) (PreH9 : ((0 : Int) <= hayoff)) (PreH10 : ((0 : Int) <= needleoff)) (PreH11 : (3 <= ne_len)) (PreH12 : (ne_len <= 256)) (PreH13 : (ne_len <= hs_len)) (PreH14 : (hs_len <= haylen)) (PreH15 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH16 : ((hayoff + haylen) < length)) (PreH17 : ((needleoff + ne_len) <= length)) (PreH18 : (length <= INT_MAX)) (PreH19 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH20 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((0 : Int))) X)) (PreH21 : (ne = needle)) (PreH22 : (m1 = (ne_len - 1))) (PreH23 : (2 <= m1)) (PreH24 : (m1 <= 255)) (PreH25 : (search_end = (haystack + (((hs_len - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH26 : (hs = haystack)) (PreH27 : (offset = (0 : Int))) (PreH28 : (1 <= i)) (PreH29 : (i <= m1)) (PreH30 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_prefix  bytes needleoff i table)) (PreH31 : (tmp = (0 : Int))) (PreH32 : (shift1 = (0 : Int))) ,
  TT && emp 
|--
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_prefix  bytes needleoff (i + 1) ((@replace_Znth Int) (retval) (i) (table))) ”
  &&  emp
)

noncomputable def horspool_memmem_refinement_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (ne : Int) (m1 : Int) (search_end : Int) (hs : Int) (offset : Int) (i : Int) (tmp : Int) (shift1 : Int) (retval : Int) ,
forall (PreH1 : (retval = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + i))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 256)) (PreH4 : (i < m1)) (PreH5 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH6 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH7 : ((0 : Int) < base)) (PreH8 : ((base + length) <= UINT_MAX)) (PreH9 : ((0 : Int) <= hayoff)) (PreH10 : ((0 : Int) <= needleoff)) (PreH11 : (3 <= ne_len)) (PreH12 : (ne_len <= 256)) (PreH13 : (ne_len <= hs_len)) (PreH14 : (hs_len <= haylen)) (PreH15 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH16 : ((hayoff + haylen) < length)) (PreH17 : ((needleoff + ne_len) <= length)) (PreH18 : (length <= INT_MAX)) (PreH19 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH20 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((0 : Int))) X)) (PreH21 : (ne = needle)) (PreH22 : (m1 = (ne_len - 1))) (PreH23 : (2 <= m1)) (PreH24 : (m1 <= 255)) (PreH25 : (search_end = (haystack + (((hs_len - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH26 : (hs = haystack)) (PreH27 : (offset = (0 : Int))) (PreH28 : (1 <= i)) (PreH29 : (i <= m1)) (PreH30 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_prefix  bytes needleoff i table)) (PreH31 : (tmp = (0 : Int))) (PreH32 : (shift1 = (0 : Int))) ,
  ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_prefix  bytes needleoff (i + 1) ((@replace_Znth Int) (retval) (i) (table)))

noncomputable def horspool_memmem_refinement_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (ne : Int) (m1 : Int) (search_end : Int) (hs : Int) (offset : Int) (i : Int) (tmp : Int) (shift1 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))) (PreH5 : ((0 : Int) <= retval)) (PreH6 : (retval < 256)) (PreH7 : (i >= m1)) (PreH8 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH9 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH10 : ((0 : Int) < base)) (PreH11 : ((base + length) <= UINT_MAX)) (PreH12 : ((0 : Int) <= hayoff)) (PreH13 : ((0 : Int) <= needleoff)) (PreH14 : (3 <= ne_len)) (PreH15 : (ne_len <= 256)) (PreH16 : (ne_len <= hs_len)) (PreH17 : (hs_len <= haylen)) (PreH18 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH19 : ((hayoff + haylen) < length)) (PreH20 : ((needleoff + ne_len) <= length)) (PreH21 : (length <= INT_MAX)) (PreH22 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH23 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((0 : Int))) X)) (PreH24 : (ne = needle)) (PreH25 : (m1 = (ne_len - 1))) (PreH26 : (2 <= m1)) (PreH27 : (m1 <= 255)) (PreH28 : (search_end = (haystack + (((hs_len - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH29 : (hs = haystack)) (PreH30 : (offset = (0 : Int))) (PreH31 : (1 <= i)) (PreH32 : (i <= m1)) (PreH33 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_prefix  bytes needleoff i table)) (PreH34 : (tmp = (0 : Int))) (PreH35 : (shift1 = (0 : Int))) ,
  (ucharArray.full ( &( "shift" ) ) 256 ((@replace_Znth Int) (retval_2) (m1) (table)))
  ** (ucharArray.full base length bytes)
|--
  EX table_2 : (List Int), EX position : Int, EX known : Int,
  “ (haystack = (base + (hayoff * sizeof(UCHAR)))) ” &&
  “ (needle = (base + (needleoff * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ((0 : Int) <= hayoff) ” &&
  “ ((0 : Int) <= needleoff) ” &&
  “ (3 <= ne_len) ” &&
  “ (ne_len <= 256) ” &&
  “ (ne_len <= hs_len) ” &&
  “ (hs_len <= known) ” &&
  “ (known <= haylen) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen) ” &&
  “ ((hayoff + haylen) < length) ” &&
  “ ((needleoff + ne_len) <= length) ” &&
  “ (length <= INT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X) ” &&
  “ (ne = needle) ” &&
  “ (m1 = (ne_len - 1)) ” &&
  “ (2 <= m1) ” &&
  “ (m1 <= 255) ” &&
  “ (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table_2 (unsigned_last_nbits ((m1 - (unsigned_last_nbits ((Znth retval table (0 : Int))) (64)))) (64))) ” &&
  “ (1 <= (unsigned_last_nbits ((m1 - (unsigned_last_nbits ((Znth retval table (0 : Int))) (64)))) (64))) ” &&
  “ ((unsigned_last_nbits ((m1 - (unsigned_last_nbits ((Znth retval table (0 : Int))) (64)))) (64)) <= m1) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset) ” &&
  “ ((0 : Int) <= position) ” &&
  “ (position <= known) ” &&
  “ (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position) ” &&
  “ ((0 : Int) <= tmp) ” &&
  “ (tmp <= m1) ”
  &&  (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table_2)
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (ne : Int) (m1 : Int) (search_end : Int) (hs : Int) (offset : Int) (i : Int) (tmp : Int) (shift1 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))) (PreH5 : ((0 : Int) <= retval)) (PreH6 : (retval < 256)) (PreH7 : (i >= m1)) (PreH8 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH9 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH10 : ((0 : Int) < base)) (PreH11 : ((base + length) <= UINT_MAX)) (PreH12 : ((0 : Int) <= hayoff)) (PreH13 : ((0 : Int) <= needleoff)) (PreH14 : (3 <= ne_len)) (PreH15 : (ne_len <= 256)) (PreH16 : (ne_len <= hs_len)) (PreH17 : (hs_len <= haylen)) (PreH18 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH19 : ((hayoff + haylen) < length)) (PreH20 : ((needleoff + ne_len) <= length)) (PreH21 : (length <= INT_MAX)) (PreH22 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH23 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((0 : Int))) X)) (PreH24 : (ne = needle)) (PreH25 : (m1 = (ne_len - 1))) (PreH26 : (2 <= m1)) (PreH27 : (m1 <= 255)) (PreH28 : (search_end = (haystack + (((hs_len - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH29 : (hs = haystack)) (PreH30 : (offset = (0 : Int))) (PreH31 : (1 <= i)) (PreH32 : (i <= m1)) (PreH33 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_prefix  bytes needleoff i table)) (PreH34 : (tmp = (0 : Int))) (PreH35 : (shift1 = (0 : Int))) ,
  TT && emp 
|--
  EX position : Int, EX known : Int,
  “ (hs_len <= known) ” &&
  “ (known <= haylen) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X) ” &&
  “ ((haystack + (((hs_len - ne_len) * sizeof(UCHAR)) * sizeof(PTR))) = ((base + (hayoff * sizeof(UCHAR))) + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len ((@replace_Znth Int) (( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + (ne_len - 1))))) ((ne_len - 1)) (table)) (unsigned_last_nbits (((ne_len - 1) - (unsigned_last_nbits ((Znth ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + (ne_len - 1)))) table (0 : Int))) (64)))) (64))) ” &&
  “ (1 <= (unsigned_last_nbits (((ne_len - 1) - (unsigned_last_nbits ((Znth ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + (ne_len - 1)))) table (0 : Int))) (64)))) (64))) ” &&
  “ ((unsigned_last_nbits (((ne_len - 1) - (unsigned_last_nbits ((Znth ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + (ne_len - 1)))) table (0 : Int))) (64)))) (64)) <= (ne_len - 1)) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  (ne_len - 1) (0 : Int)) ” &&
  “ ((0 : Int) <= position) ” &&
  “ (position <= known) ” &&
  “ (haystack = ((base + (hayoff * sizeof(UCHAR))) + ((position * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (ne_len - 1)) ”
  &&  emp
)

noncomputable def horspool_memmem_refinement_entail_wit_5_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) (retval : Int) ,
forall (PreH1 : (hs <= (search_end + (retval * sizeof(UCHAR))))) (PreH2 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_probe_result  haylen (search_end + (((m1 + 1) + (-haystack)) * sizeof(UCHAR))) 2048 retval)) (PreH3 : (hs > search_end)) (PreH4 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH5 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH6 : ((0 : Int) < base)) (PreH7 : ((base + length) <= UINT_MAX)) (PreH8 : ((0 : Int) <= hayoff)) (PreH9 : ((0 : Int) <= needleoff)) (PreH10 : (3 <= ne_len)) (PreH11 : (ne_len <= 256)) (PreH12 : (ne_len <= hs_len)) (PreH13 : (hs_len <= known)) (PreH14 : (known <= haylen)) (PreH15 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH16 : ((hayoff + haylen) < length)) (PreH17 : ((needleoff + ne_len) <= length)) (PreH18 : (length <= INT_MAX)) (PreH19 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH20 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH21 : (ne = needle)) (PreH22 : (m1 = (ne_len - 1))) (PreH23 : (2 <= m1)) (PreH24 : (m1 <= 255)) (PreH25 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH26 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH27 : (1 <= shift1)) (PreH28 : (shift1 <= m1)) (PreH29 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH30 : ((0 : Int) <= position)) (PreH31 : (position <= known)) (PreH32 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH33 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH34 : ((0 : Int) <= tmp)) (PreH35 : (tmp <= m1)) ,
  (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
|--
  EX table_2 : (List Int), EX position_2 : Int, EX known_2 : Int,
  “ (haystack = (base + (hayoff * sizeof(UCHAR)))) ” &&
  “ (needle = (base + (needleoff * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ((0 : Int) <= hayoff) ” &&
  “ ((0 : Int) <= needleoff) ” &&
  “ (3 <= ne_len) ” &&
  “ (ne_len <= 256) ” &&
  “ (ne_len <= hs_len) ” &&
  “ (hs_len <= known_2) ” &&
  “ (known_2 <= haylen) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen) ” &&
  “ ((hayoff + haylen) < length) ” &&
  “ ((needleoff + ne_len) <= length) ” &&
  “ (length <= INT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position_2)) X) ” &&
  “ (ne = needle) ” &&
  “ (m1 = (ne_len - 1)) ” &&
  “ (2 <= m1) ” &&
  “ (m1 <= 255) ” &&
  “ ((search_end + (retval * sizeof(UCHAR))) = (haystack + (((known_2 - ne_len) * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table_2 shift1) ” &&
  “ (1 <= shift1) ” &&
  “ (shift1 <= m1) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset) ” &&
  “ ((0 : Int) <= position_2) ” &&
  “ ((position_2 + ne_len) <= known_2) ” &&
  “ (hs = (haystack + ((position_2 * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position_2) ” &&
  “ ((0 : Int) <= tmp) ” &&
  “ (tmp <= m1) ”
  &&  (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table_2)
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) (retval : Int) ,
forall (PreH1 : (hs <= (search_end + (retval * sizeof(UCHAR))))) (PreH2 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_probe_result  haylen (search_end + (((m1 + 1) + (-haystack)) * sizeof(UCHAR))) 2048 retval)) (PreH3 : (hs > search_end)) (PreH4 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH5 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH6 : ((0 : Int) < base)) (PreH7 : ((base + length) <= UINT_MAX)) (PreH8 : ((0 : Int) <= hayoff)) (PreH9 : ((0 : Int) <= needleoff)) (PreH10 : (3 <= ne_len)) (PreH11 : (ne_len <= 256)) (PreH12 : (ne_len <= hs_len)) (PreH13 : (hs_len <= known)) (PreH14 : (known <= haylen)) (PreH15 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH16 : ((hayoff + haylen) < length)) (PreH17 : ((needleoff + ne_len) <= length)) (PreH18 : (length <= INT_MAX)) (PreH19 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH20 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH21 : (ne = needle)) (PreH22 : (m1 = (ne_len - 1))) (PreH23 : (2 <= m1)) (PreH24 : (m1 <= 255)) (PreH25 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH26 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH27 : (1 <= shift1)) (PreH28 : (shift1 <= m1)) (PreH29 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH30 : ((0 : Int) <= position)) (PreH31 : (position <= known)) (PreH32 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH33 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH34 : ((0 : Int) <= tmp)) (PreH35 : (tmp <= m1)) ,
  TT && emp 
|--
  EX position_2 : Int, EX known_2 : Int,
  “ (hs_len <= known_2) ” &&
  “ (known_2 <= haylen) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position_2)) X) ” &&
  “ (((haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))) + (retval * sizeof(UCHAR))) = ((base + (hayoff * sizeof(UCHAR))) + (((known_2 - ne_len) * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ((0 : Int) <= position_2) ” &&
  “ ((position_2 + ne_len) <= known_2) ” &&
  “ ((haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))) = ((base + (hayoff * sizeof(UCHAR))) + ((position_2 * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position_2) ”
  &&  emp
)

noncomputable def horspool_memmem_refinement_entail_wit_5_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) ,
forall (PreH1 : (hs <= search_end)) (PreH2 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH3 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH4 : ((0 : Int) < base)) (PreH5 : ((base + length) <= UINT_MAX)) (PreH6 : ((0 : Int) <= hayoff)) (PreH7 : ((0 : Int) <= needleoff)) (PreH8 : (3 <= ne_len)) (PreH9 : (ne_len <= 256)) (PreH10 : (ne_len <= hs_len)) (PreH11 : (hs_len <= known)) (PreH12 : (known <= haylen)) (PreH13 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH14 : ((hayoff + haylen) < length)) (PreH15 : ((needleoff + ne_len) <= length)) (PreH16 : (length <= INT_MAX)) (PreH17 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH18 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH19 : (ne = needle)) (PreH20 : (m1 = (ne_len - 1))) (PreH21 : (2 <= m1)) (PreH22 : (m1 <= 255)) (PreH23 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH24 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH25 : (1 <= shift1)) (PreH26 : (shift1 <= m1)) (PreH27 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH28 : ((0 : Int) <= position)) (PreH29 : (position <= known)) (PreH30 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH31 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH32 : ((0 : Int) <= tmp)) (PreH33 : (tmp <= m1)) ,
  (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
|--
  EX table_2 : (List Int), EX position_2 : Int, EX known_2 : Int,
  “ (haystack = (base + (hayoff * sizeof(UCHAR)))) ” &&
  “ (needle = (base + (needleoff * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ((0 : Int) <= hayoff) ” &&
  “ ((0 : Int) <= needleoff) ” &&
  “ (3 <= ne_len) ” &&
  “ (ne_len <= 256) ” &&
  “ (ne_len <= hs_len) ” &&
  “ (hs_len <= known_2) ” &&
  “ (known_2 <= haylen) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen) ” &&
  “ ((hayoff + haylen) < length) ” &&
  “ ((needleoff + ne_len) <= length) ” &&
  “ (length <= INT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position_2)) X) ” &&
  “ (ne = needle) ” &&
  “ (m1 = (ne_len - 1)) ” &&
  “ (2 <= m1) ” &&
  “ (m1 <= 255) ” &&
  “ (search_end = (haystack + (((known_2 - ne_len) * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table_2 shift1) ” &&
  “ (1 <= shift1) ” &&
  “ (shift1 <= m1) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset) ” &&
  “ ((0 : Int) <= position_2) ” &&
  “ ((position_2 + ne_len) <= known_2) ” &&
  “ (hs = (haystack + ((position_2 * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position_2) ” &&
  “ ((0 : Int) <= tmp) ” &&
  “ (tmp <= m1) ”
  &&  (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table_2)
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) ,
forall (PreH1 : (hs <= search_end)) (PreH2 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH3 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH4 : ((0 : Int) < base)) (PreH5 : ((base + length) <= UINT_MAX)) (PreH6 : ((0 : Int) <= hayoff)) (PreH7 : ((0 : Int) <= needleoff)) (PreH8 : (3 <= ne_len)) (PreH9 : (ne_len <= 256)) (PreH10 : (ne_len <= hs_len)) (PreH11 : (hs_len <= known)) (PreH12 : (known <= haylen)) (PreH13 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH14 : ((hayoff + haylen) < length)) (PreH15 : ((needleoff + ne_len) <= length)) (PreH16 : (length <= INT_MAX)) (PreH17 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH18 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH19 : (ne = needle)) (PreH20 : (m1 = (ne_len - 1))) (PreH21 : (2 <= m1)) (PreH22 : (m1 <= 255)) (PreH23 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH24 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH25 : (1 <= shift1)) (PreH26 : (shift1 <= m1)) (PreH27 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH28 : ((0 : Int) <= position)) (PreH29 : (position <= known)) (PreH30 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH31 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH32 : ((0 : Int) <= tmp)) (PreH33 : (tmp <= m1)) ,
  TT && emp 
|--
  EX position_2 : Int, EX known_2 : Int,
  “ (hs_len <= known_2) ” &&
  “ (known_2 <= haylen) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position_2)) X) ” &&
  “ ((haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))) = ((base + (hayoff * sizeof(UCHAR))) + (((known_2 - ne_len) * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ((0 : Int) <= position_2) ” &&
  “ ((position_2 + ne_len) <= known_2) ” &&
  “ ((haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))) = ((base + (hayoff * sizeof(UCHAR))) + ((position_2 * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position_2) ”
  &&  emp
)

noncomputable def horspool_memmem_refinement_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) ,
forall (PreH1 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH2 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH3 : ((0 : Int) < base)) (PreH4 : ((base + length) <= UINT_MAX)) (PreH5 : ((0 : Int) <= hayoff)) (PreH6 : ((0 : Int) <= needleoff)) (PreH7 : (3 <= ne_len)) (PreH8 : (ne_len <= 256)) (PreH9 : (ne_len <= hs_len)) (PreH10 : (hs_len <= known)) (PreH11 : (known <= haylen)) (PreH12 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH13 : ((hayoff + haylen) < length)) (PreH14 : ((needleoff + ne_len) <= length)) (PreH15 : (length <= INT_MAX)) (PreH16 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH17 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH18 : (ne = needle)) (PreH19 : (m1 = (ne_len - 1))) (PreH20 : (2 <= m1)) (PreH21 : (m1 <= 255)) (PreH22 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH23 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH24 : (1 <= shift1)) (PreH25 : (shift1 <= m1)) (PreH26 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH27 : ((0 : Int) <= position)) (PreH28 : ((position + ne_len) <= known)) (PreH29 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH30 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH31 : ((0 : Int) <= tmp)) (PreH32 : (tmp <= m1)) ,
  (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
|--
  EX table_2 : (List Int), EX position_2 : Int, EX known_2 : Int,
  “ (haystack = (base + (hayoff * sizeof(UCHAR)))) ” &&
  “ (needle = (base + (needleoff * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ((0 : Int) <= hayoff) ” &&
  “ ((0 : Int) <= needleoff) ” &&
  “ (3 <= ne_len) ” &&
  “ (ne_len <= 256) ” &&
  “ (ne_len <= hs_len) ” &&
  “ (hs_len <= known_2) ” &&
  “ (known_2 <= haylen) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen) ” &&
  “ ((hayoff + haylen) < length) ” &&
  “ ((needleoff + ne_len) <= length) ” &&
  “ (length <= INT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position_2 - m1))) X) ” &&
  “ (ne = needle) ” &&
  “ (m1 = (ne_len - 1)) ” &&
  “ (2 <= m1) ” &&
  “ (m1 <= 255) ” &&
  “ (search_end = (haystack + (((known_2 - ne_len) * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table_2 shift1) ” &&
  “ (1 <= shift1) ” &&
  “ (shift1 <= m1) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset) ” &&
  “ (m1 <= position_2) ” &&
  “ (position_2 < known_2) ” &&
  “ ((hs + (m1 * sizeof(UCHAR))) = (haystack + ((position_2 * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len (position_2 - m1)) ” &&
  “ ((0 : Int) <= tmp) ” &&
  “ (tmp <= m1) ”
  &&  (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table_2)
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) ,
forall (PreH1 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH2 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH3 : ((0 : Int) < base)) (PreH4 : ((base + length) <= UINT_MAX)) (PreH5 : ((0 : Int) <= hayoff)) (PreH6 : ((0 : Int) <= needleoff)) (PreH7 : (3 <= ne_len)) (PreH8 : (ne_len <= 256)) (PreH9 : (ne_len <= hs_len)) (PreH10 : (hs_len <= known)) (PreH11 : (known <= haylen)) (PreH12 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH13 : ((hayoff + haylen) < length)) (PreH14 : ((needleoff + ne_len) <= length)) (PreH15 : (length <= INT_MAX)) (PreH16 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH17 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH18 : (ne = needle)) (PreH19 : (m1 = (ne_len - 1))) (PreH20 : (2 <= m1)) (PreH21 : (m1 <= 255)) (PreH22 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH23 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH24 : (1 <= shift1)) (PreH25 : (shift1 <= m1)) (PreH26 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH27 : ((0 : Int) <= position)) (PreH28 : ((position + ne_len) <= known)) (PreH29 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH30 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH31 : ((0 : Int) <= tmp)) (PreH32 : (tmp <= m1)) ,
  TT && emp 
|--
  EX position_2 : Int, EX known_2 : Int,
  “ (hs_len <= known_2) ” &&
  “ (known_2 <= haylen) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position_2 - (ne_len - 1)))) X) ” &&
  “ ((haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))) = ((base + (hayoff * sizeof(UCHAR))) + (((known_2 - ne_len) * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ((ne_len - 1) <= position_2) ” &&
  “ (position_2 < known_2) ” &&
  “ (((haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))) + ((ne_len - 1) * sizeof(UCHAR))) = ((base + (hayoff * sizeof(UCHAR))) + ((position_2 * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len (position_2 - (ne_len - 1))) ”
  &&  emp
)

noncomputable def horspool_memmem_refinement_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (m1 : Int) (ne : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) ,
forall (PreH1 : (hs <= search_end)) (PreH2 : (tmp = (0 : Int))) (PreH3 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH4 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH5 : ((0 : Int) < base)) (PreH6 : ((base + length) <= UINT_MAX)) (PreH7 : ((0 : Int) <= hayoff)) (PreH8 : ((0 : Int) <= needleoff)) (PreH9 : (3 <= ne_len)) (PreH10 : (ne_len <= 256)) (PreH11 : (ne_len <= hs_len)) (PreH12 : (hs_len <= known)) (PreH13 : (known <= haylen)) (PreH14 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH15 : ((hayoff + haylen) < length)) (PreH16 : ((needleoff + ne_len) <= length)) (PreH17 : (length <= INT_MAX)) (PreH18 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH19 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position - m1))) X)) (PreH20 : (ne = needle)) (PreH21 : (m1 = (ne_len - 1))) (PreH22 : (2 <= m1)) (PreH23 : (m1 <= 255)) (PreH24 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH25 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH26 : (1 <= shift1)) (PreH27 : (shift1 <= m1)) (PreH28 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH29 : (m1 <= position)) (PreH30 : (position < known)) (PreH31 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH32 : ((0 : Int) <= tmp)) (PreH33 : (tmp <= m1)) (PreH34 : (tmp = (Znth ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((hayoff + position))) table (0 : Int)))) (PreH35 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len (position - m1))) ,
  (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
|--
  EX table_2 : (List Int), EX position_2 : Int, EX known_2 : Int,
  “ (haystack = (base + (hayoff * sizeof(UCHAR)))) ” &&
  “ (needle = (base + (needleoff * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ((0 : Int) <= hayoff) ” &&
  “ ((0 : Int) <= needleoff) ” &&
  “ (3 <= ne_len) ” &&
  “ (ne_len <= 256) ” &&
  “ (ne_len <= hs_len) ” &&
  “ (hs_len <= known_2) ” &&
  “ (known_2 <= haylen) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen) ” &&
  “ ((hayoff + haylen) < length) ” &&
  “ ((needleoff + ne_len) <= length) ” &&
  “ (length <= INT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position_2 - m1))) X) ” &&
  “ (ne = needle) ” &&
  “ (m1 = (ne_len - 1)) ” &&
  “ (2 <= m1) ” &&
  “ (m1 <= 255) ” &&
  “ (search_end = (haystack + (((known_2 - ne_len) * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table_2 shift1) ” &&
  “ (1 <= shift1) ” &&
  “ (shift1 <= m1) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset) ” &&
  “ (m1 <= position_2) ” &&
  “ (position_2 < known_2) ” &&
  “ ((hs + (m1 * sizeof(UCHAR))) = (haystack + ((position_2 * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len (position_2 - m1)) ” &&
  “ ((0 : Int) <= tmp) ” &&
  “ (tmp <= m1) ”
  &&  (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table_2)
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (m1 : Int) (ne : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) ,
forall (PreH1 : (hs <= search_end)) (PreH2 : (tmp = (0 : Int))) (PreH3 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH4 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH5 : ((0 : Int) < base)) (PreH6 : ((base + length) <= UINT_MAX)) (PreH7 : ((0 : Int) <= hayoff)) (PreH8 : ((0 : Int) <= needleoff)) (PreH9 : (3 <= ne_len)) (PreH10 : (ne_len <= 256)) (PreH11 : (ne_len <= hs_len)) (PreH12 : (hs_len <= known)) (PreH13 : (known <= haylen)) (PreH14 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH15 : ((hayoff + haylen) < length)) (PreH16 : ((needleoff + ne_len) <= length)) (PreH17 : (length <= INT_MAX)) (PreH18 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH19 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position - m1))) X)) (PreH20 : (ne = needle)) (PreH21 : (m1 = (ne_len - 1))) (PreH22 : (2 <= m1)) (PreH23 : (m1 <= 255)) (PreH24 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH25 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH26 : (1 <= shift1)) (PreH27 : (shift1 <= m1)) (PreH28 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH29 : (m1 <= position)) (PreH30 : (position < known)) (PreH31 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH32 : ((0 : Int) <= tmp)) (PreH33 : (tmp <= m1)) (PreH34 : (tmp = (Znth ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((hayoff + position))) table (0 : Int)))) (PreH35 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len (position - m1))) ,
  TT && emp 
|--
  EX position_2 : Int, EX known_2 : Int,
  “ (hs_len <= known_2) ” &&
  “ (known_2 <= haylen) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position_2 - (ne_len - 1)))) X) ” &&
  “ ((haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))) = ((base + (hayoff * sizeof(UCHAR))) + (((known_2 - ne_len) * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ((ne_len - 1) <= position_2) ” &&
  “ (position_2 < known_2) ” &&
  “ (((haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))) + ((ne_len - 1) * sizeof(UCHAR))) = ((base + (hayoff * sizeof(UCHAR))) + ((position_2 * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len (position_2 - (ne_len - 1))) ”
  &&  emp
)

noncomputable def horspool_memmem_refinement_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (m1 : Int) (ne : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) (retval : Int) ,
forall (PreH1 : (retval = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((hs + ((-base) * sizeof(UCHAR))))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 256)) (PreH4 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH5 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH6 : ((0 : Int) < base)) (PreH7 : ((base + length) <= UINT_MAX)) (PreH8 : ((0 : Int) <= hayoff)) (PreH9 : ((0 : Int) <= needleoff)) (PreH10 : (3 <= ne_len)) (PreH11 : (ne_len <= 256)) (PreH12 : (ne_len <= hs_len)) (PreH13 : (hs_len <= known)) (PreH14 : (known <= haylen)) (PreH15 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH16 : ((hayoff + haylen) < length)) (PreH17 : ((needleoff + ne_len) <= length)) (PreH18 : (length <= INT_MAX)) (PreH19 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH20 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position - m1))) X)) (PreH21 : (ne = needle)) (PreH22 : (m1 = (ne_len - 1))) (PreH23 : (2 <= m1)) (PreH24 : (m1 <= 255)) (PreH25 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH26 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH27 : (1 <= shift1)) (PreH28 : (shift1 <= m1)) (PreH29 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH30 : (m1 <= position)) (PreH31 : (position < known)) (PreH32 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH33 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len (position - m1))) (PreH34 : ((0 : Int) <= tmp)) (PreH35 : (tmp <= m1)) ,
  (ucharArray.full ( &( "shift" ) ) 256 table)
  ** (ucharArray.full base length bytes)
|--
  EX table_2 : (List Int), EX position_2 : Int, EX known_2 : Int,
  “ (haystack = (base + (hayoff * sizeof(UCHAR)))) ” &&
  “ (needle = (base + (needleoff * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ((0 : Int) <= hayoff) ” &&
  “ ((0 : Int) <= needleoff) ” &&
  “ (3 <= ne_len) ” &&
  “ (ne_len <= 256) ” &&
  “ (ne_len <= hs_len) ” &&
  “ (hs_len <= known_2) ” &&
  “ (known_2 <= haylen) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen) ” &&
  “ ((hayoff + haylen) < length) ” &&
  “ ((needleoff + ne_len) <= length) ” &&
  “ (length <= INT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position_2 - m1))) X) ” &&
  “ (ne = needle) ” &&
  “ (m1 = (ne_len - 1)) ” &&
  “ (2 <= m1) ” &&
  “ (m1 <= 255) ” &&
  “ (search_end = (haystack + (((known_2 - ne_len) * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table_2 shift1) ” &&
  “ (1 <= shift1) ” &&
  “ (shift1 <= m1) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset) ” &&
  “ (m1 <= position_2) ” &&
  “ (position_2 < known_2) ” &&
  “ (hs = (haystack + ((position_2 * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ((0 : Int) <= (Znth retval table (0 : Int))) ” &&
  “ ((Znth retval table (0 : Int)) <= m1) ” &&
  “ ((Znth retval table (0 : Int)) = (Znth ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((hayoff + position_2))) table_2 (0 : Int))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len (position_2 - m1)) ”
  &&  (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table_2)
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (m1 : Int) (ne : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) (retval : Int) ,
forall (PreH1 : (retval = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((hs + ((-base) * sizeof(UCHAR))))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 256)) (PreH4 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH5 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH6 : ((0 : Int) < base)) (PreH7 : ((base + length) <= UINT_MAX)) (PreH8 : ((0 : Int) <= hayoff)) (PreH9 : ((0 : Int) <= needleoff)) (PreH10 : (3 <= ne_len)) (PreH11 : (ne_len <= 256)) (PreH12 : (ne_len <= hs_len)) (PreH13 : (hs_len <= known)) (PreH14 : (known <= haylen)) (PreH15 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH16 : ((hayoff + haylen) < length)) (PreH17 : ((needleoff + ne_len) <= length)) (PreH18 : (length <= INT_MAX)) (PreH19 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH20 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position - m1))) X)) (PreH21 : (ne = needle)) (PreH22 : (m1 = (ne_len - 1))) (PreH23 : (2 <= m1)) (PreH24 : (m1 <= 255)) (PreH25 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH26 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH27 : (1 <= shift1)) (PreH28 : (shift1 <= m1)) (PreH29 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH30 : (m1 <= position)) (PreH31 : (position < known)) (PreH32 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH33 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len (position - m1))) (PreH34 : ((0 : Int) <= tmp)) (PreH35 : (tmp <= m1)) ,
  TT && emp 
|--
  EX position_2 : Int, EX known_2 : Int,
  “ (hs_len <= known_2) ” &&
  “ (known_2 <= haylen) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position_2 - (ne_len - 1)))) X) ” &&
  “ ((haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))) = ((base + (hayoff * sizeof(UCHAR))) + (((known_2 - ne_len) * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ((ne_len - 1) <= position_2) ” &&
  “ (position_2 < known_2) ” &&
  “ ((haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))) = ((base + (hayoff * sizeof(UCHAR))) + ((position_2 * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ((0 : Int) <= (Znth ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))) + ((-base) * sizeof(UCHAR))))) table (0 : Int))) ” &&
  “ ((Znth ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))) + ((-base) * sizeof(UCHAR))))) table (0 : Int)) <= (ne_len - 1)) ” &&
  “ ((Znth ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))) + ((-base) * sizeof(UCHAR))))) table (0 : Int)) = (Znth ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((hayoff + position_2))) table (0 : Int))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len (position_2 - (ne_len - 1))) ”
  &&  emp
)

noncomputable def horspool_memmem_refinement_entail_wit_9_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (m1 : Int) (ne : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) ,
forall (PreH1 : (tmp ≠ (0 : Int))) (PreH2 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH3 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH4 : ((0 : Int) < base)) (PreH5 : ((base + length) <= UINT_MAX)) (PreH6 : ((0 : Int) <= hayoff)) (PreH7 : ((0 : Int) <= needleoff)) (PreH8 : (3 <= ne_len)) (PreH9 : (ne_len <= 256)) (PreH10 : (ne_len <= hs_len)) (PreH11 : (hs_len <= known)) (PreH12 : (known <= haylen)) (PreH13 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH14 : ((hayoff + haylen) < length)) (PreH15 : ((needleoff + ne_len) <= length)) (PreH16 : (length <= INT_MAX)) (PreH17 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH18 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position - m1))) X)) (PreH19 : (ne = needle)) (PreH20 : (m1 = (ne_len - 1))) (PreH21 : (2 <= m1)) (PreH22 : (m1 <= 255)) (PreH23 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH24 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH25 : (1 <= shift1)) (PreH26 : (shift1 <= m1)) (PreH27 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH28 : (m1 <= position)) (PreH29 : (position < known)) (PreH30 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH31 : ((0 : Int) <= tmp)) (PreH32 : (tmp <= m1)) (PreH33 : (tmp = (Znth ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((hayoff + position))) table (0 : Int)))) (PreH34 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len (position - m1))) ,
  (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
|--
  EX table_2 : (List Int), EX position_2 : Int, EX known_2 : Int,
  “ (haystack = (base + (hayoff * sizeof(UCHAR)))) ” &&
  “ (needle = (base + (needleoff * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ((0 : Int) <= hayoff) ” &&
  “ ((0 : Int) <= needleoff) ” &&
  “ (3 <= ne_len) ” &&
  “ (ne_len <= 256) ” &&
  “ (ne_len <= hs_len) ” &&
  “ (hs_len <= known_2) ” &&
  “ (known_2 <= haylen) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen) ” &&
  “ ((hayoff + haylen) < length) ” &&
  “ ((needleoff + ne_len) <= length) ” &&
  “ (length <= INT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position_2)) X) ” &&
  “ (ne = needle) ” &&
  “ (m1 = (ne_len - 1)) ” &&
  “ (2 <= m1) ” &&
  “ (m1 <= 255) ” &&
  “ (search_end = (haystack + (((known_2 - ne_len) * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table_2 shift1) ” &&
  “ (1 <= shift1) ” &&
  “ (shift1 <= m1) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset) ” &&
  “ ((0 : Int) <= position_2) ” &&
  “ (position_2 <= known_2) ” &&
  “ ((hs + ((-tmp) * sizeof(UCHAR))) = (haystack + ((position_2 * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position_2) ” &&
  “ ((0 : Int) <= tmp) ” &&
  “ (tmp <= m1) ” &&
  “ ((tmp = m1) -> (((position_2 + ne_len) <= known_2) ∧ (( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((hayoff + position_2) + m1))) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1)))))) ”
  &&  (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table_2)
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (m1 : Int) (ne : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) ,
forall (PreH1 : (tmp ≠ (0 : Int))) (PreH2 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH3 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH4 : ((0 : Int) < base)) (PreH5 : ((base + length) <= UINT_MAX)) (PreH6 : ((0 : Int) <= hayoff)) (PreH7 : ((0 : Int) <= needleoff)) (PreH8 : (3 <= ne_len)) (PreH9 : (ne_len <= 256)) (PreH10 : (ne_len <= hs_len)) (PreH11 : (hs_len <= known)) (PreH12 : (known <= haylen)) (PreH13 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH14 : ((hayoff + haylen) < length)) (PreH15 : ((needleoff + ne_len) <= length)) (PreH16 : (length <= INT_MAX)) (PreH17 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH18 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position - m1))) X)) (PreH19 : (ne = needle)) (PreH20 : (m1 = (ne_len - 1))) (PreH21 : (2 <= m1)) (PreH22 : (m1 <= 255)) (PreH23 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH24 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH25 : (1 <= shift1)) (PreH26 : (shift1 <= m1)) (PreH27 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH28 : (m1 <= position)) (PreH29 : (position < known)) (PreH30 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH31 : ((0 : Int) <= tmp)) (PreH32 : (tmp <= m1)) (PreH33 : (tmp = (Znth ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((hayoff + position))) table (0 : Int)))) (PreH34 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len (position - m1))) ,
  TT && emp 
|--
  EX position_2 : Int, EX known_2 : Int,
  “ (hs_len <= known_2) ” &&
  “ (known_2 <= haylen) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position_2)) X) ” &&
  “ ((haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))) = ((base + (hayoff * sizeof(UCHAR))) + (((known_2 - ne_len) * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ((0 : Int) <= position_2) ” &&
  “ (position_2 <= known_2) ” &&
  “ (((haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))) + ((-(Znth ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((hayoff + position))) table (0 : Int))) * sizeof(UCHAR))) = ((base + (hayoff * sizeof(UCHAR))) + ((position_2 * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position_2) ” &&
  “ (((Znth ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((hayoff + position))) table (0 : Int)) = (ne_len - 1)) -> (((position_2 + ne_len) <= known_2) ∧ (( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((hayoff + position_2) + (ne_len - 1)))) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + (ne_len - 1))))))) ”
  &&  emp
)

noncomputable def horspool_memmem_refinement_entail_wit_9_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (m1 : Int) (ne : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) ,
forall (PreH1 : (hs > search_end)) (PreH2 : (tmp = (0 : Int))) (PreH3 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH4 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH5 : ((0 : Int) < base)) (PreH6 : ((base + length) <= UINT_MAX)) (PreH7 : ((0 : Int) <= hayoff)) (PreH8 : ((0 : Int) <= needleoff)) (PreH9 : (3 <= ne_len)) (PreH10 : (ne_len <= 256)) (PreH11 : (ne_len <= hs_len)) (PreH12 : (hs_len <= known)) (PreH13 : (known <= haylen)) (PreH14 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH15 : ((hayoff + haylen) < length)) (PreH16 : ((needleoff + ne_len) <= length)) (PreH17 : (length <= INT_MAX)) (PreH18 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH19 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position - m1))) X)) (PreH20 : (ne = needle)) (PreH21 : (m1 = (ne_len - 1))) (PreH22 : (2 <= m1)) (PreH23 : (m1 <= 255)) (PreH24 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH25 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH26 : (1 <= shift1)) (PreH27 : (shift1 <= m1)) (PreH28 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH29 : (m1 <= position)) (PreH30 : (position < known)) (PreH31 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH32 : ((0 : Int) <= tmp)) (PreH33 : (tmp <= m1)) (PreH34 : (tmp = (Znth ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((hayoff + position))) table (0 : Int)))) (PreH35 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len (position - m1))) ,
  (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
|--
  EX table_2 : (List Int), EX position_2 : Int, EX known_2 : Int,
  “ (haystack = (base + (hayoff * sizeof(UCHAR)))) ” &&
  “ (needle = (base + (needleoff * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ((0 : Int) <= hayoff) ” &&
  “ ((0 : Int) <= needleoff) ” &&
  “ (3 <= ne_len) ” &&
  “ (ne_len <= 256) ” &&
  “ (ne_len <= hs_len) ” &&
  “ (hs_len <= known_2) ” &&
  “ (known_2 <= haylen) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen) ” &&
  “ ((hayoff + haylen) < length) ” &&
  “ ((needleoff + ne_len) <= length) ” &&
  “ (length <= INT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position_2)) X) ” &&
  “ (ne = needle) ” &&
  “ (m1 = (ne_len - 1)) ” &&
  “ (2 <= m1) ” &&
  “ (m1 <= 255) ” &&
  “ (search_end = (haystack + (((known_2 - ne_len) * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table_2 shift1) ” &&
  “ (1 <= shift1) ” &&
  “ (shift1 <= m1) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset) ” &&
  “ ((0 : Int) <= position_2) ” &&
  “ (position_2 <= known_2) ” &&
  “ ((hs + ((-tmp) * sizeof(UCHAR))) = (haystack + ((position_2 * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position_2) ” &&
  “ ((0 : Int) <= tmp) ” &&
  “ (tmp <= m1) ” &&
  “ ((tmp = m1) -> (((position_2 + ne_len) <= known_2) ∧ (( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((hayoff + position_2) + m1))) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1)))))) ”
  &&  (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table_2)
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (m1 : Int) (ne : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) ,
forall (PreH1 : (hs > search_end)) (PreH2 : (tmp = (0 : Int))) (PreH3 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH4 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH5 : ((0 : Int) < base)) (PreH6 : ((base + length) <= UINT_MAX)) (PreH7 : ((0 : Int) <= hayoff)) (PreH8 : ((0 : Int) <= needleoff)) (PreH9 : (3 <= ne_len)) (PreH10 : (ne_len <= 256)) (PreH11 : (ne_len <= hs_len)) (PreH12 : (hs_len <= known)) (PreH13 : (known <= haylen)) (PreH14 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH15 : ((hayoff + haylen) < length)) (PreH16 : ((needleoff + ne_len) <= length)) (PreH17 : (length <= INT_MAX)) (PreH18 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH19 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position - m1))) X)) (PreH20 : (ne = needle)) (PreH21 : (m1 = (ne_len - 1))) (PreH22 : (2 <= m1)) (PreH23 : (m1 <= 255)) (PreH24 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH25 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH26 : (1 <= shift1)) (PreH27 : (shift1 <= m1)) (PreH28 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH29 : (m1 <= position)) (PreH30 : (position < known)) (PreH31 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH32 : ((0 : Int) <= tmp)) (PreH33 : (tmp <= m1)) (PreH34 : (tmp = (Znth ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((hayoff + position))) table (0 : Int)))) (PreH35 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len (position - m1))) ,
  TT && emp 
|--
  EX position_2 : Int, EX known_2 : Int,
  “ (hs_len <= known_2) ” &&
  “ (known_2 <= haylen) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position_2)) X) ” &&
  “ ((haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))) = ((base + (hayoff * sizeof(UCHAR))) + (((known_2 - ne_len) * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ((0 : Int) <= position_2) ” &&
  “ (position_2 <= known_2) ” &&
  “ (((haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))) + ((-(0 : Int)) * sizeof(UCHAR))) = ((base + (hayoff * sizeof(UCHAR))) + ((position_2 * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position_2) ” &&
  “ (((0 : Int) = (ne_len - 1)) -> (((position_2 + ne_len) <= known_2) ∧ (( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((hayoff + position_2) + (ne_len - 1)))) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + (ne_len - 1))))))) ”
  &&  emp
)

noncomputable def horspool_memmem_refinement_entail_wit_10_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) (retval : Int) ,
forall (PreH1 : (offset >= 8)) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + ((-base) * sizeof(UCHAR))) needleoff m1 retval)) (PreH4 : (INT_MIN <= retval)) (PreH5 : (retval <= INT_MAX)) (PreH6 : (m1 < 15)) (PreH7 : (tmp >= m1)) (PreH8 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH9 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH10 : ((0 : Int) < base)) (PreH11 : ((base + length) <= UINT_MAX)) (PreH12 : ((0 : Int) <= hayoff)) (PreH13 : ((0 : Int) <= needleoff)) (PreH14 : (3 <= ne_len)) (PreH15 : (ne_len <= 256)) (PreH16 : (ne_len <= hs_len)) (PreH17 : (hs_len <= known)) (PreH18 : (known <= haylen)) (PreH19 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH20 : ((hayoff + haylen) < length)) (PreH21 : ((needleoff + ne_len) <= length)) (PreH22 : (length <= INT_MAX)) (PreH23 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH24 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH25 : (ne = needle)) (PreH26 : (m1 = (ne_len - 1))) (PreH27 : (2 <= m1)) (PreH28 : (m1 <= 255)) (PreH29 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH30 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH31 : (1 <= shift1)) (PreH32 : (shift1 <= m1)) (PreH33 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH34 : ((0 : Int) <= position)) (PreH35 : (position <= known)) (PreH36 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH37 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH38 : ((0 : Int) <= tmp)) (PreH39 : (tmp <= m1)) (PreH40 : ((tmp = m1) -> (((position + ne_len) <= known) ∧ (( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((hayoff + position) + m1))) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))))) ,
  (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
|--
  EX table_2 : (List Int), EX position_2 : Int, EX known_2 : Int,
  “ (haystack = (base + (hayoff * sizeof(UCHAR)))) ” &&
  “ (needle = (base + (needleoff * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ((0 : Int) <= hayoff) ” &&
  “ ((0 : Int) <= needleoff) ” &&
  “ (3 <= ne_len) ” &&
  “ (ne_len <= 256) ” &&
  “ (ne_len <= hs_len) ” &&
  “ (hs_len <= known_2) ” &&
  “ (known_2 <= haylen) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen) ” &&
  “ ((hayoff + haylen) < length) ” &&
  “ ((needleoff + ne_len) <= length) ” &&
  “ (length <= INT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position_2 + shift1))) X) ” &&
  “ (ne = needle) ” &&
  “ (m1 = (ne_len - 1)) ” &&
  “ (2 <= m1) ” &&
  “ (m1 <= 255) ” &&
  “ (search_end = (haystack + (((known_2 - ne_len) * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table_2 shift1) ” &&
  “ (1 <= shift1) ” &&
  “ (shift1 <= m1) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 (offset - 8)) ” &&
  “ ((0 : Int) <= position_2) ” &&
  “ (position_2 <= known_2) ” &&
  “ (hs = (haystack + ((position_2 * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position_2) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len (position_2 + shift1)) ” &&
  “ (tmp = m1) ” &&
  “ ((position_2 + ne_len) <= known_2) ”
  &&  (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table_2)
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) (retval : Int) ,
forall (PreH1 : (offset >= 8)) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + ((-base) * sizeof(UCHAR))) needleoff m1 retval)) (PreH4 : (INT_MIN <= retval)) (PreH5 : (retval <= INT_MAX)) (PreH6 : (m1 < 15)) (PreH7 : (tmp >= m1)) (PreH8 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH9 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH10 : ((0 : Int) < base)) (PreH11 : ((base + length) <= UINT_MAX)) (PreH12 : ((0 : Int) <= hayoff)) (PreH13 : ((0 : Int) <= needleoff)) (PreH14 : (3 <= ne_len)) (PreH15 : (ne_len <= 256)) (PreH16 : (ne_len <= hs_len)) (PreH17 : (hs_len <= known)) (PreH18 : (known <= haylen)) (PreH19 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH20 : ((hayoff + haylen) < length)) (PreH21 : ((needleoff + ne_len) <= length)) (PreH22 : (length <= INT_MAX)) (PreH23 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH24 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH25 : (ne = needle)) (PreH26 : (m1 = (ne_len - 1))) (PreH27 : (2 <= m1)) (PreH28 : (m1 <= 255)) (PreH29 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH30 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH31 : (1 <= shift1)) (PreH32 : (shift1 <= m1)) (PreH33 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH34 : ((0 : Int) <= position)) (PreH35 : (position <= known)) (PreH36 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH37 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH38 : ((0 : Int) <= tmp)) (PreH39 : (tmp <= m1)) (PreH40 : ((tmp = m1) -> (((position + ne_len) <= known) ∧ (( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((hayoff + position) + m1))) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))))) ,
  TT && emp 
|--
  EX position_2 : Int, EX known_2 : Int,
  “ (hs_len <= known_2) ” &&
  “ (known_2 <= haylen) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position_2 + shift1))) X) ” &&
  “ ((haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))) = ((base + (hayoff * sizeof(UCHAR))) + (((known_2 - ne_len) * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  (ne_len - 1) (offset - 8)) ” &&
  “ ((0 : Int) <= position_2) ” &&
  “ (position_2 <= known_2) ” &&
  “ ((haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))) = ((base + (hayoff * sizeof(UCHAR))) + ((position_2 * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position_2) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len (position_2 + shift1)) ” &&
  “ (tmp = (ne_len - 1)) ” &&
  “ ((position_2 + ne_len) <= known_2) ”
  &&  emp
)

noncomputable def horspool_memmem_refinement_entail_wit_10_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) (retval : Int) ,
forall (PreH1 : (offset < 8)) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + ((-base) * sizeof(UCHAR))) needleoff m1 retval)) (PreH4 : (INT_MIN <= retval)) (PreH5 : (retval <= INT_MAX)) (PreH6 : (m1 < 15)) (PreH7 : (tmp >= m1)) (PreH8 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH9 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH10 : ((0 : Int) < base)) (PreH11 : ((base + length) <= UINT_MAX)) (PreH12 : ((0 : Int) <= hayoff)) (PreH13 : ((0 : Int) <= needleoff)) (PreH14 : (3 <= ne_len)) (PreH15 : (ne_len <= 256)) (PreH16 : (ne_len <= hs_len)) (PreH17 : (hs_len <= known)) (PreH18 : (known <= haylen)) (PreH19 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH20 : ((hayoff + haylen) < length)) (PreH21 : ((needleoff + ne_len) <= length)) (PreH22 : (length <= INT_MAX)) (PreH23 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH24 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH25 : (ne = needle)) (PreH26 : (m1 = (ne_len - 1))) (PreH27 : (2 <= m1)) (PreH28 : (m1 <= 255)) (PreH29 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH30 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH31 : (1 <= shift1)) (PreH32 : (shift1 <= m1)) (PreH33 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH34 : ((0 : Int) <= position)) (PreH35 : (position <= known)) (PreH36 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH37 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH38 : ((0 : Int) <= tmp)) (PreH39 : (tmp <= m1)) (PreH40 : ((tmp = m1) -> (((position + ne_len) <= known) ∧ (( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((hayoff + position) + m1))) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))))) ,
  (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
|--
  EX table_2 : (List Int), EX position_2 : Int, EX known_2 : Int,
  “ (haystack = (base + (hayoff * sizeof(UCHAR)))) ” &&
  “ (needle = (base + (needleoff * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ((0 : Int) <= hayoff) ” &&
  “ ((0 : Int) <= needleoff) ” &&
  “ (3 <= ne_len) ” &&
  “ (ne_len <= 256) ” &&
  “ (ne_len <= hs_len) ” &&
  “ (hs_len <= known_2) ” &&
  “ (known_2 <= haylen) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen) ” &&
  “ ((hayoff + haylen) < length) ” &&
  “ ((needleoff + ne_len) <= length) ” &&
  “ (length <= INT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position_2 + shift1))) X) ” &&
  “ (ne = needle) ” &&
  “ (m1 = (ne_len - 1)) ” &&
  “ (2 <= m1) ” &&
  “ (m1 <= 255) ” &&
  “ (search_end = (haystack + (((known_2 - ne_len) * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table_2 shift1) ” &&
  “ (1 <= shift1) ” &&
  “ (shift1 <= m1) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 (unsigned_last_nbits ((m1 - 8)) (64))) ” &&
  “ ((0 : Int) <= position_2) ” &&
  “ (position_2 <= known_2) ” &&
  “ (hs = (haystack + ((position_2 * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position_2) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len (position_2 + shift1)) ” &&
  “ (tmp = m1) ” &&
  “ ((position_2 + ne_len) <= known_2) ”
  &&  (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table_2)
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) (retval : Int) ,
forall (PreH1 : (offset < 8)) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + ((-base) * sizeof(UCHAR))) needleoff m1 retval)) (PreH4 : (INT_MIN <= retval)) (PreH5 : (retval <= INT_MAX)) (PreH6 : (m1 < 15)) (PreH7 : (tmp >= m1)) (PreH8 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH9 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH10 : ((0 : Int) < base)) (PreH11 : ((base + length) <= UINT_MAX)) (PreH12 : ((0 : Int) <= hayoff)) (PreH13 : ((0 : Int) <= needleoff)) (PreH14 : (3 <= ne_len)) (PreH15 : (ne_len <= 256)) (PreH16 : (ne_len <= hs_len)) (PreH17 : (hs_len <= known)) (PreH18 : (known <= haylen)) (PreH19 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH20 : ((hayoff + haylen) < length)) (PreH21 : ((needleoff + ne_len) <= length)) (PreH22 : (length <= INT_MAX)) (PreH23 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH24 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH25 : (ne = needle)) (PreH26 : (m1 = (ne_len - 1))) (PreH27 : (2 <= m1)) (PreH28 : (m1 <= 255)) (PreH29 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH30 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH31 : (1 <= shift1)) (PreH32 : (shift1 <= m1)) (PreH33 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH34 : ((0 : Int) <= position)) (PreH35 : (position <= known)) (PreH36 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH37 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH38 : ((0 : Int) <= tmp)) (PreH39 : (tmp <= m1)) (PreH40 : ((tmp = m1) -> (((position + ne_len) <= known) ∧ (( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((hayoff + position) + m1))) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))))) ,
  TT && emp 
|--
  EX position_2 : Int, EX known_2 : Int,
  “ (hs_len <= known_2) ” &&
  “ (known_2 <= haylen) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position_2 + shift1))) X) ” &&
  “ ((haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))) = ((base + (hayoff * sizeof(UCHAR))) + (((known_2 - ne_len) * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  (ne_len - 1) (unsigned_last_nbits (((ne_len - 1) - 8)) (64))) ” &&
  “ ((0 : Int) <= position_2) ” &&
  “ (position_2 <= known_2) ” &&
  “ ((haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))) = ((base + (hayoff * sizeof(UCHAR))) + ((position_2 * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position_2) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len (position_2 + shift1)) ” &&
  “ (tmp = (ne_len - 1)) ” &&
  “ ((position_2 + ne_len) <= known_2) ”
  &&  emp
)

noncomputable def horspool_memmem_refinement_entail_wit_10_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (offset >= 8)) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + ((-base) * sizeof(UCHAR))) needleoff m1 retval_2)) (PreH4 : (INT_MIN <= retval_2)) (PreH5 : (retval_2 <= INT_MAX)) (PreH6 : (retval = (0 : Int))) (PreH7 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + (((-base) + offset) * sizeof(UCHAR))) (needleoff + offset) 8 retval)) (PreH8 : (INT_MIN <= retval)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (m1 >= 15)) (PreH11 : (tmp >= m1)) (PreH12 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH13 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH14 : ((0 : Int) < base)) (PreH15 : ((base + length) <= UINT_MAX)) (PreH16 : ((0 : Int) <= hayoff)) (PreH17 : ((0 : Int) <= needleoff)) (PreH18 : (3 <= ne_len)) (PreH19 : (ne_len <= 256)) (PreH20 : (ne_len <= hs_len)) (PreH21 : (hs_len <= known)) (PreH22 : (known <= haylen)) (PreH23 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH24 : ((hayoff + haylen) < length)) (PreH25 : ((needleoff + ne_len) <= length)) (PreH26 : (length <= INT_MAX)) (PreH27 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH28 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH29 : (ne = needle)) (PreH30 : (m1 = (ne_len - 1))) (PreH31 : (2 <= m1)) (PreH32 : (m1 <= 255)) (PreH33 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH34 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH35 : (1 <= shift1)) (PreH36 : (shift1 <= m1)) (PreH37 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH38 : ((0 : Int) <= position)) (PreH39 : (position <= known)) (PreH40 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH41 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH42 : ((0 : Int) <= tmp)) (PreH43 : (tmp <= m1)) (PreH44 : ((tmp = m1) -> (((position + ne_len) <= known) ∧ (( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((hayoff + position) + m1))) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))))) ,
  (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
|--
  EX table_2 : (List Int), EX position_2 : Int, EX known_2 : Int,
  “ (haystack = (base + (hayoff * sizeof(UCHAR)))) ” &&
  “ (needle = (base + (needleoff * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ((0 : Int) <= hayoff) ” &&
  “ ((0 : Int) <= needleoff) ” &&
  “ (3 <= ne_len) ” &&
  “ (ne_len <= 256) ” &&
  “ (ne_len <= hs_len) ” &&
  “ (hs_len <= known_2) ” &&
  “ (known_2 <= haylen) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen) ” &&
  “ ((hayoff + haylen) < length) ” &&
  “ ((needleoff + ne_len) <= length) ” &&
  “ (length <= INT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position_2 + shift1))) X) ” &&
  “ (ne = needle) ” &&
  “ (m1 = (ne_len - 1)) ” &&
  “ (2 <= m1) ” &&
  “ (m1 <= 255) ” &&
  “ (search_end = (haystack + (((known_2 - ne_len) * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table_2 shift1) ” &&
  “ (1 <= shift1) ” &&
  “ (shift1 <= m1) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 (offset - 8)) ” &&
  “ ((0 : Int) <= position_2) ” &&
  “ (position_2 <= known_2) ” &&
  “ (hs = (haystack + ((position_2 * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position_2) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len (position_2 + shift1)) ” &&
  “ (tmp = m1) ” &&
  “ ((position_2 + ne_len) <= known_2) ”
  &&  (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table_2)
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (offset >= 8)) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + ((-base) * sizeof(UCHAR))) needleoff m1 retval_2)) (PreH4 : (INT_MIN <= retval_2)) (PreH5 : (retval_2 <= INT_MAX)) (PreH6 : (retval = (0 : Int))) (PreH7 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + (((-base) + offset) * sizeof(UCHAR))) (needleoff + offset) 8 retval)) (PreH8 : (INT_MIN <= retval)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (m1 >= 15)) (PreH11 : (tmp >= m1)) (PreH12 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH13 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH14 : ((0 : Int) < base)) (PreH15 : ((base + length) <= UINT_MAX)) (PreH16 : ((0 : Int) <= hayoff)) (PreH17 : ((0 : Int) <= needleoff)) (PreH18 : (3 <= ne_len)) (PreH19 : (ne_len <= 256)) (PreH20 : (ne_len <= hs_len)) (PreH21 : (hs_len <= known)) (PreH22 : (known <= haylen)) (PreH23 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH24 : ((hayoff + haylen) < length)) (PreH25 : ((needleoff + ne_len) <= length)) (PreH26 : (length <= INT_MAX)) (PreH27 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH28 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH29 : (ne = needle)) (PreH30 : (m1 = (ne_len - 1))) (PreH31 : (2 <= m1)) (PreH32 : (m1 <= 255)) (PreH33 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH34 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH35 : (1 <= shift1)) (PreH36 : (shift1 <= m1)) (PreH37 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH38 : ((0 : Int) <= position)) (PreH39 : (position <= known)) (PreH40 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH41 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH42 : ((0 : Int) <= tmp)) (PreH43 : (tmp <= m1)) (PreH44 : ((tmp = m1) -> (((position + ne_len) <= known) ∧ (( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((hayoff + position) + m1))) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))))) ,
  TT && emp 
|--
  EX position_2 : Int, EX known_2 : Int,
  “ (hs_len <= known_2) ” &&
  “ (known_2 <= haylen) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position_2 + shift1))) X) ” &&
  “ ((haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))) = ((base + (hayoff * sizeof(UCHAR))) + (((known_2 - ne_len) * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  (ne_len - 1) (offset - 8)) ” &&
  “ ((0 : Int) <= position_2) ” &&
  “ (position_2 <= known_2) ” &&
  “ ((haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))) = ((base + (hayoff * sizeof(UCHAR))) + ((position_2 * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position_2) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len (position_2 + shift1)) ” &&
  “ (tmp = (ne_len - 1)) ” &&
  “ ((position_2 + ne_len) <= known_2) ”
  &&  emp
)

noncomputable def horspool_memmem_refinement_entail_wit_10_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (offset < 8)) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + ((-base) * sizeof(UCHAR))) needleoff m1 retval_2)) (PreH4 : (INT_MIN <= retval_2)) (PreH5 : (retval_2 <= INT_MAX)) (PreH6 : (retval = (0 : Int))) (PreH7 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + (((-base) + offset) * sizeof(UCHAR))) (needleoff + offset) 8 retval)) (PreH8 : (INT_MIN <= retval)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (m1 >= 15)) (PreH11 : (tmp >= m1)) (PreH12 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH13 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH14 : ((0 : Int) < base)) (PreH15 : ((base + length) <= UINT_MAX)) (PreH16 : ((0 : Int) <= hayoff)) (PreH17 : ((0 : Int) <= needleoff)) (PreH18 : (3 <= ne_len)) (PreH19 : (ne_len <= 256)) (PreH20 : (ne_len <= hs_len)) (PreH21 : (hs_len <= known)) (PreH22 : (known <= haylen)) (PreH23 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH24 : ((hayoff + haylen) < length)) (PreH25 : ((needleoff + ne_len) <= length)) (PreH26 : (length <= INT_MAX)) (PreH27 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH28 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH29 : (ne = needle)) (PreH30 : (m1 = (ne_len - 1))) (PreH31 : (2 <= m1)) (PreH32 : (m1 <= 255)) (PreH33 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH34 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH35 : (1 <= shift1)) (PreH36 : (shift1 <= m1)) (PreH37 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH38 : ((0 : Int) <= position)) (PreH39 : (position <= known)) (PreH40 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH41 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH42 : ((0 : Int) <= tmp)) (PreH43 : (tmp <= m1)) (PreH44 : ((tmp = m1) -> (((position + ne_len) <= known) ∧ (( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((hayoff + position) + m1))) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))))) ,
  (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
|--
  EX table_2 : (List Int), EX position_2 : Int, EX known_2 : Int,
  “ (haystack = (base + (hayoff * sizeof(UCHAR)))) ” &&
  “ (needle = (base + (needleoff * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ((0 : Int) <= hayoff) ” &&
  “ ((0 : Int) <= needleoff) ” &&
  “ (3 <= ne_len) ” &&
  “ (ne_len <= 256) ” &&
  “ (ne_len <= hs_len) ” &&
  “ (hs_len <= known_2) ” &&
  “ (known_2 <= haylen) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen) ” &&
  “ ((hayoff + haylen) < length) ” &&
  “ ((needleoff + ne_len) <= length) ” &&
  “ (length <= INT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position_2 + shift1))) X) ” &&
  “ (ne = needle) ” &&
  “ (m1 = (ne_len - 1)) ” &&
  “ (2 <= m1) ” &&
  “ (m1 <= 255) ” &&
  “ (search_end = (haystack + (((known_2 - ne_len) * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table_2 shift1) ” &&
  “ (1 <= shift1) ” &&
  “ (shift1 <= m1) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 (m1 - 8)) ” &&
  “ ((0 : Int) <= position_2) ” &&
  “ (position_2 <= known_2) ” &&
  “ (hs = (haystack + ((position_2 * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position_2) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len (position_2 + shift1)) ” &&
  “ (tmp = m1) ” &&
  “ ((position_2 + ne_len) <= known_2) ”
  &&  (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table_2)
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (offset < 8)) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + ((-base) * sizeof(UCHAR))) needleoff m1 retval_2)) (PreH4 : (INT_MIN <= retval_2)) (PreH5 : (retval_2 <= INT_MAX)) (PreH6 : (retval = (0 : Int))) (PreH7 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + (((-base) + offset) * sizeof(UCHAR))) (needleoff + offset) 8 retval)) (PreH8 : (INT_MIN <= retval)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (m1 >= 15)) (PreH11 : (tmp >= m1)) (PreH12 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH13 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH14 : ((0 : Int) < base)) (PreH15 : ((base + length) <= UINT_MAX)) (PreH16 : ((0 : Int) <= hayoff)) (PreH17 : ((0 : Int) <= needleoff)) (PreH18 : (3 <= ne_len)) (PreH19 : (ne_len <= 256)) (PreH20 : (ne_len <= hs_len)) (PreH21 : (hs_len <= known)) (PreH22 : (known <= haylen)) (PreH23 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH24 : ((hayoff + haylen) < length)) (PreH25 : ((needleoff + ne_len) <= length)) (PreH26 : (length <= INT_MAX)) (PreH27 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH28 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH29 : (ne = needle)) (PreH30 : (m1 = (ne_len - 1))) (PreH31 : (2 <= m1)) (PreH32 : (m1 <= 255)) (PreH33 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH34 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH35 : (1 <= shift1)) (PreH36 : (shift1 <= m1)) (PreH37 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH38 : ((0 : Int) <= position)) (PreH39 : (position <= known)) (PreH40 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH41 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH42 : ((0 : Int) <= tmp)) (PreH43 : (tmp <= m1)) (PreH44 : ((tmp = m1) -> (((position + ne_len) <= known) ∧ (( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((hayoff + position) + m1))) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))))) ,
  TT && emp 
|--
  EX position_2 : Int, EX known_2 : Int,
  “ (hs_len <= known_2) ” &&
  “ (known_2 <= haylen) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position_2 + shift1))) X) ” &&
  “ ((haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))) = ((base + (hayoff * sizeof(UCHAR))) + (((known_2 - ne_len) * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  (ne_len - 1) ((ne_len - 1) - 8)) ” &&
  “ ((0 : Int) <= position_2) ” &&
  “ (position_2 <= known_2) ” &&
  “ ((haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))) = ((base + (hayoff * sizeof(UCHAR))) + ((position_2 * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position_2) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len (position_2 + shift1)) ” &&
  “ (tmp = (ne_len - 1)) ” &&
  “ ((position_2 + ne_len) <= known_2) ”
  &&  emp
)

noncomputable def horspool_memmem_refinement_entail_wit_10_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + (((-base) + offset) * sizeof(UCHAR))) (needleoff + offset) 8 retval)) (PreH3 : (INT_MIN <= retval)) (PreH4 : (retval <= INT_MAX)) (PreH5 : (m1 >= 15)) (PreH6 : (tmp >= m1)) (PreH7 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH8 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH9 : ((0 : Int) < base)) (PreH10 : ((base + length) <= UINT_MAX)) (PreH11 : ((0 : Int) <= hayoff)) (PreH12 : ((0 : Int) <= needleoff)) (PreH13 : (3 <= ne_len)) (PreH14 : (ne_len <= 256)) (PreH15 : (ne_len <= hs_len)) (PreH16 : (hs_len <= known)) (PreH17 : (known <= haylen)) (PreH18 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH19 : ((hayoff + haylen) < length)) (PreH20 : ((needleoff + ne_len) <= length)) (PreH21 : (length <= INT_MAX)) (PreH22 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH23 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH24 : (ne = needle)) (PreH25 : (m1 = (ne_len - 1))) (PreH26 : (2 <= m1)) (PreH27 : (m1 <= 255)) (PreH28 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH29 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH30 : (1 <= shift1)) (PreH31 : (shift1 <= m1)) (PreH32 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH33 : ((0 : Int) <= position)) (PreH34 : (position <= known)) (PreH35 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH36 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH37 : ((0 : Int) <= tmp)) (PreH38 : (tmp <= m1)) (PreH39 : ((tmp = m1) -> (((position + ne_len) <= known) ∧ (( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((hayoff + position) + m1))) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))))) ,
  (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
|--
  EX table_2 : (List Int), EX position_2 : Int, EX known_2 : Int,
  “ (haystack = (base + (hayoff * sizeof(UCHAR)))) ” &&
  “ (needle = (base + (needleoff * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ((0 : Int) <= hayoff) ” &&
  “ ((0 : Int) <= needleoff) ” &&
  “ (3 <= ne_len) ” &&
  “ (ne_len <= 256) ” &&
  “ (ne_len <= hs_len) ” &&
  “ (hs_len <= known_2) ” &&
  “ (known_2 <= haylen) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen) ” &&
  “ ((hayoff + haylen) < length) ” &&
  “ ((needleoff + ne_len) <= length) ” &&
  “ (length <= INT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position_2 + shift1))) X) ” &&
  “ (ne = needle) ” &&
  “ (m1 = (ne_len - 1)) ” &&
  “ (2 <= m1) ” &&
  “ (m1 <= 255) ” &&
  “ (search_end = (haystack + (((known_2 - ne_len) * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table_2 shift1) ” &&
  “ (1 <= shift1) ” &&
  “ (shift1 <= m1) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset) ” &&
  “ ((0 : Int) <= position_2) ” &&
  “ (position_2 <= known_2) ” &&
  “ (hs = (haystack + ((position_2 * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position_2) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len (position_2 + shift1)) ” &&
  “ (tmp = m1) ” &&
  “ ((position_2 + ne_len) <= known_2) ”
  &&  (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table_2)
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + (((-base) + offset) * sizeof(UCHAR))) (needleoff + offset) 8 retval)) (PreH3 : (INT_MIN <= retval)) (PreH4 : (retval <= INT_MAX)) (PreH5 : (m1 >= 15)) (PreH6 : (tmp >= m1)) (PreH7 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH8 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH9 : ((0 : Int) < base)) (PreH10 : ((base + length) <= UINT_MAX)) (PreH11 : ((0 : Int) <= hayoff)) (PreH12 : ((0 : Int) <= needleoff)) (PreH13 : (3 <= ne_len)) (PreH14 : (ne_len <= 256)) (PreH15 : (ne_len <= hs_len)) (PreH16 : (hs_len <= known)) (PreH17 : (known <= haylen)) (PreH18 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH19 : ((hayoff + haylen) < length)) (PreH20 : ((needleoff + ne_len) <= length)) (PreH21 : (length <= INT_MAX)) (PreH22 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH23 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH24 : (ne = needle)) (PreH25 : (m1 = (ne_len - 1))) (PreH26 : (2 <= m1)) (PreH27 : (m1 <= 255)) (PreH28 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH29 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH30 : (1 <= shift1)) (PreH31 : (shift1 <= m1)) (PreH32 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH33 : ((0 : Int) <= position)) (PreH34 : (position <= known)) (PreH35 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH36 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH37 : ((0 : Int) <= tmp)) (PreH38 : (tmp <= m1)) (PreH39 : ((tmp = m1) -> (((position + ne_len) <= known) ∧ (( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((hayoff + position) + m1))) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))))) ,
  TT && emp 
|--
  EX position_2 : Int, EX known_2 : Int,
  “ (hs_len <= known_2) ” &&
  “ (known_2 <= haylen) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position_2 + shift1))) X) ” &&
  “ ((haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))) = ((base + (hayoff * sizeof(UCHAR))) + (((known_2 - ne_len) * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ((0 : Int) <= position_2) ” &&
  “ (position_2 <= known_2) ” &&
  “ ((haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))) = ((base + (hayoff * sizeof(UCHAR))) + ((position_2 * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position_2) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len (position_2 + shift1)) ” &&
  “ (tmp = (ne_len - 1)) ” &&
  “ ((position_2 + ne_len) <= known_2) ”
  &&  emp
)

noncomputable def horspool_memmem_refinement_entail_wit_11_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (shift1 : Int) (ne : Int) (m1 : Int) (search_end : Int) (offset : Int) (hs : Int) (tmp : Int) ,
forall (PreH1 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH2 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH3 : ((0 : Int) < base)) (PreH4 : ((base + length) <= UINT_MAX)) (PreH5 : ((0 : Int) <= hayoff)) (PreH6 : ((0 : Int) <= needleoff)) (PreH7 : (3 <= ne_len)) (PreH8 : (ne_len <= 256)) (PreH9 : (ne_len <= hs_len)) (PreH10 : (hs_len <= known)) (PreH11 : (known <= haylen)) (PreH12 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH13 : ((hayoff + haylen) < length)) (PreH14 : ((needleoff + ne_len) <= length)) (PreH15 : (length <= INT_MAX)) (PreH16 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH17 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position + shift1))) X)) (PreH18 : (ne = needle)) (PreH19 : (m1 = (ne_len - 1))) (PreH20 : (2 <= m1)) (PreH21 : (m1 <= 255)) (PreH22 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH23 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH24 : (1 <= shift1)) (PreH25 : (shift1 <= m1)) (PreH26 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH27 : ((0 : Int) <= position)) (PreH28 : (position <= known)) (PreH29 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH30 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH31 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len (position + shift1))) (PreH32 : (tmp = m1)) (PreH33 : ((position + ne_len) <= known)) ,
  (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
|--
  EX table_2 : (List Int), EX position_2 : Int, EX known_2 : Int,
  “ (haystack = (base + (hayoff * sizeof(UCHAR)))) ” &&
  “ (needle = (base + (needleoff * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ((0 : Int) <= hayoff) ” &&
  “ ((0 : Int) <= needleoff) ” &&
  “ (3 <= ne_len) ” &&
  “ (ne_len <= 256) ” &&
  “ (ne_len <= hs_len) ” &&
  “ (hs_len <= known_2) ” &&
  “ (known_2 <= haylen) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen) ” &&
  “ ((hayoff + haylen) < length) ” &&
  “ ((needleoff + ne_len) <= length) ” &&
  “ (length <= INT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position_2)) X) ” &&
  “ (ne = needle) ” &&
  “ (m1 = (ne_len - 1)) ” &&
  “ (2 <= m1) ” &&
  “ (m1 <= 255) ” &&
  “ (search_end = (haystack + (((known_2 - ne_len) * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table_2 shift1) ” &&
  “ (1 <= shift1) ” &&
  “ (shift1 <= m1) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset) ” &&
  “ ((0 : Int) <= position_2) ” &&
  “ (position_2 <= known_2) ” &&
  “ ((hs + (shift1 * sizeof(UCHAR))) = (haystack + ((position_2 * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position_2) ” &&
  “ ((0 : Int) <= tmp) ” &&
  “ (tmp <= m1) ”
  &&  (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table_2)
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (shift1 : Int) (ne : Int) (m1 : Int) (search_end : Int) (offset : Int) (hs : Int) (tmp : Int) ,
forall (PreH1 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH2 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH3 : ((0 : Int) < base)) (PreH4 : ((base + length) <= UINT_MAX)) (PreH5 : ((0 : Int) <= hayoff)) (PreH6 : ((0 : Int) <= needleoff)) (PreH7 : (3 <= ne_len)) (PreH8 : (ne_len <= 256)) (PreH9 : (ne_len <= hs_len)) (PreH10 : (hs_len <= known)) (PreH11 : (known <= haylen)) (PreH12 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH13 : ((hayoff + haylen) < length)) (PreH14 : ((needleoff + ne_len) <= length)) (PreH15 : (length <= INT_MAX)) (PreH16 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH17 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position + shift1))) X)) (PreH18 : (ne = needle)) (PreH19 : (m1 = (ne_len - 1))) (PreH20 : (2 <= m1)) (PreH21 : (m1 <= 255)) (PreH22 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH23 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH24 : (1 <= shift1)) (PreH25 : (shift1 <= m1)) (PreH26 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH27 : ((0 : Int) <= position)) (PreH28 : (position <= known)) (PreH29 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH30 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH31 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len (position + shift1))) (PreH32 : (tmp = m1)) (PreH33 : ((position + ne_len) <= known)) ,
  TT && emp 
|--
  EX position_2 : Int, EX known_2 : Int,
  “ (hs_len <= known_2) ” &&
  “ (known_2 <= haylen) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position_2)) X) ” &&
  “ ((haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))) = ((base + (hayoff * sizeof(UCHAR))) + (((known_2 - ne_len) * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ((0 : Int) <= position_2) ” &&
  “ (position_2 <= known_2) ” &&
  “ (((haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))) + (shift1 * sizeof(UCHAR))) = ((base + (hayoff * sizeof(UCHAR))) + ((position_2 * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position_2) ” &&
  “ ((0 : Int) <= m1) ” &&
  “ (m1 <= (ne_len - 1)) ”
  &&  emp
)

noncomputable def horspool_memmem_refinement_entail_wit_11_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) ,
forall (PreH1 : (tmp < m1)) (PreH2 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH3 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH4 : ((0 : Int) < base)) (PreH5 : ((base + length) <= UINT_MAX)) (PreH6 : ((0 : Int) <= hayoff)) (PreH7 : ((0 : Int) <= needleoff)) (PreH8 : (3 <= ne_len)) (PreH9 : (ne_len <= 256)) (PreH10 : (ne_len <= hs_len)) (PreH11 : (hs_len <= known)) (PreH12 : (known <= haylen)) (PreH13 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH14 : ((hayoff + haylen) < length)) (PreH15 : ((needleoff + ne_len) <= length)) (PreH16 : (length <= INT_MAX)) (PreH17 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH18 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH19 : (ne = needle)) (PreH20 : (m1 = (ne_len - 1))) (PreH21 : (2 <= m1)) (PreH22 : (m1 <= 255)) (PreH23 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH24 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH25 : (1 <= shift1)) (PreH26 : (shift1 <= m1)) (PreH27 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH28 : ((0 : Int) <= position)) (PreH29 : (position <= known)) (PreH30 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH31 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH32 : ((0 : Int) <= tmp)) (PreH33 : (tmp <= m1)) (PreH34 : ((tmp = m1) -> (((position + ne_len) <= known) ∧ (( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((hayoff + position) + m1))) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))))) ,
  (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
|--
  EX table_2 : (List Int), EX position_2 : Int, EX known_2 : Int,
  “ (haystack = (base + (hayoff * sizeof(UCHAR)))) ” &&
  “ (needle = (base + (needleoff * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ((0 : Int) <= hayoff) ” &&
  “ ((0 : Int) <= needleoff) ” &&
  “ (3 <= ne_len) ” &&
  “ (ne_len <= 256) ” &&
  “ (ne_len <= hs_len) ” &&
  “ (hs_len <= known_2) ” &&
  “ (known_2 <= haylen) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen) ” &&
  “ ((hayoff + haylen) < length) ” &&
  “ ((needleoff + ne_len) <= length) ” &&
  “ (length <= INT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position_2)) X) ” &&
  “ (ne = needle) ” &&
  “ (m1 = (ne_len - 1)) ” &&
  “ (2 <= m1) ” &&
  “ (m1 <= 255) ” &&
  “ (search_end = (haystack + (((known_2 - ne_len) * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table_2 shift1) ” &&
  “ (1 <= shift1) ” &&
  “ (shift1 <= m1) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset) ” &&
  “ ((0 : Int) <= position_2) ” &&
  “ (position_2 <= known_2) ” &&
  “ (hs = (haystack + ((position_2 * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position_2) ” &&
  “ ((0 : Int) <= tmp) ” &&
  “ (tmp <= m1) ”
  &&  (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table_2)

noncomputable def horspool_memmem_refinement_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + ((-base) * sizeof(UCHAR))) needleoff m1 retval)) (PreH3 : (INT_MIN <= retval)) (PreH4 : (retval <= INT_MAX)) (PreH5 : (m1 < 15)) (PreH6 : (tmp >= m1)) (PreH7 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH8 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH9 : ((0 : Int) < base)) (PreH10 : ((base + length) <= UINT_MAX)) (PreH11 : ((0 : Int) <= hayoff)) (PreH12 : ((0 : Int) <= needleoff)) (PreH13 : (3 <= ne_len)) (PreH14 : (ne_len <= 256)) (PreH15 : (ne_len <= hs_len)) (PreH16 : (hs_len <= known)) (PreH17 : (known <= haylen)) (PreH18 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH19 : ((hayoff + haylen) < length)) (PreH20 : ((needleoff + ne_len) <= length)) (PreH21 : (length <= INT_MAX)) (PreH22 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH23 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH24 : (ne = needle)) (PreH25 : (m1 = (ne_len - 1))) (PreH26 : (2 <= m1)) (PreH27 : (m1 <= 255)) (PreH28 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH29 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH30 : (1 <= shift1)) (PreH31 : (shift1 <= m1)) (PreH32 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH33 : ((0 : Int) <= position)) (PreH34 : (position <= known)) (PreH35 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH36 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH37 : ((0 : Int) <= tmp)) (PreH38 : (tmp <= m1)) (PreH39 : ((tmp = m1) -> (((position + ne_len) <= known) ∧ (( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((hayoff + position) + m1))) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))))) ,
  (ucharArray.full base length bytes)
|--
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@MonadLib.MonadErr.ret Unit (Option Int)) (( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_ptr_result  ((base + hayoff)) (hs)))) X) ”
  &&  (ucharArray.full base length bytes)
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + ((-base) * sizeof(UCHAR))) needleoff m1 retval)) (PreH3 : (INT_MIN <= retval)) (PreH4 : (retval <= INT_MAX)) (PreH5 : (m1 < 15)) (PreH6 : (tmp >= m1)) (PreH7 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH8 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH9 : ((0 : Int) < base)) (PreH10 : ((base + length) <= UINT_MAX)) (PreH11 : ((0 : Int) <= hayoff)) (PreH12 : ((0 : Int) <= needleoff)) (PreH13 : (3 <= ne_len)) (PreH14 : (ne_len <= 256)) (PreH15 : (ne_len <= hs_len)) (PreH16 : (hs_len <= known)) (PreH17 : (known <= haylen)) (PreH18 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH19 : ((hayoff + haylen) < length)) (PreH20 : ((needleoff + ne_len) <= length)) (PreH21 : (length <= INT_MAX)) (PreH22 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH23 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH24 : (ne = needle)) (PreH25 : (m1 = (ne_len - 1))) (PreH26 : (2 <= m1)) (PreH27 : (m1 <= 255)) (PreH28 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH29 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH30 : (1 <= shift1)) (PreH31 : (shift1 <= m1)) (PreH32 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH33 : ((0 : Int) <= position)) (PreH34 : (position <= known)) (PreH35 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH36 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH37 : ((0 : Int) <= tmp)) (PreH38 : (tmp <= m1)) (PreH39 : ((tmp = m1) -> (((position + ne_len) <= known) ∧ (( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((hayoff + position) + m1))) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))))) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@MonadLib.MonadErr.ret Unit (Option Int)) (( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_ptr_result  ((base + hayoff)) (hs)))) X) ”
  &&  emp
)

noncomputable def horspool_memmem_refinement_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + ((-base) * sizeof(UCHAR))) needleoff m1 retval)) (PreH3 : (INT_MIN <= retval)) (PreH4 : (retval <= INT_MAX)) (PreH5 : (m1 < 15)) (PreH6 : (tmp >= m1)) (PreH7 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH8 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH9 : ((0 : Int) < base)) (PreH10 : ((base + length) <= UINT_MAX)) (PreH11 : ((0 : Int) <= hayoff)) (PreH12 : ((0 : Int) <= needleoff)) (PreH13 : (3 <= ne_len)) (PreH14 : (ne_len <= 256)) (PreH15 : (ne_len <= hs_len)) (PreH16 : (hs_len <= known)) (PreH17 : (known <= haylen)) (PreH18 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH19 : ((hayoff + haylen) < length)) (PreH20 : ((needleoff + ne_len) <= length)) (PreH21 : (length <= INT_MAX)) (PreH22 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH23 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH24 : (ne = needle)) (PreH25 : (m1 = (ne_len - 1))) (PreH26 : (2 <= m1)) (PreH27 : (m1 <= 255)) (PreH28 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH29 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH30 : (1 <= shift1)) (PreH31 : (shift1 <= m1)) (PreH32 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH33 : ((0 : Int) <= position)) (PreH34 : (position <= known)) (PreH35 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH36 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH37 : ((0 : Int) <= tmp)) (PreH38 : (tmp <= m1)) (PreH39 : ((tmp = m1) -> (((position + ne_len) <= known) ∧ (( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((hayoff + position) + m1))) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))))) ,
  ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@MonadLib.MonadErr.ret Unit (Option Int)) (( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_ptr_result  ((base + hayoff)) (hs)))) X)

noncomputable def horspool_memmem_refinement_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (0 : Int))) (PreH2 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + ((-base) * sizeof(UCHAR))) needleoff m1 retval_2)) (PreH3 : (INT_MIN <= retval_2)) (PreH4 : (retval_2 <= INT_MAX)) (PreH5 : (retval = (0 : Int))) (PreH6 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + (((-base) + offset) * sizeof(UCHAR))) (needleoff + offset) 8 retval)) (PreH7 : (INT_MIN <= retval)) (PreH8 : (retval <= INT_MAX)) (PreH9 : (m1 >= 15)) (PreH10 : (tmp >= m1)) (PreH11 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH12 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH13 : ((0 : Int) < base)) (PreH14 : ((base + length) <= UINT_MAX)) (PreH15 : ((0 : Int) <= hayoff)) (PreH16 : ((0 : Int) <= needleoff)) (PreH17 : (3 <= ne_len)) (PreH18 : (ne_len <= 256)) (PreH19 : (ne_len <= hs_len)) (PreH20 : (hs_len <= known)) (PreH21 : (known <= haylen)) (PreH22 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH23 : ((hayoff + haylen) < length)) (PreH24 : ((needleoff + ne_len) <= length)) (PreH25 : (length <= INT_MAX)) (PreH26 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH27 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH28 : (ne = needle)) (PreH29 : (m1 = (ne_len - 1))) (PreH30 : (2 <= m1)) (PreH31 : (m1 <= 255)) (PreH32 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH33 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH34 : (1 <= shift1)) (PreH35 : (shift1 <= m1)) (PreH36 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH37 : ((0 : Int) <= position)) (PreH38 : (position <= known)) (PreH39 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH40 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH41 : ((0 : Int) <= tmp)) (PreH42 : (tmp <= m1)) (PreH43 : ((tmp = m1) -> (((position + ne_len) <= known) ∧ (( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((hayoff + position) + m1))) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))))) ,
  (ucharArray.full base length bytes)
|--
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@MonadLib.MonadErr.ret Unit (Option Int)) (( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_ptr_result  ((base + hayoff)) (hs)))) X) ”
  &&  (ucharArray.full base length bytes)
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (0 : Int))) (PreH2 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + ((-base) * sizeof(UCHAR))) needleoff m1 retval_2)) (PreH3 : (INT_MIN <= retval_2)) (PreH4 : (retval_2 <= INT_MAX)) (PreH5 : (retval = (0 : Int))) (PreH6 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + (((-base) + offset) * sizeof(UCHAR))) (needleoff + offset) 8 retval)) (PreH7 : (INT_MIN <= retval)) (PreH8 : (retval <= INT_MAX)) (PreH9 : (m1 >= 15)) (PreH10 : (tmp >= m1)) (PreH11 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH12 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH13 : ((0 : Int) < base)) (PreH14 : ((base + length) <= UINT_MAX)) (PreH15 : ((0 : Int) <= hayoff)) (PreH16 : ((0 : Int) <= needleoff)) (PreH17 : (3 <= ne_len)) (PreH18 : (ne_len <= 256)) (PreH19 : (ne_len <= hs_len)) (PreH20 : (hs_len <= known)) (PreH21 : (known <= haylen)) (PreH22 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH23 : ((hayoff + haylen) < length)) (PreH24 : ((needleoff + ne_len) <= length)) (PreH25 : (length <= INT_MAX)) (PreH26 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH27 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH28 : (ne = needle)) (PreH29 : (m1 = (ne_len - 1))) (PreH30 : (2 <= m1)) (PreH31 : (m1 <= 255)) (PreH32 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH33 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH34 : (1 <= shift1)) (PreH35 : (shift1 <= m1)) (PreH36 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH37 : ((0 : Int) <= position)) (PreH38 : (position <= known)) (PreH39 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH40 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH41 : ((0 : Int) <= tmp)) (PreH42 : (tmp <= m1)) (PreH43 : ((tmp = m1) -> (((position + ne_len) <= known) ∧ (( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((hayoff + position) + m1))) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))))) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@MonadLib.MonadErr.ret Unit (Option Int)) (( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_ptr_result  ((base + hayoff)) (hs)))) X) ”
  &&  emp
)

noncomputable def horspool_memmem_refinement_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (0 : Int))) (PreH2 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + ((-base) * sizeof(UCHAR))) needleoff m1 retval_2)) (PreH3 : (INT_MIN <= retval_2)) (PreH4 : (retval_2 <= INT_MAX)) (PreH5 : (retval = (0 : Int))) (PreH6 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + (((-base) + offset) * sizeof(UCHAR))) (needleoff + offset) 8 retval)) (PreH7 : (INT_MIN <= retval)) (PreH8 : (retval <= INT_MAX)) (PreH9 : (m1 >= 15)) (PreH10 : (tmp >= m1)) (PreH11 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH12 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH13 : ((0 : Int) < base)) (PreH14 : ((base + length) <= UINT_MAX)) (PreH15 : ((0 : Int) <= hayoff)) (PreH16 : ((0 : Int) <= needleoff)) (PreH17 : (3 <= ne_len)) (PreH18 : (ne_len <= 256)) (PreH19 : (ne_len <= hs_len)) (PreH20 : (hs_len <= known)) (PreH21 : (known <= haylen)) (PreH22 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH23 : ((hayoff + haylen) < length)) (PreH24 : ((needleoff + ne_len) <= length)) (PreH25 : (length <= INT_MAX)) (PreH26 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH27 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH28 : (ne = needle)) (PreH29 : (m1 = (ne_len - 1))) (PreH30 : (2 <= m1)) (PreH31 : (m1 <= 255)) (PreH32 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH33 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH34 : (1 <= shift1)) (PreH35 : (shift1 <= m1)) (PreH36 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH37 : ((0 : Int) <= position)) (PreH38 : (position <= known)) (PreH39 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH40 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH41 : ((0 : Int) <= tmp)) (PreH42 : (tmp <= m1)) (PreH43 : ((tmp = m1) -> (((position + ne_len) <= known) ∧ (( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((hayoff + position) + m1))) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))))) ,
  ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@MonadLib.MonadErr.ret Unit (Option Int)) (( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_ptr_result  ((base + hayoff)) (hs)))) X)

noncomputable def horspool_memmem_refinement_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) (retval : Int) ,
forall (PreH1 : (hs > (search_end + (retval * sizeof(UCHAR))))) (PreH2 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_probe_result  haylen (search_end + (((m1 + 1) + (-haystack)) * sizeof(UCHAR))) 2048 retval)) (PreH3 : (hs > search_end)) (PreH4 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH5 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH6 : ((0 : Int) < base)) (PreH7 : ((base + length) <= UINT_MAX)) (PreH8 : ((0 : Int) <= hayoff)) (PreH9 : ((0 : Int) <= needleoff)) (PreH10 : (3 <= ne_len)) (PreH11 : (ne_len <= 256)) (PreH12 : (ne_len <= hs_len)) (PreH13 : (hs_len <= known)) (PreH14 : (known <= haylen)) (PreH15 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH16 : ((hayoff + haylen) < length)) (PreH17 : ((needleoff + ne_len) <= length)) (PreH18 : (length <= INT_MAX)) (PreH19 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH20 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH21 : (ne = needle)) (PreH22 : (m1 = (ne_len - 1))) (PreH23 : (2 <= m1)) (PreH24 : (m1 <= 255)) (PreH25 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH26 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH27 : (1 <= shift1)) (PreH28 : (shift1 <= m1)) (PreH29 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH30 : ((0 : Int) <= position)) (PreH31 : (position <= known)) (PreH32 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH33 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH34 : ((0 : Int) <= tmp)) (PreH35 : (tmp <= m1)) ,
  (ucharArray.full base length bytes)
|--
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@MonadLib.MonadErr.ret Unit (Option Int)) (( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_ptr_result  ((base + hayoff)) ((0 : Int))))) X) ”
  &&  (ucharArray.full base length bytes)
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) (retval : Int) ,
forall (PreH1 : (hs > (search_end + (retval * sizeof(UCHAR))))) (PreH2 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_probe_result  haylen (search_end + (((m1 + 1) + (-haystack)) * sizeof(UCHAR))) 2048 retval)) (PreH3 : (hs > search_end)) (PreH4 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH5 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH6 : ((0 : Int) < base)) (PreH7 : ((base + length) <= UINT_MAX)) (PreH8 : ((0 : Int) <= hayoff)) (PreH9 : ((0 : Int) <= needleoff)) (PreH10 : (3 <= ne_len)) (PreH11 : (ne_len <= 256)) (PreH12 : (ne_len <= hs_len)) (PreH13 : (hs_len <= known)) (PreH14 : (known <= haylen)) (PreH15 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH16 : ((hayoff + haylen) < length)) (PreH17 : ((needleoff + ne_len) <= length)) (PreH18 : (length <= INT_MAX)) (PreH19 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH20 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH21 : (ne = needle)) (PreH22 : (m1 = (ne_len - 1))) (PreH23 : (2 <= m1)) (PreH24 : (m1 <= 255)) (PreH25 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH26 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH27 : (1 <= shift1)) (PreH28 : (shift1 <= m1)) (PreH29 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH30 : ((0 : Int) <= position)) (PreH31 : (position <= known)) (PreH32 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH33 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH34 : ((0 : Int) <= tmp)) (PreH35 : (tmp <= m1)) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@MonadLib.MonadErr.ret Unit (Option Int)) (( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_ptr_result  ((base + hayoff)) ((0 : Int))))) X) ”
  &&  emp
)

noncomputable def horspool_memmem_refinement_return_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) (retval : Int) ,
forall (PreH1 : (hs > (search_end + (retval * sizeof(UCHAR))))) (PreH2 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_probe_result  haylen (search_end + (((m1 + 1) + (-haystack)) * sizeof(UCHAR))) 2048 retval)) (PreH3 : (hs > search_end)) (PreH4 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH5 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH6 : ((0 : Int) < base)) (PreH7 : ((base + length) <= UINT_MAX)) (PreH8 : ((0 : Int) <= hayoff)) (PreH9 : ((0 : Int) <= needleoff)) (PreH10 : (3 <= ne_len)) (PreH11 : (ne_len <= 256)) (PreH12 : (ne_len <= hs_len)) (PreH13 : (hs_len <= known)) (PreH14 : (known <= haylen)) (PreH15 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH16 : ((hayoff + haylen) < length)) (PreH17 : ((needleoff + ne_len) <= length)) (PreH18 : (length <= INT_MAX)) (PreH19 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH20 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH21 : (ne = needle)) (PreH22 : (m1 = (ne_len - 1))) (PreH23 : (2 <= m1)) (PreH24 : (m1 <= 255)) (PreH25 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH26 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH27 : (1 <= shift1)) (PreH28 : (shift1 <= m1)) (PreH29 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH30 : ((0 : Int) <= position)) (PreH31 : (position <= known)) (PreH32 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH33 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH34 : ((0 : Int) <= tmp)) (PreH35 : (tmp <= m1)) ,
  ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@MonadLib.MonadErr.ret Unit (Option Int)) (( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_ptr_result  ((base + hayoff)) ((0 : Int))))) X)

noncomputable def horspool_memmem_refinement_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) ,
forall (PreH1 : (hs_len >= ne_len)) (PreH2 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH3 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH4 : ((0 : Int) < base)) (PreH5 : ((base + length) <= UINT_MAX)) (PreH6 : ((0 : Int) <= hayoff)) (PreH7 : ((0 : Int) <= needleoff)) (PreH8 : (ne_len <= hs_len)) (PreH9 : (hs_len <= haylen)) (PreH10 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH11 : (3 <= ne_len)) (PreH12 : (ne_len <= 256)) (PreH13 : ((hayoff + haylen) < length)) (PreH14 : ((needleoff + ne_len) <= length)) (PreH15 : (length <= INT_MAX)) (PreH16 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH17 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((0 : Int))) X)) ,
  (ucharArray.undef_full ( &( "shift" ) ) 256)
  ** (ucharArray.full base length bytes)
|--
  “ ((( &( "shift" ) ) + ((0 : Int) * sizeof(UCHAR))) = ( &( "shift" ) )) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (256 = 256) ” &&
  “ (hs_len >= ne_len) ” &&
  “ (haystack = (base + (hayoff * sizeof(UCHAR)))) ” &&
  “ (needle = (base + (needleoff * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ((0 : Int) <= hayoff) ” &&
  “ ((0 : Int) <= needleoff) ” &&
  “ (ne_len <= hs_len) ” &&
  “ (hs_len <= haylen) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen) ” &&
  “ (3 <= ne_len) ” &&
  “ (ne_len <= 256) ” &&
  “ ((hayoff + haylen) < length) ” &&
  “ ((needleoff + ne_len) <= length) ” &&
  “ (length <= INT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((0 : Int))) X) ”
  &&  (ucharArray.undef_full ( &( "shift" ) ) 256)
  ** (ucharArray.full base length bytes)

noncomputable def horspool_memmem_refinement_partial_solve_wit_2_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (ne : Int) (m1 : Int) (search_end : Int) (hs : Int) (offset : Int) (i : Int) (tmp : Int) (shift1 : Int) ,
forall (PreH1 : (i < m1)) (PreH2 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH3 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH4 : ((0 : Int) < base)) (PreH5 : ((base + length) <= UINT_MAX)) (PreH6 : ((0 : Int) <= hayoff)) (PreH7 : ((0 : Int) <= needleoff)) (PreH8 : (3 <= ne_len)) (PreH9 : (ne_len <= 256)) (PreH10 : (ne_len <= hs_len)) (PreH11 : (hs_len <= haylen)) (PreH12 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH13 : ((hayoff + haylen) < length)) (PreH14 : ((needleoff + ne_len) <= length)) (PreH15 : (length <= INT_MAX)) (PreH16 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH17 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((0 : Int))) X)) (PreH18 : (ne = needle)) (PreH19 : (m1 = (ne_len - 1))) (PreH20 : (2 <= m1)) (PreH21 : (m1 <= 255)) (PreH22 : (search_end = (haystack + (((hs_len - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH23 : (hs = haystack)) (PreH24 : (offset = (0 : Int))) (PreH25 : (1 <= i)) (PreH26 : (i <= m1)) (PreH27 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_prefix  bytes needleoff i table)) (PreH28 : (tmp = (0 : Int))) (PreH29 : (shift1 = (0 : Int))) ,
  ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "m1" ) )) # UInt64 |-> (m1))
  ** ((( &( "search_end" ) )) # Ptr |-> (search_end))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "offset" ) )) # UInt64 |-> (offset))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
  ** ((( &( "tmp" ) )) # UInt64 |-> (tmp))
  ** ((( &( "shift1" ) )) # UInt64 |-> (shift1))
|--
  “ ((needle + (i * sizeof(UCHAR))) = (base + ((needleoff + i) * sizeof(UCHAR)))) ”
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (ne : Int) (m1 : Int) (search_end : Int) (hs : Int) (offset : Int) (i : Int) (tmp : Int) (shift1 : Int) ,
forall (PreH1 : (shift1 <= 18446744073709551615)) (PreH2 : (tmp <= 18446744073709551615)) (PreH3 : (offset <= 18446744073709551615)) (PreH4 : (m1 <= 18446744073709551615)) (PreH5 : (ne_len <= 18446744073709551615)) (PreH6 : (hs_len <= 18446744073709551615)) (PreH7 : (shift1 >= (0 : Int))) (PreH8 : (tmp >= (0 : Int))) (PreH9 : (offset >= (0 : Int))) (PreH10 : (m1 >= (0 : Int))) (PreH11 : (ne_len >= (0 : Int))) (PreH12 : (hs_len >= (0 : Int))) (PreH13 : (i <= INT_MAX)) (PreH14 : (i >= INT_MIN)) (PreH15 : (i < m1)) (PreH16 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH17 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH18 : ((0 : Int) < base)) (PreH19 : ((base + length) <= UINT_MAX)) (PreH20 : ((0 : Int) <= hayoff)) (PreH21 : ((0 : Int) <= needleoff)) (PreH22 : (3 <= ne_len)) (PreH23 : (ne_len <= 256)) (PreH24 : (ne_len <= hs_len)) (PreH25 : (hs_len <= haylen)) (PreH26 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH27 : ((hayoff + haylen) < length)) (PreH28 : ((needleoff + ne_len) <= length)) (PreH29 : (length <= INT_MAX)) (PreH30 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH31 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((0 : Int))) X)) (PreH32 : (ne = needle)) (PreH33 : (m1 = (ne_len - 1))) (PreH34 : (2 <= m1)) (PreH35 : (m1 <= 255)) (PreH36 : (search_end = (haystack + (((hs_len - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH37 : (hs = haystack)) (PreH38 : (offset = (0 : Int))) (PreH39 : (1 <= i)) (PreH40 : (i <= m1)) (PreH41 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_prefix  bytes needleoff i table)) (PreH42 : (tmp = (0 : Int))) (PreH43 : (shift1 = (0 : Int))) ,
  ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "m1" ) )) # UInt64 |-> (m1))
  ** ((( &( "search_end" ) )) # Ptr |-> (search_end))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "offset" ) )) # UInt64 |-> (offset))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
  ** ((( &( "tmp" ) )) # UInt64 |-> (tmp))
  ** ((( &( "shift1" ) )) # UInt64 |-> (shift1))
|--
  “ ((needle + (i * sizeof(UCHAR))) = (base + ((needleoff + i) * sizeof(UCHAR)))) ”
)

noncomputable def horspool_memmem_refinement_partial_solve_wit_2_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (ne : Int) (m1 : Int) (search_end : Int) (hs : Int) (offset : Int) (i : Int) (tmp : Int) (shift1 : Int) ,
forall (PreH1 : (shift1 <= 18446744073709551615)) (PreH2 : (tmp <= 18446744073709551615)) (PreH3 : (offset <= 18446744073709551615)) (PreH4 : (m1 <= 18446744073709551615)) (PreH5 : (ne_len <= 18446744073709551615)) (PreH6 : (hs_len <= 18446744073709551615)) (PreH7 : (shift1 >= (0 : Int))) (PreH8 : (tmp >= (0 : Int))) (PreH9 : (offset >= (0 : Int))) (PreH10 : (m1 >= (0 : Int))) (PreH11 : (ne_len >= (0 : Int))) (PreH12 : (hs_len >= (0 : Int))) (PreH13 : (i <= INT_MAX)) (PreH14 : (i >= INT_MIN)) (PreH15 : (i < m1)) (PreH16 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH17 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH18 : ((0 : Int) < base)) (PreH19 : ((base + length) <= UINT_MAX)) (PreH20 : ((0 : Int) <= hayoff)) (PreH21 : ((0 : Int) <= needleoff)) (PreH22 : (3 <= ne_len)) (PreH23 : (ne_len <= 256)) (PreH24 : (ne_len <= hs_len)) (PreH25 : (hs_len <= haylen)) (PreH26 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH27 : ((hayoff + haylen) < length)) (PreH28 : ((needleoff + ne_len) <= length)) (PreH29 : (length <= INT_MAX)) (PreH30 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH31 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((0 : Int))) X)) (PreH32 : (ne = needle)) (PreH33 : (m1 = (ne_len - 1))) (PreH34 : (2 <= m1)) (PreH35 : (m1 <= 255)) (PreH36 : (search_end = (haystack + (((hs_len - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH37 : (hs = haystack)) (PreH38 : (offset = (0 : Int))) (PreH39 : (1 <= i)) (PreH40 : (i <= m1)) (PreH41 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_prefix  bytes needleoff i table)) (PreH42 : (tmp = (0 : Int))) (PreH43 : (shift1 = (0 : Int))) ,
  ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "m1" ) )) # UInt64 |-> (m1))
  ** ((( &( "search_end" ) )) # Ptr |-> (search_end))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "offset" ) )) # UInt64 |-> (offset))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
  ** ((( &( "tmp" ) )) # UInt64 |-> (tmp))
  ** ((( &( "shift1" ) )) # UInt64 |-> (shift1))
|--
  “ ((needle + (i * sizeof(UCHAR))) = (base + ((needleoff + i) * sizeof(UCHAR)))) ”

noncomputable def horspool_memmem_refinement_partial_solve_wit_2_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (ne : Int) (m1 : Int) (search_end : Int) (hs : Int) (offset : Int) (i : Int) (tmp : Int) (shift1 : Int) ,
forall (PreH1 : (i < m1)) (PreH2 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH3 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH4 : ((0 : Int) < base)) (PreH5 : ((base + length) <= UINT_MAX)) (PreH6 : ((0 : Int) <= hayoff)) (PreH7 : ((0 : Int) <= needleoff)) (PreH8 : (3 <= ne_len)) (PreH9 : (ne_len <= 256)) (PreH10 : (ne_len <= hs_len)) (PreH11 : (hs_len <= haylen)) (PreH12 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH13 : ((hayoff + haylen) < length)) (PreH14 : ((needleoff + ne_len) <= length)) (PreH15 : (length <= INT_MAX)) (PreH16 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH17 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((0 : Int))) X)) (PreH18 : (ne = needle)) (PreH19 : (m1 = (ne_len - 1))) (PreH20 : (2 <= m1)) (PreH21 : (m1 <= 255)) (PreH22 : (search_end = (haystack + (((hs_len - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH23 : (hs = haystack)) (PreH24 : (offset = (0 : Int))) (PreH25 : (1 <= i)) (PreH26 : (i <= m1)) (PreH27 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_prefix  bytes needleoff i table)) (PreH28 : (tmp = (0 : Int))) (PreH29 : (shift1 = (0 : Int))) ,
  (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
|--
  “ ((ne + (i * sizeof(UCHAR))) = (base + ((needleoff + i) * sizeof(UCHAR)))) ” &&
  “ (1 <= (needleoff + i)) ” &&
  “ ((needleoff + i) < length) ” &&
  “ (i < m1) ” &&
  “ (haystack = (base + (hayoff * sizeof(UCHAR)))) ” &&
  “ (needle = (base + (needleoff * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ((0 : Int) <= hayoff) ” &&
  “ ((0 : Int) <= needleoff) ” &&
  “ (3 <= ne_len) ” &&
  “ (ne_len <= 256) ” &&
  “ (ne_len <= hs_len) ” &&
  “ (hs_len <= haylen) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen) ” &&
  “ ((hayoff + haylen) < length) ” &&
  “ ((needleoff + ne_len) <= length) ” &&
  “ (length <= INT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((0 : Int))) X) ” &&
  “ (ne = needle) ” &&
  “ (m1 = (ne_len - 1)) ” &&
  “ (2 <= m1) ” &&
  “ (m1 <= 255) ” &&
  “ (search_end = (haystack + (((hs_len - ne_len) * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ (hs = haystack) ” &&
  “ (offset = (0 : Int)) ” &&
  “ (1 <= i) ” &&
  “ (i <= m1) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_prefix  bytes needleoff i table) ” &&
  “ (tmp = (0 : Int)) ” &&
  “ (shift1 = (0 : Int)) ”
  &&  (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)

noncomputable def horspool_memmem_refinement_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  horspool_memmem_refinement_partial_solve_wit_2_pure (programVariables := programVariables) -> horspool_memmem_refinement_partial_solve_wit_2_aux (programVariables := programVariables)

noncomputable def horspool_memmem_refinement_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (ne : Int) (m1 : Int) (search_end : Int) (hs : Int) (offset : Int) (i : Int) (tmp : Int) (shift1 : Int) (retval : Int) ,
forall (PreH1 : (retval = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + i))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 256)) (PreH4 : (i < m1)) (PreH5 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH6 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH7 : ((0 : Int) < base)) (PreH8 : ((base + length) <= UINT_MAX)) (PreH9 : ((0 : Int) <= hayoff)) (PreH10 : ((0 : Int) <= needleoff)) (PreH11 : (3 <= ne_len)) (PreH12 : (ne_len <= 256)) (PreH13 : (ne_len <= hs_len)) (PreH14 : (hs_len <= haylen)) (PreH15 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH16 : ((hayoff + haylen) < length)) (PreH17 : ((needleoff + ne_len) <= length)) (PreH18 : (length <= INT_MAX)) (PreH19 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH20 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((0 : Int))) X)) (PreH21 : (ne = needle)) (PreH22 : (m1 = (ne_len - 1))) (PreH23 : (2 <= m1)) (PreH24 : (m1 <= 255)) (PreH25 : (search_end = (haystack + (((hs_len - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH26 : (hs = haystack)) (PreH27 : (offset = (0 : Int))) (PreH28 : (1 <= i)) (PreH29 : (i <= m1)) (PreH30 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_prefix  bytes needleoff i table)) (PreH31 : (tmp = (0 : Int))) (PreH32 : (shift1 = (0 : Int))) ,
  (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
|--
  “ (retval = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + i)))) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < 256) ” &&
  “ (i < m1) ” &&
  “ (haystack = (base + (hayoff * sizeof(UCHAR)))) ” &&
  “ (needle = (base + (needleoff * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ((0 : Int) <= hayoff) ” &&
  “ ((0 : Int) <= needleoff) ” &&
  “ (3 <= ne_len) ” &&
  “ (ne_len <= 256) ” &&
  “ (ne_len <= hs_len) ” &&
  “ (hs_len <= haylen) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen) ” &&
  “ ((hayoff + haylen) < length) ” &&
  “ ((needleoff + ne_len) <= length) ” &&
  “ (length <= INT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((0 : Int))) X) ” &&
  “ (ne = needle) ” &&
  “ (m1 = (ne_len - 1)) ” &&
  “ (2 <= m1) ” &&
  “ (m1 <= 255) ” &&
  “ (search_end = (haystack + (((hs_len - ne_len) * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ (hs = haystack) ” &&
  “ (offset = (0 : Int)) ” &&
  “ (1 <= i) ” &&
  “ (i <= m1) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_prefix  bytes needleoff i table) ” &&
  “ (tmp = (0 : Int)) ” &&
  “ (shift1 = (0 : Int)) ”
  &&  (((( &( "shift" ) ) + (retval * sizeof(UCHAR)))) # UChar |->_)
  ** (ucharArray.missing_i ( &( "shift" ) ) retval (0 : Int) 256 table)
  ** (ucharArray.full base length bytes)

noncomputable def horspool_memmem_refinement_partial_solve_wit_4_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (ne : Int) (m1 : Int) (search_end : Int) (hs : Int) (offset : Int) (i : Int) (tmp : Int) (shift1 : Int) ,
forall (PreH1 : (i >= m1)) (PreH2 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH3 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH4 : ((0 : Int) < base)) (PreH5 : ((base + length) <= UINT_MAX)) (PreH6 : ((0 : Int) <= hayoff)) (PreH7 : ((0 : Int) <= needleoff)) (PreH8 : (3 <= ne_len)) (PreH9 : (ne_len <= 256)) (PreH10 : (ne_len <= hs_len)) (PreH11 : (hs_len <= haylen)) (PreH12 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH13 : ((hayoff + haylen) < length)) (PreH14 : ((needleoff + ne_len) <= length)) (PreH15 : (length <= INT_MAX)) (PreH16 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH17 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((0 : Int))) X)) (PreH18 : (ne = needle)) (PreH19 : (m1 = (ne_len - 1))) (PreH20 : (2 <= m1)) (PreH21 : (m1 <= 255)) (PreH22 : (search_end = (haystack + (((hs_len - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH23 : (hs = haystack)) (PreH24 : (offset = (0 : Int))) (PreH25 : (1 <= i)) (PreH26 : (i <= m1)) (PreH27 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_prefix  bytes needleoff i table)) (PreH28 : (tmp = (0 : Int))) (PreH29 : (shift1 = (0 : Int))) ,
  ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "m1" ) )) # UInt64 |-> (m1))
  ** ((( &( "search_end" ) )) # Ptr |-> (search_end))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "offset" ) )) # UInt64 |-> (offset))
  ** (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
  ** ((( &( "tmp" ) )) # UInt64 |-> (tmp))
  ** ((( &( "shift1" ) )) # UInt64 |-> (shift1))
|--
  “ ((needle + ((ne_len - 1) * sizeof(UCHAR))) = (base + ((needleoff + (ne_len - 1)) * sizeof(UCHAR)))) ”
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (ne : Int) (m1 : Int) (search_end : Int) (hs : Int) (offset : Int) (i : Int) (tmp : Int) (shift1 : Int) ,
forall (PreH1 : (shift1 <= 18446744073709551615)) (PreH2 : (tmp <= 18446744073709551615)) (PreH3 : (offset <= 18446744073709551615)) (PreH4 : (m1 <= 18446744073709551615)) (PreH5 : (ne_len <= 18446744073709551615)) (PreH6 : (hs_len <= 18446744073709551615)) (PreH7 : (shift1 >= (0 : Int))) (PreH8 : (tmp >= (0 : Int))) (PreH9 : (offset >= (0 : Int))) (PreH10 : (m1 >= (0 : Int))) (PreH11 : (ne_len >= (0 : Int))) (PreH12 : (hs_len >= (0 : Int))) (PreH13 : (i >= m1)) (PreH14 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH15 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH16 : ((0 : Int) < base)) (PreH17 : ((base + length) <= UINT_MAX)) (PreH18 : ((0 : Int) <= hayoff)) (PreH19 : ((0 : Int) <= needleoff)) (PreH20 : (3 <= ne_len)) (PreH21 : (ne_len <= 256)) (PreH22 : (ne_len <= hs_len)) (PreH23 : (hs_len <= haylen)) (PreH24 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH25 : ((hayoff + haylen) < length)) (PreH26 : ((needleoff + ne_len) <= length)) (PreH27 : (length <= INT_MAX)) (PreH28 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH29 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((0 : Int))) X)) (PreH30 : (ne = needle)) (PreH31 : (m1 = (ne_len - 1))) (PreH32 : (2 <= m1)) (PreH33 : (m1 <= 255)) (PreH34 : (search_end = (haystack + (((hs_len - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH35 : (hs = haystack)) (PreH36 : (offset = (0 : Int))) (PreH37 : (1 <= i)) (PreH38 : (i <= m1)) (PreH39 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_prefix  bytes needleoff i table)) (PreH40 : (tmp = (0 : Int))) (PreH41 : (shift1 = (0 : Int))) ,
  ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "m1" ) )) # UInt64 |-> (m1))
  ** ((( &( "search_end" ) )) # Ptr |-> (search_end))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "offset" ) )) # UInt64 |-> (offset))
  ** (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
  ** ((( &( "tmp" ) )) # UInt64 |-> (tmp))
  ** ((( &( "shift1" ) )) # UInt64 |-> (shift1))
|--
  “ ((needle + ((ne_len - 1) * sizeof(UCHAR))) = (base + ((needleoff + (ne_len - 1)) * sizeof(UCHAR)))) ”
)

noncomputable def horspool_memmem_refinement_partial_solve_wit_4_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (ne : Int) (m1 : Int) (search_end : Int) (hs : Int) (offset : Int) (i : Int) (tmp : Int) (shift1 : Int) ,
forall (PreH1 : (shift1 <= 18446744073709551615)) (PreH2 : (tmp <= 18446744073709551615)) (PreH3 : (offset <= 18446744073709551615)) (PreH4 : (m1 <= 18446744073709551615)) (PreH5 : (ne_len <= 18446744073709551615)) (PreH6 : (hs_len <= 18446744073709551615)) (PreH7 : (shift1 >= (0 : Int))) (PreH8 : (tmp >= (0 : Int))) (PreH9 : (offset >= (0 : Int))) (PreH10 : (m1 >= (0 : Int))) (PreH11 : (ne_len >= (0 : Int))) (PreH12 : (hs_len >= (0 : Int))) (PreH13 : (i >= m1)) (PreH14 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH15 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH16 : ((0 : Int) < base)) (PreH17 : ((base + length) <= UINT_MAX)) (PreH18 : ((0 : Int) <= hayoff)) (PreH19 : ((0 : Int) <= needleoff)) (PreH20 : (3 <= ne_len)) (PreH21 : (ne_len <= 256)) (PreH22 : (ne_len <= hs_len)) (PreH23 : (hs_len <= haylen)) (PreH24 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH25 : ((hayoff + haylen) < length)) (PreH26 : ((needleoff + ne_len) <= length)) (PreH27 : (length <= INT_MAX)) (PreH28 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH29 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((0 : Int))) X)) (PreH30 : (ne = needle)) (PreH31 : (m1 = (ne_len - 1))) (PreH32 : (2 <= m1)) (PreH33 : (m1 <= 255)) (PreH34 : (search_end = (haystack + (((hs_len - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH35 : (hs = haystack)) (PreH36 : (offset = (0 : Int))) (PreH37 : (1 <= i)) (PreH38 : (i <= m1)) (PreH39 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_prefix  bytes needleoff i table)) (PreH40 : (tmp = (0 : Int))) (PreH41 : (shift1 = (0 : Int))) ,
  ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "m1" ) )) # UInt64 |-> (m1))
  ** ((( &( "search_end" ) )) # Ptr |-> (search_end))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "offset" ) )) # UInt64 |-> (offset))
  ** (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
  ** ((( &( "tmp" ) )) # UInt64 |-> (tmp))
  ** ((( &( "shift1" ) )) # UInt64 |-> (shift1))
|--
  “ ((needle + ((ne_len - 1) * sizeof(UCHAR))) = (base + ((needleoff + (ne_len - 1)) * sizeof(UCHAR)))) ”

noncomputable def horspool_memmem_refinement_partial_solve_wit_4_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (ne : Int) (m1 : Int) (search_end : Int) (hs : Int) (offset : Int) (i : Int) (tmp : Int) (shift1 : Int) ,
forall (PreH1 : (i >= m1)) (PreH2 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH3 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH4 : ((0 : Int) < base)) (PreH5 : ((base + length) <= UINT_MAX)) (PreH6 : ((0 : Int) <= hayoff)) (PreH7 : ((0 : Int) <= needleoff)) (PreH8 : (3 <= ne_len)) (PreH9 : (ne_len <= 256)) (PreH10 : (ne_len <= hs_len)) (PreH11 : (hs_len <= haylen)) (PreH12 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH13 : ((hayoff + haylen) < length)) (PreH14 : ((needleoff + ne_len) <= length)) (PreH15 : (length <= INT_MAX)) (PreH16 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH17 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((0 : Int))) X)) (PreH18 : (ne = needle)) (PreH19 : (m1 = (ne_len - 1))) (PreH20 : (2 <= m1)) (PreH21 : (m1 <= 255)) (PreH22 : (search_end = (haystack + (((hs_len - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH23 : (hs = haystack)) (PreH24 : (offset = (0 : Int))) (PreH25 : (1 <= i)) (PreH26 : (i <= m1)) (PreH27 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_prefix  bytes needleoff i table)) (PreH28 : (tmp = (0 : Int))) (PreH29 : (shift1 = (0 : Int))) ,
  (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
|--
  “ ((ne + (m1 * sizeof(UCHAR))) = (base + ((needleoff + m1) * sizeof(UCHAR)))) ” &&
  “ (1 <= (needleoff + m1)) ” &&
  “ ((needleoff + m1) < length) ” &&
  “ (i >= m1) ” &&
  “ (haystack = (base + (hayoff * sizeof(UCHAR)))) ” &&
  “ (needle = (base + (needleoff * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ((0 : Int) <= hayoff) ” &&
  “ ((0 : Int) <= needleoff) ” &&
  “ (3 <= ne_len) ” &&
  “ (ne_len <= 256) ” &&
  “ (ne_len <= hs_len) ” &&
  “ (hs_len <= haylen) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen) ” &&
  “ ((hayoff + haylen) < length) ” &&
  “ ((needleoff + ne_len) <= length) ” &&
  “ (length <= INT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((0 : Int))) X) ” &&
  “ (ne = needle) ” &&
  “ (m1 = (ne_len - 1)) ” &&
  “ (2 <= m1) ” &&
  “ (m1 <= 255) ” &&
  “ (search_end = (haystack + (((hs_len - ne_len) * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ (hs = haystack) ” &&
  “ (offset = (0 : Int)) ” &&
  “ (1 <= i) ” &&
  “ (i <= m1) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_prefix  bytes needleoff i table) ” &&
  “ (tmp = (0 : Int)) ” &&
  “ (shift1 = (0 : Int)) ”
  &&  (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)

noncomputable def horspool_memmem_refinement_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  horspool_memmem_refinement_partial_solve_wit_4_pure (programVariables := programVariables) -> horspool_memmem_refinement_partial_solve_wit_4_aux (programVariables := programVariables)

noncomputable def horspool_memmem_refinement_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (ne : Int) (m1 : Int) (search_end : Int) (hs : Int) (offset : Int) (i : Int) (tmp : Int) (shift1 : Int) (retval : Int) ,
forall (PreH1 : (retval = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 256)) (PreH4 : (i >= m1)) (PreH5 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH6 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH7 : ((0 : Int) < base)) (PreH8 : ((base + length) <= UINT_MAX)) (PreH9 : ((0 : Int) <= hayoff)) (PreH10 : ((0 : Int) <= needleoff)) (PreH11 : (3 <= ne_len)) (PreH12 : (ne_len <= 256)) (PreH13 : (ne_len <= hs_len)) (PreH14 : (hs_len <= haylen)) (PreH15 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH16 : ((hayoff + haylen) < length)) (PreH17 : ((needleoff + ne_len) <= length)) (PreH18 : (length <= INT_MAX)) (PreH19 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH20 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((0 : Int))) X)) (PreH21 : (ne = needle)) (PreH22 : (m1 = (ne_len - 1))) (PreH23 : (2 <= m1)) (PreH24 : (m1 <= 255)) (PreH25 : (search_end = (haystack + (((hs_len - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH26 : (hs = haystack)) (PreH27 : (offset = (0 : Int))) (PreH28 : (1 <= i)) (PreH29 : (i <= m1)) (PreH30 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_prefix  bytes needleoff i table)) (PreH31 : (tmp = (0 : Int))) (PreH32 : (shift1 = (0 : Int))) ,
  (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
|--
  “ (retval = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1)))) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < 256) ” &&
  “ (i >= m1) ” &&
  “ (haystack = (base + (hayoff * sizeof(UCHAR)))) ” &&
  “ (needle = (base + (needleoff * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ((0 : Int) <= hayoff) ” &&
  “ ((0 : Int) <= needleoff) ” &&
  “ (3 <= ne_len) ” &&
  “ (ne_len <= 256) ” &&
  “ (ne_len <= hs_len) ” &&
  “ (hs_len <= haylen) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen) ” &&
  “ ((hayoff + haylen) < length) ” &&
  “ ((needleoff + ne_len) <= length) ” &&
  “ (length <= INT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((0 : Int))) X) ” &&
  “ (ne = needle) ” &&
  “ (m1 = (ne_len - 1)) ” &&
  “ (2 <= m1) ” &&
  “ (m1 <= 255) ” &&
  “ (search_end = (haystack + (((hs_len - ne_len) * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ (hs = haystack) ” &&
  “ (offset = (0 : Int)) ” &&
  “ (1 <= i) ” &&
  “ (i <= m1) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_prefix  bytes needleoff i table) ” &&
  “ (tmp = (0 : Int)) ” &&
  “ (shift1 = (0 : Int)) ”
  &&  (((( &( "shift" ) ) + (retval * sizeof(UCHAR)))) # UChar |-> ((Znth retval table (0 : Int))))
  ** (ucharArray.missing_i ( &( "shift" ) ) retval (0 : Int) 256 table)
  ** (ucharArray.full base length bytes)

noncomputable def horspool_memmem_refinement_partial_solve_wit_6_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (ne : Int) (m1 : Int) (search_end : Int) (hs : Int) (offset : Int) (i : Int) (tmp : Int) (shift1 : Int) (retval : Int) ,
forall (PreH1 : (retval = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 256)) (PreH4 : (i >= m1)) (PreH5 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH6 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH7 : ((0 : Int) < base)) (PreH8 : ((base + length) <= UINT_MAX)) (PreH9 : ((0 : Int) <= hayoff)) (PreH10 : ((0 : Int) <= needleoff)) (PreH11 : (3 <= ne_len)) (PreH12 : (ne_len <= 256)) (PreH13 : (ne_len <= hs_len)) (PreH14 : (hs_len <= haylen)) (PreH15 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH16 : ((hayoff + haylen) < length)) (PreH17 : ((needleoff + ne_len) <= length)) (PreH18 : (length <= INT_MAX)) (PreH19 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH20 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((0 : Int))) X)) (PreH21 : (ne = needle)) (PreH22 : (m1 = (ne_len - 1))) (PreH23 : (2 <= m1)) (PreH24 : (m1 <= 255)) (PreH25 : (search_end = (haystack + (((hs_len - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH26 : (hs = haystack)) (PreH27 : (offset = (0 : Int))) (PreH28 : (1 <= i)) (PreH29 : (i <= m1)) (PreH30 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_prefix  bytes needleoff i table)) (PreH31 : (tmp = (0 : Int))) (PreH32 : (shift1 = (0 : Int))) ,
  (ucharArray.full ( &( "shift" ) ) 256 table)
  ** (ucharArray.full base length bytes)
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "m1" ) )) # UInt64 |-> (m1))
  ** ((( &( "search_end" ) )) # Ptr |-> (search_end))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "offset" ) )) # UInt64 |-> (offset))
  ** ((( &( "tmp" ) )) # UInt64 |-> (tmp))
  ** ((( &( "shift1" ) )) # UInt64 |-> ((unsigned_last_nbits ((m1 - (unsigned_last_nbits ((Znth retval table (0 : Int))) (64)))) (64))))
|--
  “ ((needle + ((ne_len - 1) * sizeof(UCHAR))) = (base + ((needleoff + (ne_len - 1)) * sizeof(UCHAR)))) ”
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (ne : Int) (m1 : Int) (search_end : Int) (hs : Int) (offset : Int) (i : Int) (tmp : Int) (shift1 : Int) (retval : Int) ,
forall (PreH1 : ((unsigned_last_nbits ((m1 - (unsigned_last_nbits ((Znth retval table (0 : Int))) (64)))) (64)) <= 18446744073709551615)) (PreH2 : (tmp <= 18446744073709551615)) (PreH3 : (offset <= 18446744073709551615)) (PreH4 : (m1 <= 18446744073709551615)) (PreH5 : (ne_len <= 18446744073709551615)) (PreH6 : (hs_len <= 18446744073709551615)) (PreH7 : ((unsigned_last_nbits ((m1 - (unsigned_last_nbits ((Znth retval table (0 : Int))) (64)))) (64)) >= (0 : Int))) (PreH8 : (tmp >= (0 : Int))) (PreH9 : (offset >= (0 : Int))) (PreH10 : (m1 >= (0 : Int))) (PreH11 : (ne_len >= (0 : Int))) (PreH12 : (hs_len >= (0 : Int))) (PreH13 : (retval = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))) (PreH14 : ((0 : Int) <= retval)) (PreH15 : (retval < 256)) (PreH16 : (i >= m1)) (PreH17 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH18 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH19 : ((0 : Int) < base)) (PreH20 : ((base + length) <= UINT_MAX)) (PreH21 : ((0 : Int) <= hayoff)) (PreH22 : ((0 : Int) <= needleoff)) (PreH23 : (3 <= ne_len)) (PreH24 : (ne_len <= 256)) (PreH25 : (ne_len <= hs_len)) (PreH26 : (hs_len <= haylen)) (PreH27 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH28 : ((hayoff + haylen) < length)) (PreH29 : ((needleoff + ne_len) <= length)) (PreH30 : (length <= INT_MAX)) (PreH31 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH32 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((0 : Int))) X)) (PreH33 : (ne = needle)) (PreH34 : (m1 = (ne_len - 1))) (PreH35 : (2 <= m1)) (PreH36 : (m1 <= 255)) (PreH37 : (search_end = (haystack + (((hs_len - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH38 : (hs = haystack)) (PreH39 : (offset = (0 : Int))) (PreH40 : (1 <= i)) (PreH41 : (i <= m1)) (PreH42 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_prefix  bytes needleoff i table)) (PreH43 : (tmp = (0 : Int))) (PreH44 : (shift1 = (0 : Int))) ,
  (ucharArray.full ( &( "shift" ) ) 256 table)
  ** (ucharArray.full base length bytes)
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "m1" ) )) # UInt64 |-> (m1))
  ** ((( &( "search_end" ) )) # Ptr |-> (search_end))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "offset" ) )) # UInt64 |-> (offset))
  ** ((( &( "tmp" ) )) # UInt64 |-> (tmp))
  ** ((( &( "shift1" ) )) # UInt64 |-> ((unsigned_last_nbits ((m1 - (unsigned_last_nbits ((Znth retval table (0 : Int))) (64)))) (64))))
|--
  “ ((needle + ((ne_len - 1) * sizeof(UCHAR))) = (base + ((needleoff + (ne_len - 1)) * sizeof(UCHAR)))) ”
)

noncomputable def horspool_memmem_refinement_partial_solve_wit_6_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (ne : Int) (m1 : Int) (search_end : Int) (hs : Int) (offset : Int) (i : Int) (tmp : Int) (shift1 : Int) (retval : Int) ,
forall (PreH1 : ((unsigned_last_nbits ((m1 - (unsigned_last_nbits ((Znth retval table (0 : Int))) (64)))) (64)) <= 18446744073709551615)) (PreH2 : (tmp <= 18446744073709551615)) (PreH3 : (offset <= 18446744073709551615)) (PreH4 : (m1 <= 18446744073709551615)) (PreH5 : (ne_len <= 18446744073709551615)) (PreH6 : (hs_len <= 18446744073709551615)) (PreH7 : ((unsigned_last_nbits ((m1 - (unsigned_last_nbits ((Znth retval table (0 : Int))) (64)))) (64)) >= (0 : Int))) (PreH8 : (tmp >= (0 : Int))) (PreH9 : (offset >= (0 : Int))) (PreH10 : (m1 >= (0 : Int))) (PreH11 : (ne_len >= (0 : Int))) (PreH12 : (hs_len >= (0 : Int))) (PreH13 : (retval = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))) (PreH14 : ((0 : Int) <= retval)) (PreH15 : (retval < 256)) (PreH16 : (i >= m1)) (PreH17 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH18 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH19 : ((0 : Int) < base)) (PreH20 : ((base + length) <= UINT_MAX)) (PreH21 : ((0 : Int) <= hayoff)) (PreH22 : ((0 : Int) <= needleoff)) (PreH23 : (3 <= ne_len)) (PreH24 : (ne_len <= 256)) (PreH25 : (ne_len <= hs_len)) (PreH26 : (hs_len <= haylen)) (PreH27 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH28 : ((hayoff + haylen) < length)) (PreH29 : ((needleoff + ne_len) <= length)) (PreH30 : (length <= INT_MAX)) (PreH31 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH32 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((0 : Int))) X)) (PreH33 : (ne = needle)) (PreH34 : (m1 = (ne_len - 1))) (PreH35 : (2 <= m1)) (PreH36 : (m1 <= 255)) (PreH37 : (search_end = (haystack + (((hs_len - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH38 : (hs = haystack)) (PreH39 : (offset = (0 : Int))) (PreH40 : (1 <= i)) (PreH41 : (i <= m1)) (PreH42 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_prefix  bytes needleoff i table)) (PreH43 : (tmp = (0 : Int))) (PreH44 : (shift1 = (0 : Int))) ,
  (ucharArray.full ( &( "shift" ) ) 256 table)
  ** (ucharArray.full base length bytes)
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "m1" ) )) # UInt64 |-> (m1))
  ** ((( &( "search_end" ) )) # Ptr |-> (search_end))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "offset" ) )) # UInt64 |-> (offset))
  ** ((( &( "tmp" ) )) # UInt64 |-> (tmp))
  ** ((( &( "shift1" ) )) # UInt64 |-> ((unsigned_last_nbits ((m1 - (unsigned_last_nbits ((Znth retval table (0 : Int))) (64)))) (64))))
|--
  “ ((needle + ((ne_len - 1) * sizeof(UCHAR))) = (base + ((needleoff + (ne_len - 1)) * sizeof(UCHAR)))) ”

noncomputable def horspool_memmem_refinement_partial_solve_wit_6_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (ne : Int) (m1 : Int) (search_end : Int) (hs : Int) (offset : Int) (i : Int) (tmp : Int) (shift1 : Int) (retval : Int) ,
forall (PreH1 : (retval = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 256)) (PreH4 : (i >= m1)) (PreH5 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH6 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH7 : ((0 : Int) < base)) (PreH8 : ((base + length) <= UINT_MAX)) (PreH9 : ((0 : Int) <= hayoff)) (PreH10 : ((0 : Int) <= needleoff)) (PreH11 : (3 <= ne_len)) (PreH12 : (ne_len <= 256)) (PreH13 : (ne_len <= hs_len)) (PreH14 : (hs_len <= haylen)) (PreH15 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH16 : ((hayoff + haylen) < length)) (PreH17 : ((needleoff + ne_len) <= length)) (PreH18 : (length <= INT_MAX)) (PreH19 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH20 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((0 : Int))) X)) (PreH21 : (ne = needle)) (PreH22 : (m1 = (ne_len - 1))) (PreH23 : (2 <= m1)) (PreH24 : (m1 <= 255)) (PreH25 : (search_end = (haystack + (((hs_len - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH26 : (hs = haystack)) (PreH27 : (offset = (0 : Int))) (PreH28 : (1 <= i)) (PreH29 : (i <= m1)) (PreH30 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_prefix  bytes needleoff i table)) (PreH31 : (tmp = (0 : Int))) (PreH32 : (shift1 = (0 : Int))) ,
  (ucharArray.full ( &( "shift" ) ) 256 table)
  ** (ucharArray.full base length bytes)
|--
  “ ((ne + (m1 * sizeof(UCHAR))) = (base + ((needleoff + m1) * sizeof(UCHAR)))) ” &&
  “ (1 <= (needleoff + m1)) ” &&
  “ ((needleoff + m1) < length) ” &&
  “ (retval = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1)))) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < 256) ” &&
  “ (i >= m1) ” &&
  “ (haystack = (base + (hayoff * sizeof(UCHAR)))) ” &&
  “ (needle = (base + (needleoff * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ((0 : Int) <= hayoff) ” &&
  “ ((0 : Int) <= needleoff) ” &&
  “ (3 <= ne_len) ” &&
  “ (ne_len <= 256) ” &&
  “ (ne_len <= hs_len) ” &&
  “ (hs_len <= haylen) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen) ” &&
  “ ((hayoff + haylen) < length) ” &&
  “ ((needleoff + ne_len) <= length) ” &&
  “ (length <= INT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((0 : Int))) X) ” &&
  “ (ne = needle) ” &&
  “ (m1 = (ne_len - 1)) ” &&
  “ (2 <= m1) ” &&
  “ (m1 <= 255) ” &&
  “ (search_end = (haystack + (((hs_len - ne_len) * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ (hs = haystack) ” &&
  “ (offset = (0 : Int)) ” &&
  “ (1 <= i) ” &&
  “ (i <= m1) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_prefix  bytes needleoff i table) ” &&
  “ (tmp = (0 : Int)) ” &&
  “ (shift1 = (0 : Int)) ”
  &&  (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)

noncomputable def horspool_memmem_refinement_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  horspool_memmem_refinement_partial_solve_wit_6_pure (programVariables := programVariables) -> horspool_memmem_refinement_partial_solve_wit_6_aux (programVariables := programVariables)

noncomputable def horspool_memmem_refinement_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (ne : Int) (m1 : Int) (search_end : Int) (hs : Int) (offset : Int) (i : Int) (tmp : Int) (shift1 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))) (PreH5 : ((0 : Int) <= retval)) (PreH6 : (retval < 256)) (PreH7 : (i >= m1)) (PreH8 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH9 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH10 : ((0 : Int) < base)) (PreH11 : ((base + length) <= UINT_MAX)) (PreH12 : ((0 : Int) <= hayoff)) (PreH13 : ((0 : Int) <= needleoff)) (PreH14 : (3 <= ne_len)) (PreH15 : (ne_len <= 256)) (PreH16 : (ne_len <= hs_len)) (PreH17 : (hs_len <= haylen)) (PreH18 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH19 : ((hayoff + haylen) < length)) (PreH20 : ((needleoff + ne_len) <= length)) (PreH21 : (length <= INT_MAX)) (PreH22 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH23 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((0 : Int))) X)) (PreH24 : (ne = needle)) (PreH25 : (m1 = (ne_len - 1))) (PreH26 : (2 <= m1)) (PreH27 : (m1 <= 255)) (PreH28 : (search_end = (haystack + (((hs_len - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH29 : (hs = haystack)) (PreH30 : (offset = (0 : Int))) (PreH31 : (1 <= i)) (PreH32 : (i <= m1)) (PreH33 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_prefix  bytes needleoff i table)) (PreH34 : (tmp = (0 : Int))) (PreH35 : (shift1 = (0 : Int))) ,
  (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
|--
  “ (retval_2 = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1)))) ” &&
  “ ((0 : Int) <= retval_2) ” &&
  “ (retval_2 < 256) ” &&
  “ (retval = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1)))) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < 256) ” &&
  “ (i >= m1) ” &&
  “ (haystack = (base + (hayoff * sizeof(UCHAR)))) ” &&
  “ (needle = (base + (needleoff * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ((0 : Int) <= hayoff) ” &&
  “ ((0 : Int) <= needleoff) ” &&
  “ (3 <= ne_len) ” &&
  “ (ne_len <= 256) ” &&
  “ (ne_len <= hs_len) ” &&
  “ (hs_len <= haylen) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen) ” &&
  “ ((hayoff + haylen) < length) ” &&
  “ ((needleoff + ne_len) <= length) ” &&
  “ (length <= INT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((0 : Int))) X) ” &&
  “ (ne = needle) ” &&
  “ (m1 = (ne_len - 1)) ” &&
  “ (2 <= m1) ” &&
  “ (m1 <= 255) ” &&
  “ (search_end = (haystack + (((hs_len - ne_len) * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ (hs = haystack) ” &&
  “ (offset = (0 : Int)) ” &&
  “ (1 <= i) ” &&
  “ (i <= m1) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_prefix  bytes needleoff i table) ” &&
  “ (tmp = (0 : Int)) ” &&
  “ (shift1 = (0 : Int)) ”
  &&  (((( &( "shift" ) ) + (retval_2 * sizeof(UCHAR)))) # UChar |->_)
  ** (ucharArray.missing_i ( &( "shift" ) ) retval_2 (0 : Int) 256 table)
  ** (ucharArray.full base length bytes)

noncomputable def horspool_memmem_refinement_partial_solve_wit_8_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) ,
forall (PreH1 : (hs > search_end)) (PreH2 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH3 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH4 : ((0 : Int) < base)) (PreH5 : ((base + length) <= UINT_MAX)) (PreH6 : ((0 : Int) <= hayoff)) (PreH7 : ((0 : Int) <= needleoff)) (PreH8 : (3 <= ne_len)) (PreH9 : (ne_len <= 256)) (PreH10 : (ne_len <= hs_len)) (PreH11 : (hs_len <= known)) (PreH12 : (known <= haylen)) (PreH13 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH14 : ((hayoff + haylen) < length)) (PreH15 : ((needleoff + ne_len) <= length)) (PreH16 : (length <= INT_MAX)) (PreH17 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH18 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH19 : (ne = needle)) (PreH20 : (m1 = (ne_len - 1))) (PreH21 : (2 <= m1)) (PreH22 : (m1 <= 255)) (PreH23 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH24 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH25 : (1 <= shift1)) (PreH26 : (shift1 <= m1)) (PreH27 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH28 : ((0 : Int) <= position)) (PreH29 : (position <= known)) (PreH30 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH31 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH32 : ((0 : Int) <= tmp)) (PreH33 : (tmp <= m1)) ,
  ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "m1" ) )) # UInt64 |-> (m1))
  ** ((( &( "search_end" ) )) # Ptr |-> (search_end))
  ** ((( &( "shift1" ) )) # UInt64 |-> (shift1))
  ** ((( &( "offset" ) )) # UInt64 |-> (offset))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
  ** ((( &( "tmp" ) )) # UInt64 |-> (tmp))
|--
  “ ((search_end + ((((ne_len - 1) + 1) + (-haystack)) * sizeof(UCHAR))) <= haylen) ” &&
  “ ((0 : Int) <= (search_end + ((((ne_len - 1) + 1) + (-haystack)) * sizeof(UCHAR)))) ” &&
  “ ((search_end + (((ne_len - 1) + 1) * sizeof(UCHAR))) = ((base + hayoff) + (search_end + ((((ne_len - 1) + 1) + (-haystack)) * sizeof(UCHAR))))) ”
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) ,
forall (PreH1 : (tmp <= 18446744073709551615)) (PreH2 : (offset <= 18446744073709551615)) (PreH3 : (shift1 <= 18446744073709551615)) (PreH4 : (m1 <= 18446744073709551615)) (PreH5 : (ne_len <= 18446744073709551615)) (PreH6 : (hs_len <= 18446744073709551615)) (PreH7 : (tmp >= (0 : Int))) (PreH8 : (offset >= (0 : Int))) (PreH9 : (shift1 >= (0 : Int))) (PreH10 : (m1 >= (0 : Int))) (PreH11 : (ne_len >= (0 : Int))) (PreH12 : (hs_len >= (0 : Int))) (PreH13 : (hs > search_end)) (PreH14 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH15 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH16 : ((0 : Int) < base)) (PreH17 : ((base + length) <= UINT_MAX)) (PreH18 : ((0 : Int) <= hayoff)) (PreH19 : ((0 : Int) <= needleoff)) (PreH20 : (3 <= ne_len)) (PreH21 : (ne_len <= 256)) (PreH22 : (ne_len <= hs_len)) (PreH23 : (hs_len <= known)) (PreH24 : (known <= haylen)) (PreH25 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH26 : ((hayoff + haylen) < length)) (PreH27 : ((needleoff + ne_len) <= length)) (PreH28 : (length <= INT_MAX)) (PreH29 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH30 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH31 : (ne = needle)) (PreH32 : (m1 = (ne_len - 1))) (PreH33 : (2 <= m1)) (PreH34 : (m1 <= 255)) (PreH35 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH36 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH37 : (1 <= shift1)) (PreH38 : (shift1 <= m1)) (PreH39 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH40 : ((0 : Int) <= position)) (PreH41 : (position <= known)) (PreH42 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH43 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH44 : ((0 : Int) <= tmp)) (PreH45 : (tmp <= m1)) ,
  ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "m1" ) )) # UInt64 |-> (m1))
  ** ((( &( "search_end" ) )) # Ptr |-> (search_end))
  ** ((( &( "shift1" ) )) # UInt64 |-> (shift1))
  ** ((( &( "offset" ) )) # UInt64 |-> (offset))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
  ** ((( &( "tmp" ) )) # UInt64 |-> (tmp))
|--
  “ ((search_end + (((ne_len - 1) + 1) * sizeof(UCHAR))) = ((base + hayoff) + (search_end + ((((ne_len - 1) + 1) + (-haystack)) * sizeof(UCHAR))))) ” &&
  “ ((0 : Int) <= (search_end + ((((ne_len - 1) + 1) + (-haystack)) * sizeof(UCHAR)))) ” &&
  “ ((search_end + ((((ne_len - 1) + 1) + (-haystack)) * sizeof(UCHAR))) <= haylen) ”
)

noncomputable def horspool_memmem_refinement_partial_solve_wit_8_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) ,
forall (PreH1 : (tmp <= 18446744073709551615)) (PreH2 : (offset <= 18446744073709551615)) (PreH3 : (shift1 <= 18446744073709551615)) (PreH4 : (m1 <= 18446744073709551615)) (PreH5 : (ne_len <= 18446744073709551615)) (PreH6 : (hs_len <= 18446744073709551615)) (PreH7 : (tmp >= (0 : Int))) (PreH8 : (offset >= (0 : Int))) (PreH9 : (shift1 >= (0 : Int))) (PreH10 : (m1 >= (0 : Int))) (PreH11 : (ne_len >= (0 : Int))) (PreH12 : (hs_len >= (0 : Int))) (PreH13 : (hs > search_end)) (PreH14 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH15 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH16 : ((0 : Int) < base)) (PreH17 : ((base + length) <= UINT_MAX)) (PreH18 : ((0 : Int) <= hayoff)) (PreH19 : ((0 : Int) <= needleoff)) (PreH20 : (3 <= ne_len)) (PreH21 : (ne_len <= 256)) (PreH22 : (ne_len <= hs_len)) (PreH23 : (hs_len <= known)) (PreH24 : (known <= haylen)) (PreH25 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH26 : ((hayoff + haylen) < length)) (PreH27 : ((needleoff + ne_len) <= length)) (PreH28 : (length <= INT_MAX)) (PreH29 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH30 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH31 : (ne = needle)) (PreH32 : (m1 = (ne_len - 1))) (PreH33 : (2 <= m1)) (PreH34 : (m1 <= 255)) (PreH35 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH36 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH37 : (1 <= shift1)) (PreH38 : (shift1 <= m1)) (PreH39 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH40 : ((0 : Int) <= position)) (PreH41 : (position <= known)) (PreH42 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH43 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH44 : ((0 : Int) <= tmp)) (PreH45 : (tmp <= m1)) ,
  ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "m1" ) )) # UInt64 |-> (m1))
  ** ((( &( "search_end" ) )) # Ptr |-> (search_end))
  ** ((( &( "shift1" ) )) # UInt64 |-> (shift1))
  ** ((( &( "offset" ) )) # UInt64 |-> (offset))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
  ** ((( &( "tmp" ) )) # UInt64 |-> (tmp))
|--
  “ ((search_end + (((ne_len - 1) + 1) * sizeof(UCHAR))) = ((base + hayoff) + (search_end + ((((ne_len - 1) + 1) + (-haystack)) * sizeof(UCHAR))))) ”

noncomputable def horspool_memmem_refinement_partial_solve_wit_8_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) ,
forall (PreH1 : (tmp <= 18446744073709551615)) (PreH2 : (offset <= 18446744073709551615)) (PreH3 : (shift1 <= 18446744073709551615)) (PreH4 : (m1 <= 18446744073709551615)) (PreH5 : (ne_len <= 18446744073709551615)) (PreH6 : (hs_len <= 18446744073709551615)) (PreH7 : (tmp >= (0 : Int))) (PreH8 : (offset >= (0 : Int))) (PreH9 : (shift1 >= (0 : Int))) (PreH10 : (m1 >= (0 : Int))) (PreH11 : (ne_len >= (0 : Int))) (PreH12 : (hs_len >= (0 : Int))) (PreH13 : (hs > search_end)) (PreH14 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH15 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH16 : ((0 : Int) < base)) (PreH17 : ((base + length) <= UINT_MAX)) (PreH18 : ((0 : Int) <= hayoff)) (PreH19 : ((0 : Int) <= needleoff)) (PreH20 : (3 <= ne_len)) (PreH21 : (ne_len <= 256)) (PreH22 : (ne_len <= hs_len)) (PreH23 : (hs_len <= known)) (PreH24 : (known <= haylen)) (PreH25 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH26 : ((hayoff + haylen) < length)) (PreH27 : ((needleoff + ne_len) <= length)) (PreH28 : (length <= INT_MAX)) (PreH29 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH30 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH31 : (ne = needle)) (PreH32 : (m1 = (ne_len - 1))) (PreH33 : (2 <= m1)) (PreH34 : (m1 <= 255)) (PreH35 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH36 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH37 : (1 <= shift1)) (PreH38 : (shift1 <= m1)) (PreH39 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH40 : ((0 : Int) <= position)) (PreH41 : (position <= known)) (PreH42 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH43 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH44 : ((0 : Int) <= tmp)) (PreH45 : (tmp <= m1)) ,
  ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "m1" ) )) # UInt64 |-> (m1))
  ** ((( &( "search_end" ) )) # Ptr |-> (search_end))
  ** ((( &( "shift1" ) )) # UInt64 |-> (shift1))
  ** ((( &( "offset" ) )) # UInt64 |-> (offset))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
  ** ((( &( "tmp" ) )) # UInt64 |-> (tmp))
|--
  “ ((0 : Int) <= (search_end + ((((ne_len - 1) + 1) + (-haystack)) * sizeof(UCHAR)))) ”

noncomputable def horspool_memmem_refinement_partial_solve_wit_8_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) ,
forall (PreH1 : (tmp <= 18446744073709551615)) (PreH2 : (offset <= 18446744073709551615)) (PreH3 : (shift1 <= 18446744073709551615)) (PreH4 : (m1 <= 18446744073709551615)) (PreH5 : (ne_len <= 18446744073709551615)) (PreH6 : (hs_len <= 18446744073709551615)) (PreH7 : (tmp >= (0 : Int))) (PreH8 : (offset >= (0 : Int))) (PreH9 : (shift1 >= (0 : Int))) (PreH10 : (m1 >= (0 : Int))) (PreH11 : (ne_len >= (0 : Int))) (PreH12 : (hs_len >= (0 : Int))) (PreH13 : (hs > search_end)) (PreH14 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH15 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH16 : ((0 : Int) < base)) (PreH17 : ((base + length) <= UINT_MAX)) (PreH18 : ((0 : Int) <= hayoff)) (PreH19 : ((0 : Int) <= needleoff)) (PreH20 : (3 <= ne_len)) (PreH21 : (ne_len <= 256)) (PreH22 : (ne_len <= hs_len)) (PreH23 : (hs_len <= known)) (PreH24 : (known <= haylen)) (PreH25 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH26 : ((hayoff + haylen) < length)) (PreH27 : ((needleoff + ne_len) <= length)) (PreH28 : (length <= INT_MAX)) (PreH29 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH30 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH31 : (ne = needle)) (PreH32 : (m1 = (ne_len - 1))) (PreH33 : (2 <= m1)) (PreH34 : (m1 <= 255)) (PreH35 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH36 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH37 : (1 <= shift1)) (PreH38 : (shift1 <= m1)) (PreH39 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH40 : ((0 : Int) <= position)) (PreH41 : (position <= known)) (PreH42 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH43 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH44 : ((0 : Int) <= tmp)) (PreH45 : (tmp <= m1)) ,
  ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "m1" ) )) # UInt64 |-> (m1))
  ** ((( &( "search_end" ) )) # Ptr |-> (search_end))
  ** ((( &( "shift1" ) )) # UInt64 |-> (shift1))
  ** ((( &( "offset" ) )) # UInt64 |-> (offset))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
  ** ((( &( "tmp" ) )) # UInt64 |-> (tmp))
|--
  “ ((search_end + ((((ne_len - 1) + 1) + (-haystack)) * sizeof(UCHAR))) <= haylen) ”

noncomputable def horspool_memmem_refinement_partial_solve_wit_8_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) ,
forall (PreH1 : (hs > search_end)) (PreH2 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH3 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH4 : ((0 : Int) < base)) (PreH5 : ((base + length) <= UINT_MAX)) (PreH6 : ((0 : Int) <= hayoff)) (PreH7 : ((0 : Int) <= needleoff)) (PreH8 : (3 <= ne_len)) (PreH9 : (ne_len <= 256)) (PreH10 : (ne_len <= hs_len)) (PreH11 : (hs_len <= known)) (PreH12 : (known <= haylen)) (PreH13 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH14 : ((hayoff + haylen) < length)) (PreH15 : ((needleoff + ne_len) <= length)) (PreH16 : (length <= INT_MAX)) (PreH17 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH18 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH19 : (ne = needle)) (PreH20 : (m1 = (ne_len - 1))) (PreH21 : (2 <= m1)) (PreH22 : (m1 <= 255)) (PreH23 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH24 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH25 : (1 <= shift1)) (PreH26 : (shift1 <= m1)) (PreH27 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH28 : ((0 : Int) <= position)) (PreH29 : (position <= known)) (PreH30 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH31 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH32 : ((0 : Int) <= tmp)) (PreH33 : (tmp <= m1)) ,
  (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
|--
  “ ((search_end + ((m1 + 1) * sizeof(UCHAR))) = ((base + hayoff) + (search_end + (((m1 + 1) + (-haystack)) * sizeof(UCHAR))))) ” &&
  “ ((0 : Int) <= hayoff) ” &&
  “ ((0 : Int) <= (search_end + (((m1 + 1) + (-haystack)) * sizeof(UCHAR)))) ” &&
  “ ((search_end + (((m1 + 1) + (-haystack)) * sizeof(UCHAR))) <= haylen) ” &&
  “ ((hayoff + haylen) < length) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen) ” &&
  “ (hs > search_end) ” &&
  “ (haystack = (base + (hayoff * sizeof(UCHAR)))) ” &&
  “ (needle = (base + (needleoff * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ((0 : Int) <= hayoff) ” &&
  “ ((0 : Int) <= needleoff) ” &&
  “ (3 <= ne_len) ” &&
  “ (ne_len <= 256) ” &&
  “ (ne_len <= hs_len) ” &&
  “ (hs_len <= known) ” &&
  “ (known <= haylen) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen) ” &&
  “ ((hayoff + haylen) < length) ” &&
  “ ((needleoff + ne_len) <= length) ” &&
  “ (length <= INT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X) ” &&
  “ (ne = needle) ” &&
  “ (m1 = (ne_len - 1)) ” &&
  “ (2 <= m1) ” &&
  “ (m1 <= 255) ” &&
  “ (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1) ” &&
  “ (1 <= shift1) ” &&
  “ (shift1 <= m1) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset) ” &&
  “ ((0 : Int) <= position) ” &&
  “ (position <= known) ” &&
  “ (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position) ” &&
  “ ((0 : Int) <= tmp) ” &&
  “ (tmp <= m1) ”
  &&  (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)

noncomputable def horspool_memmem_refinement_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  horspool_memmem_refinement_partial_solve_wit_8_pure (programVariables := programVariables) -> horspool_memmem_refinement_partial_solve_wit_8_aux (programVariables := programVariables)

noncomputable def horspool_memmem_refinement_partial_solve_wit_9_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (m1 : Int) (ne : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) ,
forall (PreH1 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH2 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH3 : ((0 : Int) < base)) (PreH4 : ((base + length) <= UINT_MAX)) (PreH5 : ((0 : Int) <= hayoff)) (PreH6 : ((0 : Int) <= needleoff)) (PreH7 : (3 <= ne_len)) (PreH8 : (ne_len <= 256)) (PreH9 : (ne_len <= hs_len)) (PreH10 : (hs_len <= known)) (PreH11 : (known <= haylen)) (PreH12 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH13 : ((hayoff + haylen) < length)) (PreH14 : ((needleoff + ne_len) <= length)) (PreH15 : (length <= INT_MAX)) (PreH16 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH17 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position - m1))) X)) (PreH18 : (ne = needle)) (PreH19 : (m1 = (ne_len - 1))) (PreH20 : (2 <= m1)) (PreH21 : (m1 <= 255)) (PreH22 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH23 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH24 : (1 <= shift1)) (PreH25 : (shift1 <= m1)) (PreH26 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH27 : (m1 <= position)) (PreH28 : (position < known)) (PreH29 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH30 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len (position - m1))) (PreH31 : ((0 : Int) <= tmp)) (PreH32 : (tmp <= m1)) ,
  ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** ((( &( "m1" ) )) # UInt64 |-> (m1))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "search_end" ) )) # Ptr |-> (search_end))
  ** ((( &( "shift1" ) )) # UInt64 |-> (shift1))
  ** ((( &( "offset" ) )) # UInt64 |-> (offset))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
  ** ((( &( "tmp" ) )) # UInt64 |-> (tmp))
|--
  “ ((hs + ((-base) * sizeof(UCHAR))) < length) ” &&
  “ (1 <= (hs + ((-base) * sizeof(UCHAR)))) ”
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (m1 : Int) (ne : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) ,
forall (PreH1 : (tmp <= 18446744073709551615)) (PreH2 : (offset <= 18446744073709551615)) (PreH3 : (shift1 <= 18446744073709551615)) (PreH4 : (m1 <= 18446744073709551615)) (PreH5 : (ne_len <= 18446744073709551615)) (PreH6 : (hs_len <= 18446744073709551615)) (PreH7 : (tmp >= (0 : Int))) (PreH8 : (offset >= (0 : Int))) (PreH9 : (shift1 >= (0 : Int))) (PreH10 : (m1 >= (0 : Int))) (PreH11 : (ne_len >= (0 : Int))) (PreH12 : (hs_len >= (0 : Int))) (PreH13 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH14 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH15 : ((0 : Int) < base)) (PreH16 : ((base + length) <= UINT_MAX)) (PreH17 : ((0 : Int) <= hayoff)) (PreH18 : ((0 : Int) <= needleoff)) (PreH19 : (3 <= ne_len)) (PreH20 : (ne_len <= 256)) (PreH21 : (ne_len <= hs_len)) (PreH22 : (hs_len <= known)) (PreH23 : (known <= haylen)) (PreH24 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH25 : ((hayoff + haylen) < length)) (PreH26 : ((needleoff + ne_len) <= length)) (PreH27 : (length <= INT_MAX)) (PreH28 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH29 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position - m1))) X)) (PreH30 : (ne = needle)) (PreH31 : (m1 = (ne_len - 1))) (PreH32 : (2 <= m1)) (PreH33 : (m1 <= 255)) (PreH34 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH35 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH36 : (1 <= shift1)) (PreH37 : (shift1 <= m1)) (PreH38 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH39 : (m1 <= position)) (PreH40 : (position < known)) (PreH41 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH42 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len (position - m1))) (PreH43 : ((0 : Int) <= tmp)) (PreH44 : (tmp <= m1)) ,
  ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** ((( &( "m1" ) )) # UInt64 |-> (m1))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "search_end" ) )) # Ptr |-> (search_end))
  ** ((( &( "shift1" ) )) # UInt64 |-> (shift1))
  ** ((( &( "offset" ) )) # UInt64 |-> (offset))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
  ** ((( &( "tmp" ) )) # UInt64 |-> (tmp))
|--
  “ (1 <= (hs + ((-base) * sizeof(UCHAR)))) ” &&
  “ ((hs + ((-base) * sizeof(UCHAR))) < length) ”
)

noncomputable def horspool_memmem_refinement_partial_solve_wit_9_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (m1 : Int) (ne : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) ,
forall (PreH1 : (tmp <= 18446744073709551615)) (PreH2 : (offset <= 18446744073709551615)) (PreH3 : (shift1 <= 18446744073709551615)) (PreH4 : (m1 <= 18446744073709551615)) (PreH5 : (ne_len <= 18446744073709551615)) (PreH6 : (hs_len <= 18446744073709551615)) (PreH7 : (tmp >= (0 : Int))) (PreH8 : (offset >= (0 : Int))) (PreH9 : (shift1 >= (0 : Int))) (PreH10 : (m1 >= (0 : Int))) (PreH11 : (ne_len >= (0 : Int))) (PreH12 : (hs_len >= (0 : Int))) (PreH13 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH14 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH15 : ((0 : Int) < base)) (PreH16 : ((base + length) <= UINT_MAX)) (PreH17 : ((0 : Int) <= hayoff)) (PreH18 : ((0 : Int) <= needleoff)) (PreH19 : (3 <= ne_len)) (PreH20 : (ne_len <= 256)) (PreH21 : (ne_len <= hs_len)) (PreH22 : (hs_len <= known)) (PreH23 : (known <= haylen)) (PreH24 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH25 : ((hayoff + haylen) < length)) (PreH26 : ((needleoff + ne_len) <= length)) (PreH27 : (length <= INT_MAX)) (PreH28 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH29 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position - m1))) X)) (PreH30 : (ne = needle)) (PreH31 : (m1 = (ne_len - 1))) (PreH32 : (2 <= m1)) (PreH33 : (m1 <= 255)) (PreH34 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH35 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH36 : (1 <= shift1)) (PreH37 : (shift1 <= m1)) (PreH38 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH39 : (m1 <= position)) (PreH40 : (position < known)) (PreH41 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH42 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len (position - m1))) (PreH43 : ((0 : Int) <= tmp)) (PreH44 : (tmp <= m1)) ,
  ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** ((( &( "m1" ) )) # UInt64 |-> (m1))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "search_end" ) )) # Ptr |-> (search_end))
  ** ((( &( "shift1" ) )) # UInt64 |-> (shift1))
  ** ((( &( "offset" ) )) # UInt64 |-> (offset))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
  ** ((( &( "tmp" ) )) # UInt64 |-> (tmp))
|--
  “ (1 <= (hs + ((-base) * sizeof(UCHAR)))) ”

noncomputable def horspool_memmem_refinement_partial_solve_wit_9_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (m1 : Int) (ne : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) ,
forall (PreH1 : (tmp <= 18446744073709551615)) (PreH2 : (offset <= 18446744073709551615)) (PreH3 : (shift1 <= 18446744073709551615)) (PreH4 : (m1 <= 18446744073709551615)) (PreH5 : (ne_len <= 18446744073709551615)) (PreH6 : (hs_len <= 18446744073709551615)) (PreH7 : (tmp >= (0 : Int))) (PreH8 : (offset >= (0 : Int))) (PreH9 : (shift1 >= (0 : Int))) (PreH10 : (m1 >= (0 : Int))) (PreH11 : (ne_len >= (0 : Int))) (PreH12 : (hs_len >= (0 : Int))) (PreH13 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH14 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH15 : ((0 : Int) < base)) (PreH16 : ((base + length) <= UINT_MAX)) (PreH17 : ((0 : Int) <= hayoff)) (PreH18 : ((0 : Int) <= needleoff)) (PreH19 : (3 <= ne_len)) (PreH20 : (ne_len <= 256)) (PreH21 : (ne_len <= hs_len)) (PreH22 : (hs_len <= known)) (PreH23 : (known <= haylen)) (PreH24 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH25 : ((hayoff + haylen) < length)) (PreH26 : ((needleoff + ne_len) <= length)) (PreH27 : (length <= INT_MAX)) (PreH28 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH29 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position - m1))) X)) (PreH30 : (ne = needle)) (PreH31 : (m1 = (ne_len - 1))) (PreH32 : (2 <= m1)) (PreH33 : (m1 <= 255)) (PreH34 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH35 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH36 : (1 <= shift1)) (PreH37 : (shift1 <= m1)) (PreH38 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH39 : (m1 <= position)) (PreH40 : (position < known)) (PreH41 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH42 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len (position - m1))) (PreH43 : ((0 : Int) <= tmp)) (PreH44 : (tmp <= m1)) ,
  ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** ((( &( "m1" ) )) # UInt64 |-> (m1))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "search_end" ) )) # Ptr |-> (search_end))
  ** ((( &( "shift1" ) )) # UInt64 |-> (shift1))
  ** ((( &( "offset" ) )) # UInt64 |-> (offset))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
  ** ((( &( "tmp" ) )) # UInt64 |-> (tmp))
|--
  “ ((hs + ((-base) * sizeof(UCHAR))) < length) ”

noncomputable def horspool_memmem_refinement_partial_solve_wit_9_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (m1 : Int) (ne : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) ,
forall (PreH1 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH2 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH3 : ((0 : Int) < base)) (PreH4 : ((base + length) <= UINT_MAX)) (PreH5 : ((0 : Int) <= hayoff)) (PreH6 : ((0 : Int) <= needleoff)) (PreH7 : (3 <= ne_len)) (PreH8 : (ne_len <= 256)) (PreH9 : (ne_len <= hs_len)) (PreH10 : (hs_len <= known)) (PreH11 : (known <= haylen)) (PreH12 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH13 : ((hayoff + haylen) < length)) (PreH14 : ((needleoff + ne_len) <= length)) (PreH15 : (length <= INT_MAX)) (PreH16 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH17 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position - m1))) X)) (PreH18 : (ne = needle)) (PreH19 : (m1 = (ne_len - 1))) (PreH20 : (2 <= m1)) (PreH21 : (m1 <= 255)) (PreH22 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH23 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH24 : (1 <= shift1)) (PreH25 : (shift1 <= m1)) (PreH26 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH27 : (m1 <= position)) (PreH28 : (position < known)) (PreH29 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH30 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len (position - m1))) (PreH31 : ((0 : Int) <= tmp)) (PreH32 : (tmp <= m1)) ,
  (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
|--
  “ (hs = (base + ((hs + ((-base) * sizeof(UCHAR))) * sizeof(UCHAR)))) ” &&
  “ (1 <= (hs + ((-base) * sizeof(UCHAR)))) ” &&
  “ ((hs + ((-base) * sizeof(UCHAR))) < length) ” &&
  “ (haystack = (base + (hayoff * sizeof(UCHAR)))) ” &&
  “ (needle = (base + (needleoff * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ((0 : Int) <= hayoff) ” &&
  “ ((0 : Int) <= needleoff) ” &&
  “ (3 <= ne_len) ” &&
  “ (ne_len <= 256) ” &&
  “ (ne_len <= hs_len) ” &&
  “ (hs_len <= known) ” &&
  “ (known <= haylen) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen) ” &&
  “ ((hayoff + haylen) < length) ” &&
  “ ((needleoff + ne_len) <= length) ” &&
  “ (length <= INT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position - m1))) X) ” &&
  “ (ne = needle) ” &&
  “ (m1 = (ne_len - 1)) ” &&
  “ (2 <= m1) ” &&
  “ (m1 <= 255) ” &&
  “ (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1) ” &&
  “ (1 <= shift1) ” &&
  “ (shift1 <= m1) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset) ” &&
  “ (m1 <= position) ” &&
  “ (position < known) ” &&
  “ (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len (position - m1)) ” &&
  “ ((0 : Int) <= tmp) ” &&
  “ (tmp <= m1) ”
  &&  (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)

noncomputable def horspool_memmem_refinement_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  horspool_memmem_refinement_partial_solve_wit_9_pure (programVariables := programVariables) -> horspool_memmem_refinement_partial_solve_wit_9_aux (programVariables := programVariables)

noncomputable def horspool_memmem_refinement_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (m1 : Int) (ne : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) (retval : Int) ,
forall (PreH1 : (retval = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((hs + ((-base) * sizeof(UCHAR))))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 256)) (PreH4 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH5 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH6 : ((0 : Int) < base)) (PreH7 : ((base + length) <= UINT_MAX)) (PreH8 : ((0 : Int) <= hayoff)) (PreH9 : ((0 : Int) <= needleoff)) (PreH10 : (3 <= ne_len)) (PreH11 : (ne_len <= 256)) (PreH12 : (ne_len <= hs_len)) (PreH13 : (hs_len <= known)) (PreH14 : (known <= haylen)) (PreH15 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH16 : ((hayoff + haylen) < length)) (PreH17 : ((needleoff + ne_len) <= length)) (PreH18 : (length <= INT_MAX)) (PreH19 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH20 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position - m1))) X)) (PreH21 : (ne = needle)) (PreH22 : (m1 = (ne_len - 1))) (PreH23 : (2 <= m1)) (PreH24 : (m1 <= 255)) (PreH25 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH26 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH27 : (1 <= shift1)) (PreH28 : (shift1 <= m1)) (PreH29 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH30 : (m1 <= position)) (PreH31 : (position < known)) (PreH32 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH33 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len (position - m1))) (PreH34 : ((0 : Int) <= tmp)) (PreH35 : (tmp <= m1)) ,
  (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
|--
  “ (retval = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((hs + ((-base) * sizeof(UCHAR)))))) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < 256) ” &&
  “ (haystack = (base + (hayoff * sizeof(UCHAR)))) ” &&
  “ (needle = (base + (needleoff * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ((0 : Int) <= hayoff) ” &&
  “ ((0 : Int) <= needleoff) ” &&
  “ (3 <= ne_len) ” &&
  “ (ne_len <= 256) ” &&
  “ (ne_len <= hs_len) ” &&
  “ (hs_len <= known) ” &&
  “ (known <= haylen) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen) ” &&
  “ ((hayoff + haylen) < length) ” &&
  “ ((needleoff + ne_len) <= length) ” &&
  “ (length <= INT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position - m1))) X) ” &&
  “ (ne = needle) ” &&
  “ (m1 = (ne_len - 1)) ” &&
  “ (2 <= m1) ” &&
  “ (m1 <= 255) ” &&
  “ (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1) ” &&
  “ (1 <= shift1) ” &&
  “ (shift1 <= m1) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset) ” &&
  “ (m1 <= position) ” &&
  “ (position < known) ” &&
  “ (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len (position - m1)) ” &&
  “ ((0 : Int) <= tmp) ” &&
  “ (tmp <= m1) ”
  &&  (((( &( "shift" ) ) + (retval * sizeof(UCHAR)))) # UChar |-> ((Znth retval table (0 : Int))))
  ** (ucharArray.missing_i ( &( "shift" ) ) retval (0 : Int) 256 table)
  ** (ucharArray.full base length bytes)

noncomputable def horspool_memmem_refinement_partial_solve_wit_11_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) ,
forall (PreH1 : (m1 >= 15)) (PreH2 : (tmp >= m1)) (PreH3 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH4 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH5 : ((0 : Int) < base)) (PreH6 : ((base + length) <= UINT_MAX)) (PreH7 : ((0 : Int) <= hayoff)) (PreH8 : ((0 : Int) <= needleoff)) (PreH9 : (3 <= ne_len)) (PreH10 : (ne_len <= 256)) (PreH11 : (ne_len <= hs_len)) (PreH12 : (hs_len <= known)) (PreH13 : (known <= haylen)) (PreH14 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH15 : ((hayoff + haylen) < length)) (PreH16 : ((needleoff + ne_len) <= length)) (PreH17 : (length <= INT_MAX)) (PreH18 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH19 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH20 : (ne = needle)) (PreH21 : (m1 = (ne_len - 1))) (PreH22 : (2 <= m1)) (PreH23 : (m1 <= 255)) (PreH24 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH25 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH26 : (1 <= shift1)) (PreH27 : (shift1 <= m1)) (PreH28 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH29 : ((0 : Int) <= position)) (PreH30 : (position <= known)) (PreH31 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH32 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH33 : ((0 : Int) <= tmp)) (PreH34 : (tmp <= m1)) (PreH35 : ((tmp = m1) -> (((position + ne_len) <= known) ∧ (( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((hayoff + position) + m1))) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))))) ,
  ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "m1" ) )) # UInt64 |-> (m1))
  ** ((( &( "search_end" ) )) # Ptr |-> (search_end))
  ** ((( &( "shift1" ) )) # UInt64 |-> (shift1))
  ** ((( &( "offset" ) )) # UInt64 |-> (offset))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
  ** ((( &( "tmp" ) )) # UInt64 |-> (tmp))
|--
  “ (((needleoff + offset) + 8) <= length) ” &&
  “ (((hs + (((-base) + offset) * sizeof(UCHAR))) + 8) <= length) ” &&
  “ ((0 : Int) <= (needleoff + offset)) ” &&
  “ ((0 : Int) <= (hs + (((-base) + offset) * sizeof(UCHAR)))) ” &&
  “ ((needle + (offset * sizeof(UCHAR))) = (base + (needleoff + offset))) ”
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) ,
forall (PreH1 : (tmp <= 18446744073709551615)) (PreH2 : (offset <= 18446744073709551615)) (PreH3 : (shift1 <= 18446744073709551615)) (PreH4 : (m1 <= 18446744073709551615)) (PreH5 : (ne_len <= 18446744073709551615)) (PreH6 : (hs_len <= 18446744073709551615)) (PreH7 : (tmp >= (0 : Int))) (PreH8 : (offset >= (0 : Int))) (PreH9 : (shift1 >= (0 : Int))) (PreH10 : (m1 >= (0 : Int))) (PreH11 : (ne_len >= (0 : Int))) (PreH12 : (hs_len >= (0 : Int))) (PreH13 : (m1 >= 15)) (PreH14 : (tmp >= m1)) (PreH15 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH16 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH17 : ((0 : Int) < base)) (PreH18 : ((base + length) <= UINT_MAX)) (PreH19 : ((0 : Int) <= hayoff)) (PreH20 : ((0 : Int) <= needleoff)) (PreH21 : (3 <= ne_len)) (PreH22 : (ne_len <= 256)) (PreH23 : (ne_len <= hs_len)) (PreH24 : (hs_len <= known)) (PreH25 : (known <= haylen)) (PreH26 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH27 : ((hayoff + haylen) < length)) (PreH28 : ((needleoff + ne_len) <= length)) (PreH29 : (length <= INT_MAX)) (PreH30 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH31 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH32 : (ne = needle)) (PreH33 : (m1 = (ne_len - 1))) (PreH34 : (2 <= m1)) (PreH35 : (m1 <= 255)) (PreH36 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH37 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH38 : (1 <= shift1)) (PreH39 : (shift1 <= m1)) (PreH40 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH41 : ((0 : Int) <= position)) (PreH42 : (position <= known)) (PreH43 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH44 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH45 : ((0 : Int) <= tmp)) (PreH46 : (tmp <= m1)) (PreH47 : ((tmp = m1) -> (((position + ne_len) <= known) ∧ (( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((hayoff + position) + m1))) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))))) ,
  ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "m1" ) )) # UInt64 |-> (m1))
  ** ((( &( "search_end" ) )) # Ptr |-> (search_end))
  ** ((( &( "shift1" ) )) # UInt64 |-> (shift1))
  ** ((( &( "offset" ) )) # UInt64 |-> (offset))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
  ** ((( &( "tmp" ) )) # UInt64 |-> (tmp))
|--
  “ ((needle + (offset * sizeof(UCHAR))) = (base + (needleoff + offset))) ” &&
  “ ((0 : Int) <= (hs + (((-base) + offset) * sizeof(UCHAR)))) ” &&
  “ (((hs + (((-base) + offset) * sizeof(UCHAR))) + 8) <= length) ” &&
  “ (((needleoff + offset) + 8) <= length) ”
)

noncomputable def horspool_memmem_refinement_partial_solve_wit_11_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) ,
forall (PreH1 : (tmp <= 18446744073709551615)) (PreH2 : (offset <= 18446744073709551615)) (PreH3 : (shift1 <= 18446744073709551615)) (PreH4 : (m1 <= 18446744073709551615)) (PreH5 : (ne_len <= 18446744073709551615)) (PreH6 : (hs_len <= 18446744073709551615)) (PreH7 : (tmp >= (0 : Int))) (PreH8 : (offset >= (0 : Int))) (PreH9 : (shift1 >= (0 : Int))) (PreH10 : (m1 >= (0 : Int))) (PreH11 : (ne_len >= (0 : Int))) (PreH12 : (hs_len >= (0 : Int))) (PreH13 : (m1 >= 15)) (PreH14 : (tmp >= m1)) (PreH15 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH16 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH17 : ((0 : Int) < base)) (PreH18 : ((base + length) <= UINT_MAX)) (PreH19 : ((0 : Int) <= hayoff)) (PreH20 : ((0 : Int) <= needleoff)) (PreH21 : (3 <= ne_len)) (PreH22 : (ne_len <= 256)) (PreH23 : (ne_len <= hs_len)) (PreH24 : (hs_len <= known)) (PreH25 : (known <= haylen)) (PreH26 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH27 : ((hayoff + haylen) < length)) (PreH28 : ((needleoff + ne_len) <= length)) (PreH29 : (length <= INT_MAX)) (PreH30 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH31 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH32 : (ne = needle)) (PreH33 : (m1 = (ne_len - 1))) (PreH34 : (2 <= m1)) (PreH35 : (m1 <= 255)) (PreH36 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH37 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH38 : (1 <= shift1)) (PreH39 : (shift1 <= m1)) (PreH40 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH41 : ((0 : Int) <= position)) (PreH42 : (position <= known)) (PreH43 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH44 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH45 : ((0 : Int) <= tmp)) (PreH46 : (tmp <= m1)) (PreH47 : ((tmp = m1) -> (((position + ne_len) <= known) ∧ (( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((hayoff + position) + m1))) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))))) ,
  ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "m1" ) )) # UInt64 |-> (m1))
  ** ((( &( "search_end" ) )) # Ptr |-> (search_end))
  ** ((( &( "shift1" ) )) # UInt64 |-> (shift1))
  ** ((( &( "offset" ) )) # UInt64 |-> (offset))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
  ** ((( &( "tmp" ) )) # UInt64 |-> (tmp))
|--
  “ ((needle + (offset * sizeof(UCHAR))) = (base + (needleoff + offset))) ”

noncomputable def horspool_memmem_refinement_partial_solve_wit_11_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) ,
forall (PreH1 : (tmp <= 18446744073709551615)) (PreH2 : (offset <= 18446744073709551615)) (PreH3 : (shift1 <= 18446744073709551615)) (PreH4 : (m1 <= 18446744073709551615)) (PreH5 : (ne_len <= 18446744073709551615)) (PreH6 : (hs_len <= 18446744073709551615)) (PreH7 : (tmp >= (0 : Int))) (PreH8 : (offset >= (0 : Int))) (PreH9 : (shift1 >= (0 : Int))) (PreH10 : (m1 >= (0 : Int))) (PreH11 : (ne_len >= (0 : Int))) (PreH12 : (hs_len >= (0 : Int))) (PreH13 : (m1 >= 15)) (PreH14 : (tmp >= m1)) (PreH15 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH16 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH17 : ((0 : Int) < base)) (PreH18 : ((base + length) <= UINT_MAX)) (PreH19 : ((0 : Int) <= hayoff)) (PreH20 : ((0 : Int) <= needleoff)) (PreH21 : (3 <= ne_len)) (PreH22 : (ne_len <= 256)) (PreH23 : (ne_len <= hs_len)) (PreH24 : (hs_len <= known)) (PreH25 : (known <= haylen)) (PreH26 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH27 : ((hayoff + haylen) < length)) (PreH28 : ((needleoff + ne_len) <= length)) (PreH29 : (length <= INT_MAX)) (PreH30 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH31 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH32 : (ne = needle)) (PreH33 : (m1 = (ne_len - 1))) (PreH34 : (2 <= m1)) (PreH35 : (m1 <= 255)) (PreH36 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH37 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH38 : (1 <= shift1)) (PreH39 : (shift1 <= m1)) (PreH40 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH41 : ((0 : Int) <= position)) (PreH42 : (position <= known)) (PreH43 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH44 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH45 : ((0 : Int) <= tmp)) (PreH46 : (tmp <= m1)) (PreH47 : ((tmp = m1) -> (((position + ne_len) <= known) ∧ (( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((hayoff + position) + m1))) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))))) ,
  ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "m1" ) )) # UInt64 |-> (m1))
  ** ((( &( "search_end" ) )) # Ptr |-> (search_end))
  ** ((( &( "shift1" ) )) # UInt64 |-> (shift1))
  ** ((( &( "offset" ) )) # UInt64 |-> (offset))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
  ** ((( &( "tmp" ) )) # UInt64 |-> (tmp))
|--
  “ ((0 : Int) <= (hs + (((-base) + offset) * sizeof(UCHAR)))) ”

noncomputable def horspool_memmem_refinement_partial_solve_wit_11_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) ,
forall (PreH1 : (tmp <= 18446744073709551615)) (PreH2 : (offset <= 18446744073709551615)) (PreH3 : (shift1 <= 18446744073709551615)) (PreH4 : (m1 <= 18446744073709551615)) (PreH5 : (ne_len <= 18446744073709551615)) (PreH6 : (hs_len <= 18446744073709551615)) (PreH7 : (tmp >= (0 : Int))) (PreH8 : (offset >= (0 : Int))) (PreH9 : (shift1 >= (0 : Int))) (PreH10 : (m1 >= (0 : Int))) (PreH11 : (ne_len >= (0 : Int))) (PreH12 : (hs_len >= (0 : Int))) (PreH13 : (m1 >= 15)) (PreH14 : (tmp >= m1)) (PreH15 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH16 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH17 : ((0 : Int) < base)) (PreH18 : ((base + length) <= UINT_MAX)) (PreH19 : ((0 : Int) <= hayoff)) (PreH20 : ((0 : Int) <= needleoff)) (PreH21 : (3 <= ne_len)) (PreH22 : (ne_len <= 256)) (PreH23 : (ne_len <= hs_len)) (PreH24 : (hs_len <= known)) (PreH25 : (known <= haylen)) (PreH26 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH27 : ((hayoff + haylen) < length)) (PreH28 : ((needleoff + ne_len) <= length)) (PreH29 : (length <= INT_MAX)) (PreH30 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH31 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH32 : (ne = needle)) (PreH33 : (m1 = (ne_len - 1))) (PreH34 : (2 <= m1)) (PreH35 : (m1 <= 255)) (PreH36 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH37 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH38 : (1 <= shift1)) (PreH39 : (shift1 <= m1)) (PreH40 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH41 : ((0 : Int) <= position)) (PreH42 : (position <= known)) (PreH43 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH44 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH45 : ((0 : Int) <= tmp)) (PreH46 : (tmp <= m1)) (PreH47 : ((tmp = m1) -> (((position + ne_len) <= known) ∧ (( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((hayoff + position) + m1))) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))))) ,
  ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "m1" ) )) # UInt64 |-> (m1))
  ** ((( &( "search_end" ) )) # Ptr |-> (search_end))
  ** ((( &( "shift1" ) )) # UInt64 |-> (shift1))
  ** ((( &( "offset" ) )) # UInt64 |-> (offset))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
  ** ((( &( "tmp" ) )) # UInt64 |-> (tmp))
|--
  “ (((hs + (((-base) + offset) * sizeof(UCHAR))) + 8) <= length) ”

noncomputable def horspool_memmem_refinement_partial_solve_wit_11_pure_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) ,
forall (PreH1 : (tmp <= 18446744073709551615)) (PreH2 : (offset <= 18446744073709551615)) (PreH3 : (shift1 <= 18446744073709551615)) (PreH4 : (m1 <= 18446744073709551615)) (PreH5 : (ne_len <= 18446744073709551615)) (PreH6 : (hs_len <= 18446744073709551615)) (PreH7 : (tmp >= (0 : Int))) (PreH8 : (offset >= (0 : Int))) (PreH9 : (shift1 >= (0 : Int))) (PreH10 : (m1 >= (0 : Int))) (PreH11 : (ne_len >= (0 : Int))) (PreH12 : (hs_len >= (0 : Int))) (PreH13 : (m1 >= 15)) (PreH14 : (tmp >= m1)) (PreH15 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH16 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH17 : ((0 : Int) < base)) (PreH18 : ((base + length) <= UINT_MAX)) (PreH19 : ((0 : Int) <= hayoff)) (PreH20 : ((0 : Int) <= needleoff)) (PreH21 : (3 <= ne_len)) (PreH22 : (ne_len <= 256)) (PreH23 : (ne_len <= hs_len)) (PreH24 : (hs_len <= known)) (PreH25 : (known <= haylen)) (PreH26 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH27 : ((hayoff + haylen) < length)) (PreH28 : ((needleoff + ne_len) <= length)) (PreH29 : (length <= INT_MAX)) (PreH30 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH31 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH32 : (ne = needle)) (PreH33 : (m1 = (ne_len - 1))) (PreH34 : (2 <= m1)) (PreH35 : (m1 <= 255)) (PreH36 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH37 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH38 : (1 <= shift1)) (PreH39 : (shift1 <= m1)) (PreH40 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH41 : ((0 : Int) <= position)) (PreH42 : (position <= known)) (PreH43 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH44 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH45 : ((0 : Int) <= tmp)) (PreH46 : (tmp <= m1)) (PreH47 : ((tmp = m1) -> (((position + ne_len) <= known) ∧ (( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((hayoff + position) + m1))) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))))) ,
  ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "m1" ) )) # UInt64 |-> (m1))
  ** ((( &( "search_end" ) )) # Ptr |-> (search_end))
  ** ((( &( "shift1" ) )) # UInt64 |-> (shift1))
  ** ((( &( "offset" ) )) # UInt64 |-> (offset))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
  ** ((( &( "tmp" ) )) # UInt64 |-> (tmp))
|--
  “ (((needleoff + offset) + 8) <= length) ”

noncomputable def horspool_memmem_refinement_partial_solve_wit_11_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) ,
forall (PreH1 : (m1 >= 15)) (PreH2 : (tmp >= m1)) (PreH3 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH4 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH5 : ((0 : Int) < base)) (PreH6 : ((base + length) <= UINT_MAX)) (PreH7 : ((0 : Int) <= hayoff)) (PreH8 : ((0 : Int) <= needleoff)) (PreH9 : (3 <= ne_len)) (PreH10 : (ne_len <= 256)) (PreH11 : (ne_len <= hs_len)) (PreH12 : (hs_len <= known)) (PreH13 : (known <= haylen)) (PreH14 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH15 : ((hayoff + haylen) < length)) (PreH16 : ((needleoff + ne_len) <= length)) (PreH17 : (length <= INT_MAX)) (PreH18 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH19 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH20 : (ne = needle)) (PreH21 : (m1 = (ne_len - 1))) (PreH22 : (2 <= m1)) (PreH23 : (m1 <= 255)) (PreH24 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH25 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH26 : (1 <= shift1)) (PreH27 : (shift1 <= m1)) (PreH28 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH29 : ((0 : Int) <= position)) (PreH30 : (position <= known)) (PreH31 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH32 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH33 : ((0 : Int) <= tmp)) (PreH34 : (tmp <= m1)) (PreH35 : ((tmp = m1) -> (((position + ne_len) <= known) ∧ (( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((hayoff + position) + m1))) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))))) ,
  (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
|--
  “ ((hs + (offset * sizeof(UCHAR))) = (base + (hs + (((-base) + offset) * sizeof(UCHAR))))) ” &&
  “ ((ne + (offset * sizeof(UCHAR))) = (base + (needleoff + offset))) ” &&
  “ ((0 : Int) <= (hs + (((-base) + offset) * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) <= (needleoff + offset)) ” &&
  “ ((0 : Int) <= 8) ” &&
  “ (((hs + (((-base) + offset) * sizeof(UCHAR))) + 8) <= length) ” &&
  “ (((needleoff + offset) + 8) <= length) ” &&
  “ (m1 >= 15) ” &&
  “ (tmp >= m1) ” &&
  “ (haystack = (base + (hayoff * sizeof(UCHAR)))) ” &&
  “ (needle = (base + (needleoff * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ((0 : Int) <= hayoff) ” &&
  “ ((0 : Int) <= needleoff) ” &&
  “ (3 <= ne_len) ” &&
  “ (ne_len <= 256) ” &&
  “ (ne_len <= hs_len) ” &&
  “ (hs_len <= known) ” &&
  “ (known <= haylen) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen) ” &&
  “ ((hayoff + haylen) < length) ” &&
  “ ((needleoff + ne_len) <= length) ” &&
  “ (length <= INT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X) ” &&
  “ (ne = needle) ” &&
  “ (m1 = (ne_len - 1)) ” &&
  “ (2 <= m1) ” &&
  “ (m1 <= 255) ” &&
  “ (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1) ” &&
  “ (1 <= shift1) ” &&
  “ (shift1 <= m1) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset) ” &&
  “ ((0 : Int) <= position) ” &&
  “ (position <= known) ” &&
  “ (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position) ” &&
  “ ((0 : Int) <= tmp) ” &&
  “ (tmp <= m1) ” &&
  “ ((tmp = m1) -> (((position + ne_len) <= known) ∧ (( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((hayoff + position) + m1))) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1)))))) ”
  &&  (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)

noncomputable def horspool_memmem_refinement_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  horspool_memmem_refinement_partial_solve_wit_11_pure (programVariables := programVariables) -> horspool_memmem_refinement_partial_solve_wit_11_aux (programVariables := programVariables)

noncomputable def horspool_memmem_refinement_partial_solve_wit_12_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) ,
forall (PreH1 : (m1 < 15)) (PreH2 : (tmp >= m1)) (PreH3 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH4 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH5 : ((0 : Int) < base)) (PreH6 : ((base + length) <= UINT_MAX)) (PreH7 : ((0 : Int) <= hayoff)) (PreH8 : ((0 : Int) <= needleoff)) (PreH9 : (3 <= ne_len)) (PreH10 : (ne_len <= 256)) (PreH11 : (ne_len <= hs_len)) (PreH12 : (hs_len <= known)) (PreH13 : (known <= haylen)) (PreH14 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH15 : ((hayoff + haylen) < length)) (PreH16 : ((needleoff + ne_len) <= length)) (PreH17 : (length <= INT_MAX)) (PreH18 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH19 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH20 : (ne = needle)) (PreH21 : (m1 = (ne_len - 1))) (PreH22 : (2 <= m1)) (PreH23 : (m1 <= 255)) (PreH24 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH25 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH26 : (1 <= shift1)) (PreH27 : (shift1 <= m1)) (PreH28 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH29 : ((0 : Int) <= position)) (PreH30 : (position <= known)) (PreH31 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH32 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH33 : ((0 : Int) <= tmp)) (PreH34 : (tmp <= m1)) (PreH35 : ((tmp = m1) -> (((position + ne_len) <= known) ∧ (( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((hayoff + position) + m1))) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))))) ,
  ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "m1" ) )) # UInt64 |-> (m1))
  ** ((( &( "search_end" ) )) # Ptr |-> (search_end))
  ** ((( &( "shift1" ) )) # UInt64 |-> (shift1))
  ** ((( &( "offset" ) )) # UInt64 |-> (offset))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
  ** ((( &( "tmp" ) )) # UInt64 |-> (tmp))
|--
  “ (((hs + ((-base) * sizeof(UCHAR))) + (ne_len - 1)) <= length) ” &&
  “ ((0 : Int) <= (hs + ((-base) * sizeof(UCHAR)))) ” &&
  “ (needle = (base + needleoff)) ”
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) ,
forall (PreH1 : (tmp <= 18446744073709551615)) (PreH2 : (offset <= 18446744073709551615)) (PreH3 : (shift1 <= 18446744073709551615)) (PreH4 : (m1 <= 18446744073709551615)) (PreH5 : (ne_len <= 18446744073709551615)) (PreH6 : (hs_len <= 18446744073709551615)) (PreH7 : (tmp >= (0 : Int))) (PreH8 : (offset >= (0 : Int))) (PreH9 : (shift1 >= (0 : Int))) (PreH10 : (m1 >= (0 : Int))) (PreH11 : (ne_len >= (0 : Int))) (PreH12 : (hs_len >= (0 : Int))) (PreH13 : (m1 < 15)) (PreH14 : (tmp >= m1)) (PreH15 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH16 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH17 : ((0 : Int) < base)) (PreH18 : ((base + length) <= UINT_MAX)) (PreH19 : ((0 : Int) <= hayoff)) (PreH20 : ((0 : Int) <= needleoff)) (PreH21 : (3 <= ne_len)) (PreH22 : (ne_len <= 256)) (PreH23 : (ne_len <= hs_len)) (PreH24 : (hs_len <= known)) (PreH25 : (known <= haylen)) (PreH26 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH27 : ((hayoff + haylen) < length)) (PreH28 : ((needleoff + ne_len) <= length)) (PreH29 : (length <= INT_MAX)) (PreH30 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH31 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH32 : (ne = needle)) (PreH33 : (m1 = (ne_len - 1))) (PreH34 : (2 <= m1)) (PreH35 : (m1 <= 255)) (PreH36 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH37 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH38 : (1 <= shift1)) (PreH39 : (shift1 <= m1)) (PreH40 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH41 : ((0 : Int) <= position)) (PreH42 : (position <= known)) (PreH43 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH44 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH45 : ((0 : Int) <= tmp)) (PreH46 : (tmp <= m1)) (PreH47 : ((tmp = m1) -> (((position + ne_len) <= known) ∧ (( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((hayoff + position) + m1))) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))))) ,
  ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "m1" ) )) # UInt64 |-> (m1))
  ** ((( &( "search_end" ) )) # Ptr |-> (search_end))
  ** ((( &( "shift1" ) )) # UInt64 |-> (shift1))
  ** ((( &( "offset" ) )) # UInt64 |-> (offset))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
  ** ((( &( "tmp" ) )) # UInt64 |-> (tmp))
|--
  “ (needle = (base + needleoff)) ” &&
  “ ((0 : Int) <= (hs + ((-base) * sizeof(UCHAR)))) ” &&
  “ (((hs + ((-base) * sizeof(UCHAR))) + (ne_len - 1)) <= length) ”
)

noncomputable def horspool_memmem_refinement_partial_solve_wit_12_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) ,
forall (PreH1 : (tmp <= 18446744073709551615)) (PreH2 : (offset <= 18446744073709551615)) (PreH3 : (shift1 <= 18446744073709551615)) (PreH4 : (m1 <= 18446744073709551615)) (PreH5 : (ne_len <= 18446744073709551615)) (PreH6 : (hs_len <= 18446744073709551615)) (PreH7 : (tmp >= (0 : Int))) (PreH8 : (offset >= (0 : Int))) (PreH9 : (shift1 >= (0 : Int))) (PreH10 : (m1 >= (0 : Int))) (PreH11 : (ne_len >= (0 : Int))) (PreH12 : (hs_len >= (0 : Int))) (PreH13 : (m1 < 15)) (PreH14 : (tmp >= m1)) (PreH15 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH16 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH17 : ((0 : Int) < base)) (PreH18 : ((base + length) <= UINT_MAX)) (PreH19 : ((0 : Int) <= hayoff)) (PreH20 : ((0 : Int) <= needleoff)) (PreH21 : (3 <= ne_len)) (PreH22 : (ne_len <= 256)) (PreH23 : (ne_len <= hs_len)) (PreH24 : (hs_len <= known)) (PreH25 : (known <= haylen)) (PreH26 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH27 : ((hayoff + haylen) < length)) (PreH28 : ((needleoff + ne_len) <= length)) (PreH29 : (length <= INT_MAX)) (PreH30 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH31 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH32 : (ne = needle)) (PreH33 : (m1 = (ne_len - 1))) (PreH34 : (2 <= m1)) (PreH35 : (m1 <= 255)) (PreH36 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH37 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH38 : (1 <= shift1)) (PreH39 : (shift1 <= m1)) (PreH40 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH41 : ((0 : Int) <= position)) (PreH42 : (position <= known)) (PreH43 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH44 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH45 : ((0 : Int) <= tmp)) (PreH46 : (tmp <= m1)) (PreH47 : ((tmp = m1) -> (((position + ne_len) <= known) ∧ (( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((hayoff + position) + m1))) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))))) ,
  ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "m1" ) )) # UInt64 |-> (m1))
  ** ((( &( "search_end" ) )) # Ptr |-> (search_end))
  ** ((( &( "shift1" ) )) # UInt64 |-> (shift1))
  ** ((( &( "offset" ) )) # UInt64 |-> (offset))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
  ** ((( &( "tmp" ) )) # UInt64 |-> (tmp))
|--
  “ (needle = (base + needleoff)) ”

noncomputable def horspool_memmem_refinement_partial_solve_wit_12_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) ,
forall (PreH1 : (tmp <= 18446744073709551615)) (PreH2 : (offset <= 18446744073709551615)) (PreH3 : (shift1 <= 18446744073709551615)) (PreH4 : (m1 <= 18446744073709551615)) (PreH5 : (ne_len <= 18446744073709551615)) (PreH6 : (hs_len <= 18446744073709551615)) (PreH7 : (tmp >= (0 : Int))) (PreH8 : (offset >= (0 : Int))) (PreH9 : (shift1 >= (0 : Int))) (PreH10 : (m1 >= (0 : Int))) (PreH11 : (ne_len >= (0 : Int))) (PreH12 : (hs_len >= (0 : Int))) (PreH13 : (m1 < 15)) (PreH14 : (tmp >= m1)) (PreH15 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH16 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH17 : ((0 : Int) < base)) (PreH18 : ((base + length) <= UINT_MAX)) (PreH19 : ((0 : Int) <= hayoff)) (PreH20 : ((0 : Int) <= needleoff)) (PreH21 : (3 <= ne_len)) (PreH22 : (ne_len <= 256)) (PreH23 : (ne_len <= hs_len)) (PreH24 : (hs_len <= known)) (PreH25 : (known <= haylen)) (PreH26 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH27 : ((hayoff + haylen) < length)) (PreH28 : ((needleoff + ne_len) <= length)) (PreH29 : (length <= INT_MAX)) (PreH30 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH31 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH32 : (ne = needle)) (PreH33 : (m1 = (ne_len - 1))) (PreH34 : (2 <= m1)) (PreH35 : (m1 <= 255)) (PreH36 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH37 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH38 : (1 <= shift1)) (PreH39 : (shift1 <= m1)) (PreH40 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH41 : ((0 : Int) <= position)) (PreH42 : (position <= known)) (PreH43 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH44 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH45 : ((0 : Int) <= tmp)) (PreH46 : (tmp <= m1)) (PreH47 : ((tmp = m1) -> (((position + ne_len) <= known) ∧ (( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((hayoff + position) + m1))) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))))) ,
  ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "m1" ) )) # UInt64 |-> (m1))
  ** ((( &( "search_end" ) )) # Ptr |-> (search_end))
  ** ((( &( "shift1" ) )) # UInt64 |-> (shift1))
  ** ((( &( "offset" ) )) # UInt64 |-> (offset))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
  ** ((( &( "tmp" ) )) # UInt64 |-> (tmp))
|--
  “ ((0 : Int) <= (hs + ((-base) * sizeof(UCHAR)))) ”

noncomputable def horspool_memmem_refinement_partial_solve_wit_12_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) ,
forall (PreH1 : (tmp <= 18446744073709551615)) (PreH2 : (offset <= 18446744073709551615)) (PreH3 : (shift1 <= 18446744073709551615)) (PreH4 : (m1 <= 18446744073709551615)) (PreH5 : (ne_len <= 18446744073709551615)) (PreH6 : (hs_len <= 18446744073709551615)) (PreH7 : (tmp >= (0 : Int))) (PreH8 : (offset >= (0 : Int))) (PreH9 : (shift1 >= (0 : Int))) (PreH10 : (m1 >= (0 : Int))) (PreH11 : (ne_len >= (0 : Int))) (PreH12 : (hs_len >= (0 : Int))) (PreH13 : (m1 < 15)) (PreH14 : (tmp >= m1)) (PreH15 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH16 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH17 : ((0 : Int) < base)) (PreH18 : ((base + length) <= UINT_MAX)) (PreH19 : ((0 : Int) <= hayoff)) (PreH20 : ((0 : Int) <= needleoff)) (PreH21 : (3 <= ne_len)) (PreH22 : (ne_len <= 256)) (PreH23 : (ne_len <= hs_len)) (PreH24 : (hs_len <= known)) (PreH25 : (known <= haylen)) (PreH26 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH27 : ((hayoff + haylen) < length)) (PreH28 : ((needleoff + ne_len) <= length)) (PreH29 : (length <= INT_MAX)) (PreH30 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH31 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH32 : (ne = needle)) (PreH33 : (m1 = (ne_len - 1))) (PreH34 : (2 <= m1)) (PreH35 : (m1 <= 255)) (PreH36 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH37 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH38 : (1 <= shift1)) (PreH39 : (shift1 <= m1)) (PreH40 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH41 : ((0 : Int) <= position)) (PreH42 : (position <= known)) (PreH43 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH44 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH45 : ((0 : Int) <= tmp)) (PreH46 : (tmp <= m1)) (PreH47 : ((tmp = m1) -> (((position + ne_len) <= known) ∧ (( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((hayoff + position) + m1))) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))))) ,
  ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "m1" ) )) # UInt64 |-> (m1))
  ** ((( &( "search_end" ) )) # Ptr |-> (search_end))
  ** ((( &( "shift1" ) )) # UInt64 |-> (shift1))
  ** ((( &( "offset" ) )) # UInt64 |-> (offset))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
  ** ((( &( "tmp" ) )) # UInt64 |-> (tmp))
|--
  “ (((hs + ((-base) * sizeof(UCHAR))) + (ne_len - 1)) <= length) ”

noncomputable def horspool_memmem_refinement_partial_solve_wit_12_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) ,
forall (PreH1 : (m1 < 15)) (PreH2 : (tmp >= m1)) (PreH3 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH4 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH5 : ((0 : Int) < base)) (PreH6 : ((base + length) <= UINT_MAX)) (PreH7 : ((0 : Int) <= hayoff)) (PreH8 : ((0 : Int) <= needleoff)) (PreH9 : (3 <= ne_len)) (PreH10 : (ne_len <= 256)) (PreH11 : (ne_len <= hs_len)) (PreH12 : (hs_len <= known)) (PreH13 : (known <= haylen)) (PreH14 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH15 : ((hayoff + haylen) < length)) (PreH16 : ((needleoff + ne_len) <= length)) (PreH17 : (length <= INT_MAX)) (PreH18 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH19 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH20 : (ne = needle)) (PreH21 : (m1 = (ne_len - 1))) (PreH22 : (2 <= m1)) (PreH23 : (m1 <= 255)) (PreH24 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH25 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH26 : (1 <= shift1)) (PreH27 : (shift1 <= m1)) (PreH28 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH29 : ((0 : Int) <= position)) (PreH30 : (position <= known)) (PreH31 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH32 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH33 : ((0 : Int) <= tmp)) (PreH34 : (tmp <= m1)) (PreH35 : ((tmp = m1) -> (((position + ne_len) <= known) ∧ (( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((hayoff + position) + m1))) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))))) ,
  (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
|--
  “ (hs = (base + (hs + ((-base) * sizeof(UCHAR))))) ” &&
  “ (ne = (base + needleoff)) ” &&
  “ ((0 : Int) <= (hs + ((-base) * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) <= needleoff) ” &&
  “ ((0 : Int) <= m1) ” &&
  “ (((hs + ((-base) * sizeof(UCHAR))) + m1) <= length) ” &&
  “ ((needleoff + m1) <= length) ” &&
  “ (m1 < 15) ” &&
  “ (tmp >= m1) ” &&
  “ (haystack = (base + (hayoff * sizeof(UCHAR)))) ” &&
  “ (needle = (base + (needleoff * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ((0 : Int) <= hayoff) ” &&
  “ ((0 : Int) <= needleoff) ” &&
  “ (3 <= ne_len) ” &&
  “ (ne_len <= 256) ” &&
  “ (ne_len <= hs_len) ” &&
  “ (hs_len <= known) ” &&
  “ (known <= haylen) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen) ” &&
  “ ((hayoff + haylen) < length) ” &&
  “ ((needleoff + ne_len) <= length) ” &&
  “ (length <= INT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X) ” &&
  “ (ne = needle) ” &&
  “ (m1 = (ne_len - 1)) ” &&
  “ (2 <= m1) ” &&
  “ (m1 <= 255) ” &&
  “ (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1) ” &&
  “ (1 <= shift1) ” &&
  “ (shift1 <= m1) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset) ” &&
  “ ((0 : Int) <= position) ” &&
  “ (position <= known) ” &&
  “ (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position) ” &&
  “ ((0 : Int) <= tmp) ” &&
  “ (tmp <= m1) ” &&
  “ ((tmp = m1) -> (((position + ne_len) <= known) ∧ (( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((hayoff + position) + m1))) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1)))))) ”
  &&  (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)

noncomputable def horspool_memmem_refinement_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  horspool_memmem_refinement_partial_solve_wit_12_pure (programVariables := programVariables) -> horspool_memmem_refinement_partial_solve_wit_12_aux (programVariables := programVariables)

noncomputable def horspool_memmem_refinement_partial_solve_wit_13_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + (((-base) + offset) * sizeof(UCHAR))) (needleoff + offset) 8 retval)) (PreH3 : (INT_MIN <= retval)) (PreH4 : (retval <= INT_MAX)) (PreH5 : (m1 >= 15)) (PreH6 : (tmp >= m1)) (PreH7 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH8 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH9 : ((0 : Int) < base)) (PreH10 : ((base + length) <= UINT_MAX)) (PreH11 : ((0 : Int) <= hayoff)) (PreH12 : ((0 : Int) <= needleoff)) (PreH13 : (3 <= ne_len)) (PreH14 : (ne_len <= 256)) (PreH15 : (ne_len <= hs_len)) (PreH16 : (hs_len <= known)) (PreH17 : (known <= haylen)) (PreH18 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH19 : ((hayoff + haylen) < length)) (PreH20 : ((needleoff + ne_len) <= length)) (PreH21 : (length <= INT_MAX)) (PreH22 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH23 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH24 : (ne = needle)) (PreH25 : (m1 = (ne_len - 1))) (PreH26 : (2 <= m1)) (PreH27 : (m1 <= 255)) (PreH28 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH29 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH30 : (1 <= shift1)) (PreH31 : (shift1 <= m1)) (PreH32 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH33 : ((0 : Int) <= position)) (PreH34 : (position <= known)) (PreH35 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH36 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH37 : ((0 : Int) <= tmp)) (PreH38 : (tmp <= m1)) (PreH39 : ((tmp = m1) -> (((position + ne_len) <= known) ∧ (( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((hayoff + position) + m1))) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))))) ,
  (ucharArray.full base length bytes)
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "m1" ) )) # UInt64 |-> (m1))
  ** ((( &( "search_end" ) )) # Ptr |-> (search_end))
  ** ((( &( "shift1" ) )) # UInt64 |-> (shift1))
  ** ((( &( "offset" ) )) # UInt64 |-> (offset))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
  ** ((( &( "tmp" ) )) # UInt64 |-> (tmp))
|--
  “ (((hs + ((-base) * sizeof(UCHAR))) + (ne_len - 1)) <= length) ” &&
  “ ((0 : Int) <= (hs + ((-base) * sizeof(UCHAR)))) ” &&
  “ (needle = (base + needleoff)) ”
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) (retval : Int) ,
forall (PreH1 : (tmp <= 18446744073709551615)) (PreH2 : (offset <= 18446744073709551615)) (PreH3 : (shift1 <= 18446744073709551615)) (PreH4 : (m1 <= 18446744073709551615)) (PreH5 : (ne_len <= 18446744073709551615)) (PreH6 : (hs_len <= 18446744073709551615)) (PreH7 : (tmp >= (0 : Int))) (PreH8 : (offset >= (0 : Int))) (PreH9 : (shift1 >= (0 : Int))) (PreH10 : (m1 >= (0 : Int))) (PreH11 : (ne_len >= (0 : Int))) (PreH12 : (hs_len >= (0 : Int))) (PreH13 : (retval = (0 : Int))) (PreH14 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + (((-base) + offset) * sizeof(UCHAR))) (needleoff + offset) 8 retval)) (PreH15 : (INT_MIN <= retval)) (PreH16 : (retval <= INT_MAX)) (PreH17 : (m1 >= 15)) (PreH18 : (tmp >= m1)) (PreH19 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH20 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH21 : ((0 : Int) < base)) (PreH22 : ((base + length) <= UINT_MAX)) (PreH23 : ((0 : Int) <= hayoff)) (PreH24 : ((0 : Int) <= needleoff)) (PreH25 : (3 <= ne_len)) (PreH26 : (ne_len <= 256)) (PreH27 : (ne_len <= hs_len)) (PreH28 : (hs_len <= known)) (PreH29 : (known <= haylen)) (PreH30 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH31 : ((hayoff + haylen) < length)) (PreH32 : ((needleoff + ne_len) <= length)) (PreH33 : (length <= INT_MAX)) (PreH34 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH35 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH36 : (ne = needle)) (PreH37 : (m1 = (ne_len - 1))) (PreH38 : (2 <= m1)) (PreH39 : (m1 <= 255)) (PreH40 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH41 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH42 : (1 <= shift1)) (PreH43 : (shift1 <= m1)) (PreH44 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH45 : ((0 : Int) <= position)) (PreH46 : (position <= known)) (PreH47 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH48 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH49 : ((0 : Int) <= tmp)) (PreH50 : (tmp <= m1)) (PreH51 : ((tmp = m1) -> (((position + ne_len) <= known) ∧ (( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((hayoff + position) + m1))) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))))) ,
  (ucharArray.full base length bytes)
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "m1" ) )) # UInt64 |-> (m1))
  ** ((( &( "search_end" ) )) # Ptr |-> (search_end))
  ** ((( &( "shift1" ) )) # UInt64 |-> (shift1))
  ** ((( &( "offset" ) )) # UInt64 |-> (offset))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
  ** ((( &( "tmp" ) )) # UInt64 |-> (tmp))
|--
  “ (needle = (base + needleoff)) ” &&
  “ ((0 : Int) <= (hs + ((-base) * sizeof(UCHAR)))) ” &&
  “ (((hs + ((-base) * sizeof(UCHAR))) + (ne_len - 1)) <= length) ”
)

noncomputable def horspool_memmem_refinement_partial_solve_wit_13_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) (retval : Int) ,
forall (PreH1 : (tmp <= 18446744073709551615)) (PreH2 : (offset <= 18446744073709551615)) (PreH3 : (shift1 <= 18446744073709551615)) (PreH4 : (m1 <= 18446744073709551615)) (PreH5 : (ne_len <= 18446744073709551615)) (PreH6 : (hs_len <= 18446744073709551615)) (PreH7 : (tmp >= (0 : Int))) (PreH8 : (offset >= (0 : Int))) (PreH9 : (shift1 >= (0 : Int))) (PreH10 : (m1 >= (0 : Int))) (PreH11 : (ne_len >= (0 : Int))) (PreH12 : (hs_len >= (0 : Int))) (PreH13 : (retval = (0 : Int))) (PreH14 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + (((-base) + offset) * sizeof(UCHAR))) (needleoff + offset) 8 retval)) (PreH15 : (INT_MIN <= retval)) (PreH16 : (retval <= INT_MAX)) (PreH17 : (m1 >= 15)) (PreH18 : (tmp >= m1)) (PreH19 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH20 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH21 : ((0 : Int) < base)) (PreH22 : ((base + length) <= UINT_MAX)) (PreH23 : ((0 : Int) <= hayoff)) (PreH24 : ((0 : Int) <= needleoff)) (PreH25 : (3 <= ne_len)) (PreH26 : (ne_len <= 256)) (PreH27 : (ne_len <= hs_len)) (PreH28 : (hs_len <= known)) (PreH29 : (known <= haylen)) (PreH30 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH31 : ((hayoff + haylen) < length)) (PreH32 : ((needleoff + ne_len) <= length)) (PreH33 : (length <= INT_MAX)) (PreH34 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH35 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH36 : (ne = needle)) (PreH37 : (m1 = (ne_len - 1))) (PreH38 : (2 <= m1)) (PreH39 : (m1 <= 255)) (PreH40 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH41 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH42 : (1 <= shift1)) (PreH43 : (shift1 <= m1)) (PreH44 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH45 : ((0 : Int) <= position)) (PreH46 : (position <= known)) (PreH47 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH48 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH49 : ((0 : Int) <= tmp)) (PreH50 : (tmp <= m1)) (PreH51 : ((tmp = m1) -> (((position + ne_len) <= known) ∧ (( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((hayoff + position) + m1))) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))))) ,
  (ucharArray.full base length bytes)
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "m1" ) )) # UInt64 |-> (m1))
  ** ((( &( "search_end" ) )) # Ptr |-> (search_end))
  ** ((( &( "shift1" ) )) # UInt64 |-> (shift1))
  ** ((( &( "offset" ) )) # UInt64 |-> (offset))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
  ** ((( &( "tmp" ) )) # UInt64 |-> (tmp))
|--
  “ (needle = (base + needleoff)) ”

noncomputable def horspool_memmem_refinement_partial_solve_wit_13_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) (retval : Int) ,
forall (PreH1 : (tmp <= 18446744073709551615)) (PreH2 : (offset <= 18446744073709551615)) (PreH3 : (shift1 <= 18446744073709551615)) (PreH4 : (m1 <= 18446744073709551615)) (PreH5 : (ne_len <= 18446744073709551615)) (PreH6 : (hs_len <= 18446744073709551615)) (PreH7 : (tmp >= (0 : Int))) (PreH8 : (offset >= (0 : Int))) (PreH9 : (shift1 >= (0 : Int))) (PreH10 : (m1 >= (0 : Int))) (PreH11 : (ne_len >= (0 : Int))) (PreH12 : (hs_len >= (0 : Int))) (PreH13 : (retval = (0 : Int))) (PreH14 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + (((-base) + offset) * sizeof(UCHAR))) (needleoff + offset) 8 retval)) (PreH15 : (INT_MIN <= retval)) (PreH16 : (retval <= INT_MAX)) (PreH17 : (m1 >= 15)) (PreH18 : (tmp >= m1)) (PreH19 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH20 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH21 : ((0 : Int) < base)) (PreH22 : ((base + length) <= UINT_MAX)) (PreH23 : ((0 : Int) <= hayoff)) (PreH24 : ((0 : Int) <= needleoff)) (PreH25 : (3 <= ne_len)) (PreH26 : (ne_len <= 256)) (PreH27 : (ne_len <= hs_len)) (PreH28 : (hs_len <= known)) (PreH29 : (known <= haylen)) (PreH30 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH31 : ((hayoff + haylen) < length)) (PreH32 : ((needleoff + ne_len) <= length)) (PreH33 : (length <= INT_MAX)) (PreH34 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH35 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH36 : (ne = needle)) (PreH37 : (m1 = (ne_len - 1))) (PreH38 : (2 <= m1)) (PreH39 : (m1 <= 255)) (PreH40 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH41 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH42 : (1 <= shift1)) (PreH43 : (shift1 <= m1)) (PreH44 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH45 : ((0 : Int) <= position)) (PreH46 : (position <= known)) (PreH47 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH48 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH49 : ((0 : Int) <= tmp)) (PreH50 : (tmp <= m1)) (PreH51 : ((tmp = m1) -> (((position + ne_len) <= known) ∧ (( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((hayoff + position) + m1))) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))))) ,
  (ucharArray.full base length bytes)
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "m1" ) )) # UInt64 |-> (m1))
  ** ((( &( "search_end" ) )) # Ptr |-> (search_end))
  ** ((( &( "shift1" ) )) # UInt64 |-> (shift1))
  ** ((( &( "offset" ) )) # UInt64 |-> (offset))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
  ** ((( &( "tmp" ) )) # UInt64 |-> (tmp))
|--
  “ ((0 : Int) <= (hs + ((-base) * sizeof(UCHAR)))) ”

noncomputable def horspool_memmem_refinement_partial_solve_wit_13_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) (retval : Int) ,
forall (PreH1 : (tmp <= 18446744073709551615)) (PreH2 : (offset <= 18446744073709551615)) (PreH3 : (shift1 <= 18446744073709551615)) (PreH4 : (m1 <= 18446744073709551615)) (PreH5 : (ne_len <= 18446744073709551615)) (PreH6 : (hs_len <= 18446744073709551615)) (PreH7 : (tmp >= (0 : Int))) (PreH8 : (offset >= (0 : Int))) (PreH9 : (shift1 >= (0 : Int))) (PreH10 : (m1 >= (0 : Int))) (PreH11 : (ne_len >= (0 : Int))) (PreH12 : (hs_len >= (0 : Int))) (PreH13 : (retval = (0 : Int))) (PreH14 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + (((-base) + offset) * sizeof(UCHAR))) (needleoff + offset) 8 retval)) (PreH15 : (INT_MIN <= retval)) (PreH16 : (retval <= INT_MAX)) (PreH17 : (m1 >= 15)) (PreH18 : (tmp >= m1)) (PreH19 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH20 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH21 : ((0 : Int) < base)) (PreH22 : ((base + length) <= UINT_MAX)) (PreH23 : ((0 : Int) <= hayoff)) (PreH24 : ((0 : Int) <= needleoff)) (PreH25 : (3 <= ne_len)) (PreH26 : (ne_len <= 256)) (PreH27 : (ne_len <= hs_len)) (PreH28 : (hs_len <= known)) (PreH29 : (known <= haylen)) (PreH30 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH31 : ((hayoff + haylen) < length)) (PreH32 : ((needleoff + ne_len) <= length)) (PreH33 : (length <= INT_MAX)) (PreH34 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH35 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH36 : (ne = needle)) (PreH37 : (m1 = (ne_len - 1))) (PreH38 : (2 <= m1)) (PreH39 : (m1 <= 255)) (PreH40 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH41 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH42 : (1 <= shift1)) (PreH43 : (shift1 <= m1)) (PreH44 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH45 : ((0 : Int) <= position)) (PreH46 : (position <= known)) (PreH47 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH48 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH49 : ((0 : Int) <= tmp)) (PreH50 : (tmp <= m1)) (PreH51 : ((tmp = m1) -> (((position + ne_len) <= known) ∧ (( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((hayoff + position) + m1))) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))))) ,
  (ucharArray.full base length bytes)
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "hs_len" ) )) # UInt64 |-> (hs_len))
  ** ((( &( "ne_len" ) )) # UInt64 |-> (ne_len))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "m1" ) )) # UInt64 |-> (m1))
  ** ((( &( "search_end" ) )) # Ptr |-> (search_end))
  ** ((( &( "shift1" ) )) # UInt64 |-> (shift1))
  ** ((( &( "offset" ) )) # UInt64 |-> (offset))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
  ** ((( &( "tmp" ) )) # UInt64 |-> (tmp))
|--
  “ (((hs + ((-base) * sizeof(UCHAR))) + (ne_len - 1)) <= length) ”

noncomputable def horspool_memmem_refinement_partial_solve_wit_13_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) (table : (List Int)) (position : Int) (known : Int) (ne : Int) (m1 : Int) (search_end : Int) (shift1 : Int) (offset : Int) (hs : Int) (tmp : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + (((-base) + offset) * sizeof(UCHAR))) (needleoff + offset) 8 retval)) (PreH3 : (INT_MIN <= retval)) (PreH4 : (retval <= INT_MAX)) (PreH5 : (m1 >= 15)) (PreH6 : (tmp >= m1)) (PreH7 : (haystack = (base + (hayoff * sizeof(UCHAR))))) (PreH8 : (needle = (base + (needleoff * sizeof(UCHAR))))) (PreH9 : ((0 : Int) < base)) (PreH10 : ((base + length) <= UINT_MAX)) (PreH11 : ((0 : Int) <= hayoff)) (PreH12 : ((0 : Int) <= needleoff)) (PreH13 : (3 <= ne_len)) (PreH14 : (ne_len <= 256)) (PreH15 : (ne_len <= hs_len)) (PreH16 : (hs_len <= known)) (PreH17 : (known <= haylen)) (PreH18 : ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen)) (PreH19 : ((hayoff + haylen) < length)) (PreH20 : ((needleoff + ne_len) <= length)) (PreH21 : (length <= INT_MAX)) (PreH22 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len)) (PreH23 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X)) (PreH24 : (ne = needle)) (PreH25 : (m1 = (ne_len - 1))) (PreH26 : (2 <= m1)) (PreH27 : (m1 <= 255)) (PreH28 : (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR))))) (PreH29 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1)) (PreH30 : (1 <= shift1)) (PreH31 : (shift1 <= m1)) (PreH32 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset)) (PreH33 : ((0 : Int) <= position)) (PreH34 : (position <= known)) (PreH35 : (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR))))) (PreH36 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position)) (PreH37 : ((0 : Int) <= tmp)) (PreH38 : (tmp <= m1)) (PreH39 : ((tmp = m1) -> (((position + ne_len) <= known) ∧ (( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((hayoff + position) + m1))) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1))))))) ,
  (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)
|--
  “ (hs = (base + (hs + ((-base) * sizeof(UCHAR))))) ” &&
  “ (ne = (base + needleoff)) ” &&
  “ ((0 : Int) <= (hs + ((-base) * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) <= needleoff) ” &&
  “ ((0 : Int) <= m1) ” &&
  “ (((hs + ((-base) * sizeof(UCHAR))) + m1) <= length) ” &&
  “ ((needleoff + m1) <= length) ” &&
  “ (retval = (0 : Int)) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes (hs + (((-base) + offset) * sizeof(UCHAR))) (needleoff + offset) 8 retval) ” &&
  “ (INT_MIN <= retval) ” &&
  “ (retval <= INT_MAX) ” &&
  “ (m1 >= 15) ” &&
  “ (tmp >= m1) ” &&
  “ (haystack = (base + (hayoff * sizeof(UCHAR)))) ” &&
  “ (needle = (base + (needleoff * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ((0 : Int) <= hayoff) ” &&
  “ ((0 : Int) <= needleoff) ” &&
  “ (3 <= ne_len) ” &&
  “ (ne_len <= 256) ” &&
  “ (ne_len <= hs_len) ” &&
  “ (hs_len <= known) ” &&
  “ (known <= haylen) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen) ” &&
  “ ((hayoff + haylen) < length) ” &&
  “ ((needleoff + ne_len) <= length) ” &&
  “ (length <= INT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X) ” &&
  “ (ne = needle) ” &&
  “ (m1 = (ne_len - 1)) ” &&
  “ (2 <= m1) ” &&
  “ (m1 <= 255) ” &&
  “ (search_end = (haystack + (((known - ne_len) * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_table_final  bytes needleoff ne_len table shift1) ” &&
  “ (1 <= shift1) ” &&
  “ (shift1 <= m1) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_filter_offset  m1 offset) ” &&
  “ ((0 : Int) <= position) ” &&
  “ (position <= known) ” &&
  “ (hs = (haystack + ((position * sizeof(UCHAR)) * sizeof(PTR)))) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_no_match_before  bytes hayoff haylen needleoff ne_len position) ” &&
  “ ((0 : Int) <= tmp) ” &&
  “ (tmp <= m1) ” &&
  “ ((tmp = m1) -> (((position + ne_len) <= known) ∧ (( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (((hayoff + position) + m1))) = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) ((needleoff + m1)))))) ”
  &&  (ucharArray.full base length bytes)
  ** (ucharArray.full ( &( "shift" ) ) 256 table)

noncomputable def horspool_memmem_refinement_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  horspool_memmem_refinement_partial_solve_wit_13_pure (programVariables := programVariables) -> horspool_memmem_refinement_partial_solve_wit_13_aux (programVariables := programVariables)

noncomputable def horspool_memmem_refinement_low_level_spec_entail_high_level_spec [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (hayoff : Int) (needleoff : Int) (haylen : Int) (haystack : Int) (hs_len : Int) (needle : Int) (ne_len : Int) ,
  (“ (haystack = (base + (hayoff * sizeof(UCHAR)))) ” &&
  “ (needle = (base + (needleoff * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ((0 : Int) <= hayoff) ” &&
  “ ((0 : Int) <= needleoff) ” &&
  “ (ne_len <= hs_len) ” &&
  “ (hs_len <= haylen) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen) ” &&
  “ (3 <= ne_len) ” &&
  “ (ne_len <= 256) ” &&
  “ ((hayoff + haylen) < length) ” &&
  “ ((needleoff + ne_len) <= length) ” &&
  “ (length <= INT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len) ”
  &&  (ucharArray.full base length bytes))
|--
  EX base_2 : Int,
  EX length_2 : Int,
  EX bytes_2 : (List Int),
  EX hayoff_2 : Int,
  EX needleoff_2 : Int,
  EX haylen_2 : Int,
  EX X : ((Option Int) -> (Unit -> Prop)),
  (“ (haystack = (base_2 + (hayoff_2 * sizeof(UCHAR)))) ” &&
  “ (needle = (base_2 + (needleoff_2 * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) < base_2) ” &&
  “ ((base_2 + length_2) <= UINT_MAX) ” &&
  “ ((0 : Int) <= hayoff_2) ” &&
  “ ((0 : Int) <= needleoff_2) ” &&
  “ (ne_len <= hs_len) ” &&
  “ (hs_len <= haylen_2) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes_2 hayoff_2 haylen_2) ” &&
  “ (3 <= ne_len) ” &&
  “ (ne_len <= 256) ” &&
  “ ((hayoff_2 + haylen_2) < length_2) ” &&
  “ ((needleoff_2 + ne_len) <= length_2) ” &&
  “ (length_2 <= INT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes_2 length_2 hayoff_2 haylen_2 needleoff_2 ne_len) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes_2) (hayoff_2) (haylen_2) (needleoff_2) (ne_len) ((0 : Int))) X) ”
  &&  (ucharArray.full base_2 length_2 bytes_2))
  **
  (ALL retval : Int,
  (“ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@MonadLib.MonadErr.ret Unit (Option Int)) (( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_ptr_result  ((base_2 + hayoff_2)) (retval)))) X) ”
  &&  (ucharArray.full base_2 length_2 bytes_2))
  -*
  (“ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base hayoff haylen needleoff ne_len retval) ”
  &&  (ucharArray.full base length bytes)))


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_hp_hash2_safety_wit_1 : hp_hash2_safety_wit_1 (programVariables := programVariables)
  proof_of_hp_hash2_safety_wit_2 : hp_hash2_safety_wit_2 (programVariables := programVariables)
  proof_of_hp_hash2_safety_wit_3 : hp_hash2_safety_wit_3 (programVariables := programVariables)
  proof_of_hp_hash2_safety_wit_4 : hp_hash2_safety_wit_4 (programVariables := programVariables)
  proof_of_hp_hash2_safety_wit_5 : hp_hash2_safety_wit_5 (programVariables := programVariables)
  proof_of_hp_hash2_safety_wit_6 : hp_hash2_safety_wit_6 (programVariables := programVariables)
  proof_of_hp_hash2_safety_wit_7 : hp_hash2_safety_wit_7 (programVariables := programVariables)
  proof_of_hp_hash2_partial_solve_wit_1 : hp_hash2_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_hp_hash2_partial_solve_wit_2 : hp_hash2_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_safety_wit_1 : horspool_memmem_refinement_safety_wit_1 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_safety_wit_2 : horspool_memmem_refinement_safety_wit_2 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_safety_wit_3 : horspool_memmem_refinement_safety_wit_3 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_safety_wit_4 : horspool_memmem_refinement_safety_wit_4 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_safety_wit_5 : horspool_memmem_refinement_safety_wit_5 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_safety_wit_6 : horspool_memmem_refinement_safety_wit_6 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_safety_wit_7 : horspool_memmem_refinement_safety_wit_7 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_safety_wit_8 : horspool_memmem_refinement_safety_wit_8 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_safety_wit_9 : horspool_memmem_refinement_safety_wit_9 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_safety_wit_10 : horspool_memmem_refinement_safety_wit_10 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_safety_wit_11 : horspool_memmem_refinement_safety_wit_11 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_safety_wit_12 : horspool_memmem_refinement_safety_wit_12 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_safety_wit_13 : horspool_memmem_refinement_safety_wit_13 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_safety_wit_14 : horspool_memmem_refinement_safety_wit_14 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_safety_wit_15 : horspool_memmem_refinement_safety_wit_15 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_safety_wit_16 : horspool_memmem_refinement_safety_wit_16 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_safety_wit_17 : horspool_memmem_refinement_safety_wit_17 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_safety_wit_18 : horspool_memmem_refinement_safety_wit_18 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_safety_wit_19 : horspool_memmem_refinement_safety_wit_19 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_safety_wit_20 : horspool_memmem_refinement_safety_wit_20 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_safety_wit_21 : horspool_memmem_refinement_safety_wit_21 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_safety_wit_22 : horspool_memmem_refinement_safety_wit_22 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_safety_wit_23 : horspool_memmem_refinement_safety_wit_23 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_safety_wit_24 : horspool_memmem_refinement_safety_wit_24 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_safety_wit_25 : horspool_memmem_refinement_safety_wit_25 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_safety_wit_26 : horspool_memmem_refinement_safety_wit_26 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_safety_wit_27 : horspool_memmem_refinement_safety_wit_27 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_entail_wit_1 : horspool_memmem_refinement_entail_wit_1 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_entail_wit_11_2 : horspool_memmem_refinement_entail_wit_11_2 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_partial_solve_wit_1 : horspool_memmem_refinement_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_partial_solve_wit_2 : horspool_memmem_refinement_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_partial_solve_wit_3 : horspool_memmem_refinement_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_partial_solve_wit_4 : horspool_memmem_refinement_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_partial_solve_wit_5 : horspool_memmem_refinement_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_partial_solve_wit_6 : horspool_memmem_refinement_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_partial_solve_wit_7 : horspool_memmem_refinement_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_partial_solve_wit_8 : horspool_memmem_refinement_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_partial_solve_wit_9 : horspool_memmem_refinement_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_partial_solve_wit_10 : horspool_memmem_refinement_partial_solve_wit_10 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_partial_solve_wit_11 : horspool_memmem_refinement_partial_solve_wit_11 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_partial_solve_wit_12 : horspool_memmem_refinement_partial_solve_wit_12 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_partial_solve_wit_13 : horspool_memmem_refinement_partial_solve_wit_13 (programVariables := programVariables)
  proof_of_hp_hash2_entail_wit_1 : hp_hash2_entail_wit_1 (programVariables := programVariables)
  proof_of_hp_hash2_return_wit_1 : hp_hash2_return_wit_1 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_entail_wit_2 : horspool_memmem_refinement_entail_wit_2 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_entail_wit_3 : horspool_memmem_refinement_entail_wit_3 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_entail_wit_4 : horspool_memmem_refinement_entail_wit_4 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_entail_wit_5_1 : horspool_memmem_refinement_entail_wit_5_1 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_entail_wit_5_2 : horspool_memmem_refinement_entail_wit_5_2 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_entail_wit_6 : horspool_memmem_refinement_entail_wit_6 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_entail_wit_7 : horspool_memmem_refinement_entail_wit_7 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_entail_wit_8 : horspool_memmem_refinement_entail_wit_8 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_entail_wit_9_1 : horspool_memmem_refinement_entail_wit_9_1 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_entail_wit_9_2 : horspool_memmem_refinement_entail_wit_9_2 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_entail_wit_10_1 : horspool_memmem_refinement_entail_wit_10_1 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_entail_wit_10_2 : horspool_memmem_refinement_entail_wit_10_2 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_entail_wit_10_3 : horspool_memmem_refinement_entail_wit_10_3 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_entail_wit_10_4 : horspool_memmem_refinement_entail_wit_10_4 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_entail_wit_10_5 : horspool_memmem_refinement_entail_wit_10_5 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_entail_wit_11_1 : horspool_memmem_refinement_entail_wit_11_1 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_return_wit_1 : horspool_memmem_refinement_return_wit_1 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_return_wit_2 : horspool_memmem_refinement_return_wit_2 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_return_wit_3 : horspool_memmem_refinement_return_wit_3 (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_partial_solve_wit_2_pure : horspool_memmem_refinement_partial_solve_wit_2_pure (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_partial_solve_wit_4_pure : horspool_memmem_refinement_partial_solve_wit_4_pure (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_partial_solve_wit_6_pure : horspool_memmem_refinement_partial_solve_wit_6_pure (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_partial_solve_wit_8_pure : horspool_memmem_refinement_partial_solve_wit_8_pure (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_partial_solve_wit_9_pure : horspool_memmem_refinement_partial_solve_wit_9_pure (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_partial_solve_wit_11_pure : horspool_memmem_refinement_partial_solve_wit_11_pure (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_partial_solve_wit_12_pure : horspool_memmem_refinement_partial_solve_wit_12_pure (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_partial_solve_wit_13_pure : horspool_memmem_refinement_partial_solve_wit_13_pure (programVariables := programVariables)
  proof_of_horspool_memmem_refinement_low_level_spec_entail_high_level_spec : horspool_memmem_refinement_low_level_spec_entail_high_level_spec (programVariables := programVariables)

end SimpleC.stdlib.glibc.horspool_dynamic_RL_goal
