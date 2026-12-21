import SimpleC.SL.LeanPrinterPrelude
import SimpleC.stdlib.glibc.memmove_loops_c_program
import SimpleC.stdlib.glibc.memmove_loops_c_program_spec
import SimpleC.stdlib.glibc.memmove_bytes_h_program
import SimpleC.stdlib.glibc.memmove_lib
import SimpleC.stdlib.glibc.memmove_model
import SimpleC.stdlib.glibc.memmove_contract_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.stdlib.glibc.memmove_loops_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.stdlib.glibc.memmove_loops_c_program
open SimpleC.stdlib.glibc.memmove_bytes_h_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv va vt).cenv_ptr_size = 8 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance memmove_loops_goalSacContext : SacContext := ⟨Snaive_C_Rules64⟩

local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch64⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.LittleEndian⟩
private abbrev generatedRules : AggregateRules :=
  { toSeparationLogicSig := SacContext.rules,
    Arch := SacContext.arch, Endian := SacContext.endian }

private noncomputable abbrev generatedStoreString := generatedRules.store_string
private noncomputable abbrev generatedStoreStringLit := generatedRules.store_stringLit
private noncomputable abbrev charArray := Snaive_C_Rules64.CharArray
private noncomputable abbrev charArray2 := Snaive_C_Rules64.CharArray2
private noncomputable abbrev charArray3 := Snaive_C_Rules64.CharArray3
private noncomputable abbrev charPtrArray2 := Snaive_C_Rules64.CharPtrArray2
private noncomputable abbrev ucharArray := Snaive_C_Rules64.UCharArray
private noncomputable abbrev ucharArray2 := Snaive_C_Rules64.UCharArray2
private noncomputable abbrev ucharArray3 := Snaive_C_Rules64.UCharArray3
private noncomputable abbrev ucharPtrArray2 := Snaive_C_Rules64.UCharPtrArray2
private noncomputable abbrev shortArray := Snaive_C_Rules64.ShortArray
private noncomputable abbrev shortArray2 := Snaive_C_Rules64.ShortArray2
private noncomputable abbrev shortArray3 := Snaive_C_Rules64.ShortArray3
private noncomputable abbrev shortPtrArray2 := Snaive_C_Rules64.ShortPtrArray2
private noncomputable abbrev ushortArray := Snaive_C_Rules64.UShortArray
private noncomputable abbrev ushortArray2 := Snaive_C_Rules64.UShortArray2
private noncomputable abbrev ushortArray3 := Snaive_C_Rules64.UShortArray3
private noncomputable abbrev ushortPtrArray2 := Snaive_C_Rules64.UShortPtrArray2
private noncomputable abbrev intArray := Snaive_C_Rules64.IntArray
private noncomputable abbrev intArray2 := Snaive_C_Rules64.IntArray2
private noncomputable abbrev intArray3 := Snaive_C_Rules64.IntArray3
private noncomputable abbrev intPtrArray2 := Snaive_C_Rules64.IntPtrArray2
private noncomputable abbrev uintArray := Snaive_C_Rules64.UIntArray
private noncomputable abbrev uintArray2 := Snaive_C_Rules64.UIntArray2
private noncomputable abbrev uintArray3 := Snaive_C_Rules64.UIntArray3
private noncomputable abbrev uintPtrArray2 := Snaive_C_Rules64.UIntPtrArray2
private noncomputable abbrev int64Array := Snaive_C_Rules64.Int64Array
private noncomputable abbrev int64Array2 := Snaive_C_Rules64.Int64Array2
private noncomputable abbrev int64Array3 := Snaive_C_Rules64.Int64Array3
private noncomputable abbrev int64PtrArray2 := Snaive_C_Rules64.Int64PtrArray2
private noncomputable abbrev uint64Array := Snaive_C_Rules64.UInt64Array
private noncomputable abbrev uint64Array2 := Snaive_C_Rules64.UInt64Array2
private noncomputable abbrev uint64Array3 := Snaive_C_Rules64.UInt64Array3
private noncomputable abbrev uint64PtrArray2 := Snaive_C_Rules64.UInt64PtrArray2
private noncomputable abbrev boolArray := Snaive_C_Rules64.BoolArray
private noncomputable abbrev boolArray2 := Snaive_C_Rules64.BoolArray2
private noncomputable abbrev boolArray3 := Snaive_C_Rules64.BoolArray3
private noncomputable abbrev int128Array := Snaive_C_Rules64.Int128Array
private noncomputable abbrev int128Array2 := Snaive_C_Rules64.Int128Array2
private noncomputable abbrev int128Array3 := Snaive_C_Rules64.Int128Array3
private noncomputable abbrev uint128Array := Snaive_C_Rules64.UInt128Array
private noncomputable abbrev uint128Array2 := Snaive_C_Rules64.UInt128Array2
private noncomputable abbrev uint128Array3 := Snaive_C_Rules64.UInt128Array3
private noncomputable abbrev floatArray := Snaive_C_Rules64.FloatArray
private noncomputable abbrev floatArray2 := Snaive_C_Rules64.FloatArray2
private noncomputable abbrev floatArray3 := Snaive_C_Rules64.FloatArray3
private noncomputable abbrev doubleArray := Snaive_C_Rules64.DoubleArray
private noncomputable abbrev doubleArray2 := Snaive_C_Rules64.DoubleArray2
private noncomputable abbrev doubleArray3 := Snaive_C_Rules64.DoubleArray3
private noncomputable abbrev longDoubleArray := Snaive_C_Rules64.LongDoubleArray
private noncomputable abbrev longDoubleArray2 := Snaive_C_Rules64.LongDoubleArray2
private noncomputable abbrev longDoubleArray3 := Snaive_C_Rules64.LongDoubleArray3
private noncomputable abbrev ptrArray := Snaive_C_Rules64.PtrArray
private noncomputable abbrev ptrArray2 := Snaive_C_Rules64.PtrArray2
private noncomputable abbrev ptrArray3 := Snaive_C_Rules64.PtrArray3
private noncomputable abbrev ptrPtrArray2 := Snaive_C_Rules64.PtrPtrArray2
private noncomputable abbrev store_string := Snaive_C_Rules64.store_string

private noncomputable abbrev store_stringLit := Snaive_C_Rules64.store_stringLit

noncomputable def mm_copy_forward_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (i : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i <= n)) (PreH3 : (remaining = (n - i))) (PreH4 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH5 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH6 : ((0 : Int) <= n1)) (PreH7 : ((0 : Int) <= n2)) (PreH8 : ((0 : Int) <= src)) (PreH9 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH10 : ((0 : Int) <= dest)) (PreH11 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH12 : (dest <= src)) (PreH13 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH14 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  ((( &( "n" ) )) # UInt64 |-> (n))
  ** ((( &( "remaining" ) )) # UInt64 |-> (remaining))
  ** ((( &( "src" ) )) # Ptr |-> (src_2))
  ** ((( &( "dest" ) )) # Ptr |-> (dest_2))
  ** (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def mm_copy_forward_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (i : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i <= n)) (PreH3 : (remaining = (n - i))) (PreH4 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH5 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH6 : ((0 : Int) <= n1)) (PreH7 : ((0 : Int) <= n2)) (PreH8 : ((0 : Int) <= src)) (PreH9 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH10 : ((0 : Int) <= dest)) (PreH11 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH12 : ((src + (n * sizeof(UCHAR))) <= dest)) (PreH13 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH14 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  ((( &( "n" ) )) # UInt64 |-> (n))
  ** ((( &( "remaining" ) )) # UInt64 |-> (remaining))
  ** ((( &( "src" ) )) # Ptr |-> (src_2))
  ** ((( &( "dest" ) )) # Ptr |-> (dest_2))
  ** (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def mm_copy_forward_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (i : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) (retval : Int) ,
forall (PreH1 : (( SimpleC.stdlib.glibc.memmove_lib.mm_lookup  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining)))) (src_2)) = ((@Option.some Int) (retval)))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= 255)) (PreH4 : (remaining > (0 : Int))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (remaining = (n - i))) (PreH8 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH9 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH10 : ((0 : Int) <= n1)) (PreH11 : ((0 : Int) <= n2)) (PreH12 : ((0 : Int) <= src)) (PreH13 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH14 : ((0 : Int) <= dest)) (PreH15 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH16 : (dest <= src)) (PreH17 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH18 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining))))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining))))))
  ** ((( &( "x" ) )) # UChar |-> (retval))
  ** ((( &( "n" ) )) # UInt64 |-> (n))
  ** ((( &( "remaining" ) )) # UInt64 |-> (remaining))
  ** ((( &( "src" ) )) # Ptr |-> (src_2))
  ** ((( &( "dest" ) )) # Ptr |-> (dest_2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def mm_copy_forward_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (i : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) (retval : Int) ,
forall (PreH1 : (( SimpleC.stdlib.glibc.memmove_lib.mm_lookup  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining)))) (src_2)) = ((@Option.some Int) (retval)))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= 255)) (PreH4 : (remaining > (0 : Int))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (remaining = (n - i))) (PreH8 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH9 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH10 : ((0 : Int) <= n1)) (PreH11 : ((0 : Int) <= n2)) (PreH12 : ((0 : Int) <= src)) (PreH13 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH14 : ((0 : Int) <= dest)) (PreH15 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH16 : ((src + (n * sizeof(UCHAR))) <= dest)) (PreH17 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH18 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining))))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining))))))
  ** ((( &( "x" ) )) # UChar |-> (retval))
  ** ((( &( "n" ) )) # UInt64 |-> (n))
  ** ((( &( "remaining" ) )) # UInt64 |-> (remaining))
  ** ((( &( "src" ) )) # Ptr |-> (src_2))
  ** ((( &( "dest" ) )) # Ptr |-> (dest_2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def mm_copy_forward_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (i : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) (retval : Int) ,
forall (PreH1 : (( SimpleC.stdlib.glibc.memmove_lib.mm_lookup  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining)))) (src_2)) = ((@Option.some Int) (retval)))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= 255)) (PreH4 : (remaining > (0 : Int))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (remaining = (n - i))) (PreH8 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH9 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH10 : ((0 : Int) <= n1)) (PreH11 : ((0 : Int) <= n2)) (PreH12 : ((0 : Int) <= src)) (PreH13 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH14 : ((0 : Int) <= dest)) (PreH15 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH16 : (dest <= src)) (PreH17 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH18 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining))))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining))))))
  ** ((( &( "x" ) )) # UChar |-> (retval))
  ** ((( &( "n" ) )) # UInt64 |-> (n))
  ** ((( &( "remaining" ) )) # UInt64 |-> (remaining))
  ** ((( &( "src" ) )) # Ptr |-> ((src_2 + (1 * sizeof(UCHAR)))))
  ** ((( &( "dest" ) )) # Ptr |-> (dest_2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def mm_copy_forward_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (i : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) (retval : Int) ,
forall (PreH1 : (( SimpleC.stdlib.glibc.memmove_lib.mm_lookup  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining)))) (src_2)) = ((@Option.some Int) (retval)))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= 255)) (PreH4 : (remaining > (0 : Int))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (remaining = (n - i))) (PreH8 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH9 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH10 : ((0 : Int) <= n1)) (PreH11 : ((0 : Int) <= n2)) (PreH12 : ((0 : Int) <= src)) (PreH13 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH14 : ((0 : Int) <= dest)) (PreH15 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH16 : ((src + (n * sizeof(UCHAR))) <= dest)) (PreH17 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH18 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining))))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining))))))
  ** ((( &( "x" ) )) # UChar |-> (retval))
  ** ((( &( "n" ) )) # UInt64 |-> (n))
  ** ((( &( "remaining" ) )) # UInt64 |-> (remaining))
  ** ((( &( "src" ) )) # Ptr |-> ((src_2 + (1 * sizeof(UCHAR)))))
  ** ((( &( "dest" ) )) # Ptr |-> (dest_2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def mm_copy_forward_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (i : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) (retval : Int) ,
forall (PreH1 : (( SimpleC.stdlib.glibc.memmove_lib.mm_lookup  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining)))) (src_2)) = ((@Option.some Int) (retval)))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= 255)) (PreH4 : (remaining > (0 : Int))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (remaining = (n - i))) (PreH8 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH9 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH10 : ((0 : Int) <= n1)) (PreH11 : ((0 : Int) <= n2)) (PreH12 : ((0 : Int) <= src)) (PreH13 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH14 : ((0 : Int) <= dest)) (PreH15 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH16 : (dest <= src)) (PreH17 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH18 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_write  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (((n - (remaining - 1)) - 1)))) (dest_2) (((@Option.some Int) (retval)))))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_write  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (((n - (remaining - 1)) - 1)))) (dest_2) (((@Option.some Int) (retval)))))))
  ** ((( &( "x" ) )) # UChar |-> (retval))
  ** ((( &( "n" ) )) # UInt64 |-> (n))
  ** ((( &( "remaining" ) )) # UInt64 |-> ((remaining - 1)))
  ** ((( &( "src" ) )) # Ptr |-> ((src_2 + (1 * sizeof(UCHAR)))))
  ** ((( &( "dest" ) )) # Ptr |-> (dest_2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def mm_copy_forward_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (i : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) (retval : Int) ,
forall (PreH1 : (( SimpleC.stdlib.glibc.memmove_lib.mm_lookup  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining)))) (src_2)) = ((@Option.some Int) (retval)))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= 255)) (PreH4 : (remaining > (0 : Int))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (remaining = (n - i))) (PreH8 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH9 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH10 : ((0 : Int) <= n1)) (PreH11 : ((0 : Int) <= n2)) (PreH12 : ((0 : Int) <= src)) (PreH13 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH14 : ((0 : Int) <= dest)) (PreH15 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH16 : ((src + (n * sizeof(UCHAR))) <= dest)) (PreH17 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH18 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_write  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (((n - (remaining - 1)) - 1)))) (dest_2) (((@Option.some Int) (retval)))))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_write  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (((n - (remaining - 1)) - 1)))) (dest_2) (((@Option.some Int) (retval)))))))
  ** ((( &( "x" ) )) # UChar |-> (retval))
  ** ((( &( "n" ) )) # UInt64 |-> (n))
  ** ((( &( "remaining" ) )) # UInt64 |-> ((remaining - 1)))
  ** ((( &( "src" ) )) # Ptr |-> ((src_2 + (1 * sizeof(UCHAR)))))
  ** ((( &( "dest" ) )) # Ptr |-> (dest_2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def mm_copy_forward_entail_wit_1_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : ((0 : Int) <= n1)) (PreH3 : ((0 : Int) <= n2)) (PreH4 : ((0 : Int) <= src)) (PreH5 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH6 : ((0 : Int) <= dest)) (PreH7 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH8 : (dest <= src)) (PreH9 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH10 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m)))
|--
  (EX i : Int,
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (n = (n - i)) ” &&
  “ (src = (src + (i * sizeof(UCHAR)))) ” &&
  “ (dest = (dest + (i * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) <= n1) ” &&
  “ ((0 : Int) <= n2) ” &&
  “ ((0 : Int) <= src) ” &&
  “ ((src + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ ((0 : Int) <= dest) ” &&
  “ ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ (dest <= src) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2) ”
  &&  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i))))))
  ||
  (EX i : Int,
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (n = (n - i)) ” &&
  “ (src = (src + (i * sizeof(UCHAR)))) ” &&
  “ (dest = (dest + (i * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) <= n1) ” &&
  “ ((0 : Int) <= n2) ” &&
  “ ((0 : Int) <= src) ” &&
  “ ((src + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ ((0 : Int) <= dest) ” &&
  “ ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ ((src + (n * sizeof(UCHAR))) <= dest) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2) ”
  &&  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i))))))

noncomputable def mm_copy_forward_entail_wit_1_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : ((0 : Int) <= n1)) (PreH3 : ((0 : Int) <= n2)) (PreH4 : ((0 : Int) <= src)) (PreH5 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH6 : ((0 : Int) <= dest)) (PreH7 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH8 : ((src + (n * sizeof(UCHAR))) <= dest)) (PreH9 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH10 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m)))
|--
  (EX i : Int,
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (n = (n - i)) ” &&
  “ (src = (src + (i * sizeof(UCHAR)))) ” &&
  “ (dest = (dest + (i * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) <= n1) ” &&
  “ ((0 : Int) <= n2) ” &&
  “ ((0 : Int) <= src) ” &&
  “ ((src + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ ((0 : Int) <= dest) ” &&
  “ ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ (dest <= src) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2) ”
  &&  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i))))))
  ||
  (EX i : Int,
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (n = (n - i)) ” &&
  “ (src = (src + (i * sizeof(UCHAR)))) ” &&
  “ (dest = (dest + (i * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) <= n1) ” &&
  “ ((0 : Int) <= n2) ” &&
  “ ((0 : Int) <= src) ” &&
  “ ((src + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ ((0 : Int) <= dest) ” &&
  “ ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ ((src + (n * sizeof(UCHAR))) <= dest) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2) ”
  &&  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i))))))

noncomputable def mm_copy_forward_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (i : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) (retval : Int) ,
forall (PreH1 : (( SimpleC.stdlib.glibc.memmove_lib.mm_lookup  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining)))) (src_2)) = ((@Option.some Int) (retval)))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= 255)) (PreH4 : (remaining > (0 : Int))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (remaining = (n - i))) (PreH8 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH9 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH10 : ((0 : Int) <= n1)) (PreH11 : ((0 : Int) <= n2)) (PreH12 : ((0 : Int) <= src)) (PreH13 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH14 : ((0 : Int) <= dest)) (PreH15 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH16 : (dest <= src)) (PreH17 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH18 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_write  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (((n - (remaining - 1)) - 1)))) (dest_2) (((@Option.some Int) (retval)))))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_write  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (((n - (remaining - 1)) - 1)))) (dest_2) (((@Option.some Int) (retval)))))))
|--
  EX i_2 : Int,
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 <= n) ” &&
  “ ((remaining - 1) = (n - i_2)) ” &&
  “ ((src_2 + (1 * sizeof(UCHAR))) = (src + (i_2 * sizeof(UCHAR)))) ” &&
  “ ((dest_2 + (1 * sizeof(UCHAR))) = (dest + (i_2 * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) <= n1) ” &&
  “ ((0 : Int) <= n2) ” &&
  “ ((0 : Int) <= src) ” &&
  “ ((src + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ ((0 : Int) <= dest) ” &&
  “ ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ (dest <= src) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2) ”
  &&  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i_2)))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i_2)))))
) ∨
(
forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (i : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) (retval : Int) ,
forall (PreH1 : (( SimpleC.stdlib.glibc.memmove_lib.mm_lookup  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining)))) (src_2)) = ((@Option.some Int) (retval)))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= 255)) (PreH4 : (remaining > (0 : Int))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (remaining = (n - i))) (PreH8 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH9 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH10 : ((0 : Int) <= n1)) (PreH11 : ((0 : Int) <= n2)) (PreH12 : ((0 : Int) <= src)) (PreH13 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH14 : ((0 : Int) <= dest)) (PreH15 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH16 : (dest <= src)) (PreH17 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH18 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  TT && emp 
|--
  EX i_2 : Int,
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_write  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (((n - ((n - i) - 1)) - 1)))) ((dest + (i * sizeof(UCHAR)))) (((@Option.some Int) (retval)))))) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i_2))))) ” &&
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_write  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (((n - ((n - i) - 1)) - 1)))) ((dest + (i * sizeof(UCHAR)))) (((@Option.some Int) (retval)))))) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i_2))))) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 <= n) ” &&
  “ (((n - i) - 1) = (n - i_2)) ” &&
  “ (((src + (i * sizeof(UCHAR))) + (1 * sizeof(UCHAR))) = (src + (i_2 * sizeof(UCHAR)))) ” &&
  “ (((dest + (i * sizeof(UCHAR))) + (1 * sizeof(UCHAR))) = (dest + (i_2 * sizeof(UCHAR)))) ”
  &&  emp
)

noncomputable def mm_copy_forward_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (i : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) (retval : Int) ,
forall (PreH1 : (( SimpleC.stdlib.glibc.memmove_lib.mm_lookup  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining)))) (src_2)) = ((@Option.some Int) (retval)))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= 255)) (PreH4 : (remaining > (0 : Int))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (remaining = (n - i))) (PreH8 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH9 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH10 : ((0 : Int) <= n1)) (PreH11 : ((0 : Int) <= n2)) (PreH12 : ((0 : Int) <= src)) (PreH13 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH14 : ((0 : Int) <= dest)) (PreH15 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH16 : ((src + (n * sizeof(UCHAR))) <= dest)) (PreH17 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH18 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_write  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (((n - (remaining - 1)) - 1)))) (dest_2) (((@Option.some Int) (retval)))))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_write  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (((n - (remaining - 1)) - 1)))) (dest_2) (((@Option.some Int) (retval)))))))
|--
  EX i_2 : Int,
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 <= n) ” &&
  “ ((remaining - 1) = (n - i_2)) ” &&
  “ ((src_2 + (1 * sizeof(UCHAR))) = (src + (i_2 * sizeof(UCHAR)))) ” &&
  “ ((dest_2 + (1 * sizeof(UCHAR))) = (dest + (i_2 * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) <= n1) ” &&
  “ ((0 : Int) <= n2) ” &&
  “ ((0 : Int) <= src) ” &&
  “ ((src + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ ((0 : Int) <= dest) ” &&
  “ ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ ((src + (n * sizeof(UCHAR))) <= dest) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2) ”
  &&  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i_2)))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i_2)))))
) ∨
(
forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (i : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) (retval : Int) ,
forall (PreH1 : (( SimpleC.stdlib.glibc.memmove_lib.mm_lookup  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining)))) (src_2)) = ((@Option.some Int) (retval)))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= 255)) (PreH4 : (remaining > (0 : Int))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (remaining = (n - i))) (PreH8 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH9 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH10 : ((0 : Int) <= n1)) (PreH11 : ((0 : Int) <= n2)) (PreH12 : ((0 : Int) <= src)) (PreH13 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH14 : ((0 : Int) <= dest)) (PreH15 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH16 : ((src + (n * sizeof(UCHAR))) <= dest)) (PreH17 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH18 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  TT && emp 
|--
  EX i_2 : Int,
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_write  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (((n - ((n - i) - 1)) - 1)))) ((dest + (i * sizeof(UCHAR)))) (((@Option.some Int) (retval)))))) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i_2))))) ” &&
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_write  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (((n - ((n - i) - 1)) - 1)))) ((dest + (i * sizeof(UCHAR)))) (((@Option.some Int) (retval)))))) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i_2))))) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 <= n) ” &&
  “ (((n - i) - 1) = (n - i_2)) ” &&
  “ (((src + (i * sizeof(UCHAR))) + (1 * sizeof(UCHAR))) = (src + (i_2 * sizeof(UCHAR)))) ” &&
  “ (((dest + (i * sizeof(UCHAR))) + (1 * sizeof(UCHAR))) = (dest + (i_2 * sizeof(UCHAR)))) ”
  &&  emp
)

noncomputable def mm_copy_forward_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (i : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) ,
forall (PreH1 : (remaining <= (0 : Int))) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (remaining = (n - i))) (PreH5 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH6 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH7 : ((0 : Int) <= n1)) (PreH8 : ((0 : Int) <= n2)) (PreH9 : ((0 : Int) <= src)) (PreH10 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH11 : ((0 : Int) <= dest)) (PreH12 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH13 : (dest <= src)) (PreH14 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH15 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))))
|--
  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (n)))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (n)))))
) ∨
(
forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (i : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) ,
forall (PreH1 : (remaining <= (0 : Int))) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (remaining = (n - i))) (PreH5 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH6 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH7 : ((0 : Int) <= n1)) (PreH8 : ((0 : Int) <= n2)) (PreH9 : ((0 : Int) <= src)) (PreH10 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH11 : ((0 : Int) <= dest)) (PreH12 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH13 : (dest <= src)) (PreH14 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH15 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  TT && emp 
|--
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (n))))) ” &&
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (n))))) ”
  &&  emp
)

noncomputable def mm_copy_forward_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (i : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) ,
forall (PreH1 : (remaining <= (0 : Int))) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (remaining = (n - i))) (PreH5 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH6 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH7 : ((0 : Int) <= n1)) (PreH8 : ((0 : Int) <= n2)) (PreH9 : ((0 : Int) <= src)) (PreH10 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH11 : ((0 : Int) <= dest)) (PreH12 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH13 : (dest <= src)) (PreH14 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH15 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (n)))))

noncomputable def mm_copy_forward_return_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (i : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) ,
forall (PreH1 : (remaining <= (0 : Int))) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (remaining = (n - i))) (PreH5 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH6 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH7 : ((0 : Int) <= n1)) (PreH8 : ((0 : Int) <= n2)) (PreH9 : ((0 : Int) <= src)) (PreH10 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH11 : ((0 : Int) <= dest)) (PreH12 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH13 : (dest <= src)) (PreH14 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH15 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (n)))))

noncomputable def mm_copy_forward_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (i : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) ,
forall (PreH1 : (remaining <= (0 : Int))) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (remaining = (n - i))) (PreH5 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH6 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH7 : ((0 : Int) <= n1)) (PreH8 : ((0 : Int) <= n2)) (PreH9 : ((0 : Int) <= src)) (PreH10 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH11 : ((0 : Int) <= dest)) (PreH12 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH13 : ((src + (n * sizeof(UCHAR))) <= dest)) (PreH14 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH15 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))))
|--
  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (n)))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (n)))))
) ∨
(
forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (i : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) ,
forall (PreH1 : (remaining <= (0 : Int))) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (remaining = (n - i))) (PreH5 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH6 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH7 : ((0 : Int) <= n1)) (PreH8 : ((0 : Int) <= n2)) (PreH9 : ((0 : Int) <= src)) (PreH10 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH11 : ((0 : Int) <= dest)) (PreH12 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH13 : ((src + (n * sizeof(UCHAR))) <= dest)) (PreH14 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH15 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  TT && emp 
|--
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (n))))) ” &&
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (n))))) ”
  &&  emp
)

noncomputable def mm_copy_forward_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (i : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) ,
forall (PreH1 : (remaining <= (0 : Int))) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (remaining = (n - i))) (PreH5 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH6 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH7 : ((0 : Int) <= n1)) (PreH8 : ((0 : Int) <= n2)) (PreH9 : ((0 : Int) <= src)) (PreH10 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH11 : ((0 : Int) <= dest)) (PreH12 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH13 : ((src + (n * sizeof(UCHAR))) <= dest)) (PreH14 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH15 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (n)))))

noncomputable def mm_copy_forward_return_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (i : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) ,
forall (PreH1 : (remaining <= (0 : Int))) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (remaining = (n - i))) (PreH5 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH6 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH7 : ((0 : Int) <= n1)) (PreH8 : ((0 : Int) <= n2)) (PreH9 : ((0 : Int) <= src)) (PreH10 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH11 : ((0 : Int) <= dest)) (PreH12 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH13 : ((src + (n * sizeof(UCHAR))) <= dest)) (PreH14 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH15 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (n)))))

noncomputable def mm_copy_forward_partial_solve_wit_1_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (i : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) ,
forall (PreH1 : (remaining > (0 : Int))) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (remaining = (n - i))) (PreH5 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH6 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH7 : ((0 : Int) <= n1)) (PreH8 : ((0 : Int) <= n2)) (PreH9 : ((0 : Int) <= src)) (PreH10 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH11 : ((0 : Int) <= dest)) (PreH12 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH13 : (dest <= src)) (PreH14 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH15 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  ((( &( "x" ) )) # UChar |->_)
  ** ((( &( "n" ) )) # UInt64 |-> (n))
  ** ((( &( "remaining" ) )) # UInt64 |-> (remaining))
  ** ((( &( "src" ) )) # Ptr |-> (src_2))
  ** ((( &( "dest" ) )) # Ptr |-> (dest_2))
  ** (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))))
|--
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_initialized  ( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - (n - i)))) src_2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_in  src_2 b1 n1 b2 n2) ” &&
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - (n - i))))))) ” &&
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - (n - i))))))) ”
) ∨
(
forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (i : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) ,
forall (PreH1 : (remaining <= 18446744073709551615)) (PreH2 : (n <= 18446744073709551615)) (PreH3 : (remaining >= (0 : Int))) (PreH4 : (n >= (0 : Int))) (PreH5 : (remaining > (0 : Int))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (remaining = (n - i))) (PreH9 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH10 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH11 : ((0 : Int) <= n1)) (PreH12 : ((0 : Int) <= n2)) (PreH13 : ((0 : Int) <= src)) (PreH14 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH15 : ((0 : Int) <= dest)) (PreH16 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH17 : (dest <= src)) (PreH18 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH19 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  ((( &( "x" ) )) # UChar |->_)
  ** ((( &( "n" ) )) # UInt64 |-> (n))
  ** ((( &( "remaining" ) )) # UInt64 |-> (remaining))
  ** ((( &( "src" ) )) # Ptr |-> (src_2))
  ** ((( &( "dest" ) )) # Ptr |-> (dest_2))
  ** (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))))
|--
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - (n - i))))))) ” &&
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - (n - i))))))) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_in  src_2 b1 n1 b2 n2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_initialized  ( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - (n - i)))) src_2) ”
)

noncomputable def mm_copy_forward_partial_solve_wit_1_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (i : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) ,
forall (PreH1 : (remaining <= 18446744073709551615)) (PreH2 : (n <= 18446744073709551615)) (PreH3 : (remaining >= (0 : Int))) (PreH4 : (n >= (0 : Int))) (PreH5 : (remaining > (0 : Int))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (remaining = (n - i))) (PreH9 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH10 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH11 : ((0 : Int) <= n1)) (PreH12 : ((0 : Int) <= n2)) (PreH13 : ((0 : Int) <= src)) (PreH14 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH15 : ((0 : Int) <= dest)) (PreH16 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH17 : (dest <= src)) (PreH18 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH19 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  ((( &( "x" ) )) # UChar |->_)
  ** ((( &( "n" ) )) # UInt64 |-> (n))
  ** ((( &( "remaining" ) )) # UInt64 |-> (remaining))
  ** ((( &( "src" ) )) # Ptr |-> (src_2))
  ** ((( &( "dest" ) )) # Ptr |-> (dest_2))
  ** (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))))
|--
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - (n - i))))))) ”

noncomputable def mm_copy_forward_partial_solve_wit_1_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (i : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) ,
forall (PreH1 : (remaining <= 18446744073709551615)) (PreH2 : (n <= 18446744073709551615)) (PreH3 : (remaining >= (0 : Int))) (PreH4 : (n >= (0 : Int))) (PreH5 : (remaining > (0 : Int))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (remaining = (n - i))) (PreH9 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH10 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH11 : ((0 : Int) <= n1)) (PreH12 : ((0 : Int) <= n2)) (PreH13 : ((0 : Int) <= src)) (PreH14 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH15 : ((0 : Int) <= dest)) (PreH16 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH17 : (dest <= src)) (PreH18 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH19 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  ((( &( "x" ) )) # UChar |->_)
  ** ((( &( "n" ) )) # UInt64 |-> (n))
  ** ((( &( "remaining" ) )) # UInt64 |-> (remaining))
  ** ((( &( "src" ) )) # Ptr |-> (src_2))
  ** ((( &( "dest" ) )) # Ptr |-> (dest_2))
  ** (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))))
|--
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - (n - i))))))) ”

noncomputable def mm_copy_forward_partial_solve_wit_1_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (i : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) ,
forall (PreH1 : (remaining <= 18446744073709551615)) (PreH2 : (n <= 18446744073709551615)) (PreH3 : (remaining >= (0 : Int))) (PreH4 : (n >= (0 : Int))) (PreH5 : (remaining > (0 : Int))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (remaining = (n - i))) (PreH9 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH10 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH11 : ((0 : Int) <= n1)) (PreH12 : ((0 : Int) <= n2)) (PreH13 : ((0 : Int) <= src)) (PreH14 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH15 : ((0 : Int) <= dest)) (PreH16 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH17 : (dest <= src)) (PreH18 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH19 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  ((( &( "x" ) )) # UChar |->_)
  ** ((( &( "n" ) )) # UInt64 |-> (n))
  ** ((( &( "remaining" ) )) # UInt64 |-> (remaining))
  ** ((( &( "src" ) )) # Ptr |-> (src_2))
  ** ((( &( "dest" ) )) # Ptr |-> (dest_2))
  ** (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))))
|--
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_in  src_2 b1 n1 b2 n2) ”

noncomputable def mm_copy_forward_partial_solve_wit_1_pure_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (i : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) ,
forall (PreH1 : (remaining <= 18446744073709551615)) (PreH2 : (n <= 18446744073709551615)) (PreH3 : (remaining >= (0 : Int))) (PreH4 : (n >= (0 : Int))) (PreH5 : (remaining > (0 : Int))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (remaining = (n - i))) (PreH9 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH10 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH11 : ((0 : Int) <= n1)) (PreH12 : ((0 : Int) <= n2)) (PreH13 : ((0 : Int) <= src)) (PreH14 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH15 : ((0 : Int) <= dest)) (PreH16 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH17 : (dest <= src)) (PreH18 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH19 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  ((( &( "x" ) )) # UChar |->_)
  ** ((( &( "n" ) )) # UInt64 |-> (n))
  ** ((( &( "remaining" ) )) # UInt64 |-> (remaining))
  ** ((( &( "src" ) )) # Ptr |-> (src_2))
  ** ((( &( "dest" ) )) # Ptr |-> (dest_2))
  ** (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))))
|--
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_initialized  ( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - (n - i)))) src_2) ”

noncomputable def mm_copy_forward_partial_solve_wit_1_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (i : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) ,
forall (PreH1 : (remaining > (0 : Int))) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (remaining = (n - i))) (PreH5 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH6 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH7 : ((0 : Int) <= n1)) (PreH8 : ((0 : Int) <= n2)) (PreH9 : ((0 : Int) <= src)) (PreH10 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH11 : ((0 : Int) <= dest)) (PreH12 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH13 : (dest <= src)) (PreH14 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH15 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))))
|--
  “ ((0 : Int) <= n1) ” &&
  “ ((0 : Int) <= n2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_in  src_2 b1 n1 b2 n2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_initialized  ( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining))) src_2) ” &&
  “ (remaining > (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (remaining = (n - i)) ” &&
  “ (src_2 = (src + (i * sizeof(UCHAR)))) ” &&
  “ (dest_2 = (dest + (i * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) <= n1) ” &&
  “ ((0 : Int) <= n2) ” &&
  “ ((0 : Int) <= src) ” &&
  “ ((src + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ ((0 : Int) <= dest) ” &&
  “ ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ (dest <= src) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2) ”
  &&  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining))))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining))))))

noncomputable def mm_copy_forward_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  mm_copy_forward_partial_solve_wit_1_pure (programVariables := programVariables) -> mm_copy_forward_partial_solve_wit_1_aux (programVariables := programVariables)

noncomputable def mm_copy_forward_partial_solve_wit_2_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (i : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) ,
forall (PreH1 : (remaining > (0 : Int))) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (remaining = (n - i))) (PreH5 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH6 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH7 : ((0 : Int) <= n1)) (PreH8 : ((0 : Int) <= n2)) (PreH9 : ((0 : Int) <= src)) (PreH10 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH11 : ((0 : Int) <= dest)) (PreH12 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH13 : ((src + (n * sizeof(UCHAR))) <= dest)) (PreH14 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH15 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  ((( &( "x" ) )) # UChar |->_)
  ** ((( &( "n" ) )) # UInt64 |-> (n))
  ** ((( &( "remaining" ) )) # UInt64 |-> (remaining))
  ** ((( &( "src" ) )) # Ptr |-> (src_2))
  ** ((( &( "dest" ) )) # Ptr |-> (dest_2))
  ** (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))))
|--
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_initialized  ( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - (n - i)))) src_2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_in  src_2 b1 n1 b2 n2) ” &&
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - (n - i))))))) ” &&
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - (n - i))))))) ”
) ∨
(
forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (i : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) ,
forall (PreH1 : (remaining <= 18446744073709551615)) (PreH2 : (n <= 18446744073709551615)) (PreH3 : (remaining >= (0 : Int))) (PreH4 : (n >= (0 : Int))) (PreH5 : (remaining > (0 : Int))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (remaining = (n - i))) (PreH9 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH10 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH11 : ((0 : Int) <= n1)) (PreH12 : ((0 : Int) <= n2)) (PreH13 : ((0 : Int) <= src)) (PreH14 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH15 : ((0 : Int) <= dest)) (PreH16 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH17 : ((src + (n * sizeof(UCHAR))) <= dest)) (PreH18 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH19 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  ((( &( "x" ) )) # UChar |->_)
  ** ((( &( "n" ) )) # UInt64 |-> (n))
  ** ((( &( "remaining" ) )) # UInt64 |-> (remaining))
  ** ((( &( "src" ) )) # Ptr |-> (src_2))
  ** ((( &( "dest" ) )) # Ptr |-> (dest_2))
  ** (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))))
|--
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - (n - i))))))) ” &&
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - (n - i))))))) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_in  src_2 b1 n1 b2 n2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_initialized  ( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - (n - i)))) src_2) ”
)

noncomputable def mm_copy_forward_partial_solve_wit_2_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (i : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) ,
forall (PreH1 : (remaining <= 18446744073709551615)) (PreH2 : (n <= 18446744073709551615)) (PreH3 : (remaining >= (0 : Int))) (PreH4 : (n >= (0 : Int))) (PreH5 : (remaining > (0 : Int))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (remaining = (n - i))) (PreH9 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH10 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH11 : ((0 : Int) <= n1)) (PreH12 : ((0 : Int) <= n2)) (PreH13 : ((0 : Int) <= src)) (PreH14 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH15 : ((0 : Int) <= dest)) (PreH16 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH17 : ((src + (n * sizeof(UCHAR))) <= dest)) (PreH18 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH19 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  ((( &( "x" ) )) # UChar |->_)
  ** ((( &( "n" ) )) # UInt64 |-> (n))
  ** ((( &( "remaining" ) )) # UInt64 |-> (remaining))
  ** ((( &( "src" ) )) # Ptr |-> (src_2))
  ** ((( &( "dest" ) )) # Ptr |-> (dest_2))
  ** (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))))
|--
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - (n - i))))))) ”

noncomputable def mm_copy_forward_partial_solve_wit_2_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (i : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) ,
forall (PreH1 : (remaining <= 18446744073709551615)) (PreH2 : (n <= 18446744073709551615)) (PreH3 : (remaining >= (0 : Int))) (PreH4 : (n >= (0 : Int))) (PreH5 : (remaining > (0 : Int))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (remaining = (n - i))) (PreH9 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH10 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH11 : ((0 : Int) <= n1)) (PreH12 : ((0 : Int) <= n2)) (PreH13 : ((0 : Int) <= src)) (PreH14 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH15 : ((0 : Int) <= dest)) (PreH16 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH17 : ((src + (n * sizeof(UCHAR))) <= dest)) (PreH18 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH19 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  ((( &( "x" ) )) # UChar |->_)
  ** ((( &( "n" ) )) # UInt64 |-> (n))
  ** ((( &( "remaining" ) )) # UInt64 |-> (remaining))
  ** ((( &( "src" ) )) # Ptr |-> (src_2))
  ** ((( &( "dest" ) )) # Ptr |-> (dest_2))
  ** (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))))
|--
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - (n - i))))))) ”

noncomputable def mm_copy_forward_partial_solve_wit_2_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (i : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) ,
forall (PreH1 : (remaining <= 18446744073709551615)) (PreH2 : (n <= 18446744073709551615)) (PreH3 : (remaining >= (0 : Int))) (PreH4 : (n >= (0 : Int))) (PreH5 : (remaining > (0 : Int))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (remaining = (n - i))) (PreH9 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH10 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH11 : ((0 : Int) <= n1)) (PreH12 : ((0 : Int) <= n2)) (PreH13 : ((0 : Int) <= src)) (PreH14 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH15 : ((0 : Int) <= dest)) (PreH16 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH17 : ((src + (n * sizeof(UCHAR))) <= dest)) (PreH18 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH19 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  ((( &( "x" ) )) # UChar |->_)
  ** ((( &( "n" ) )) # UInt64 |-> (n))
  ** ((( &( "remaining" ) )) # UInt64 |-> (remaining))
  ** ((( &( "src" ) )) # Ptr |-> (src_2))
  ** ((( &( "dest" ) )) # Ptr |-> (dest_2))
  ** (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))))
|--
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_in  src_2 b1 n1 b2 n2) ”

noncomputable def mm_copy_forward_partial_solve_wit_2_pure_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (i : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) ,
forall (PreH1 : (remaining <= 18446744073709551615)) (PreH2 : (n <= 18446744073709551615)) (PreH3 : (remaining >= (0 : Int))) (PreH4 : (n >= (0 : Int))) (PreH5 : (remaining > (0 : Int))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (remaining = (n - i))) (PreH9 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH10 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH11 : ((0 : Int) <= n1)) (PreH12 : ((0 : Int) <= n2)) (PreH13 : ((0 : Int) <= src)) (PreH14 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH15 : ((0 : Int) <= dest)) (PreH16 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH17 : ((src + (n * sizeof(UCHAR))) <= dest)) (PreH18 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH19 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  ((( &( "x" ) )) # UChar |->_)
  ** ((( &( "n" ) )) # UInt64 |-> (n))
  ** ((( &( "remaining" ) )) # UInt64 |-> (remaining))
  ** ((( &( "src" ) )) # Ptr |-> (src_2))
  ** ((( &( "dest" ) )) # Ptr |-> (dest_2))
  ** (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))))
|--
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_initialized  ( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - (n - i)))) src_2) ”

noncomputable def mm_copy_forward_partial_solve_wit_2_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (i : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) ,
forall (PreH1 : (remaining > (0 : Int))) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (remaining = (n - i))) (PreH5 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH6 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH7 : ((0 : Int) <= n1)) (PreH8 : ((0 : Int) <= n2)) (PreH9 : ((0 : Int) <= src)) (PreH10 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH11 : ((0 : Int) <= dest)) (PreH12 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH13 : ((src + (n * sizeof(UCHAR))) <= dest)) (PreH14 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH15 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (i)))))
|--
  “ ((0 : Int) <= n1) ” &&
  “ ((0 : Int) <= n2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_in  src_2 b1 n1 b2 n2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_initialized  ( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining))) src_2) ” &&
  “ (remaining > (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (remaining = (n - i)) ” &&
  “ (src_2 = (src + (i * sizeof(UCHAR)))) ” &&
  “ (dest_2 = (dest + (i * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) <= n1) ” &&
  “ ((0 : Int) <= n2) ” &&
  “ ((0 : Int) <= src) ” &&
  “ ((src + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ ((0 : Int) <= dest) ” &&
  “ ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ ((src + (n * sizeof(UCHAR))) <= dest) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2) ”
  &&  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining))))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining))))))

noncomputable def mm_copy_forward_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  mm_copy_forward_partial_solve_wit_2_pure (programVariables := programVariables) -> mm_copy_forward_partial_solve_wit_2_aux (programVariables := programVariables)

noncomputable def mm_copy_forward_partial_solve_wit_3_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (i : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) (retval : Int) ,
forall (PreH1 : (( SimpleC.stdlib.glibc.memmove_lib.mm_lookup  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining)))) (src_2)) = ((@Option.some Int) (retval)))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= 255)) (PreH4 : (remaining > (0 : Int))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (remaining = (n - i))) (PreH8 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH9 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH10 : ((0 : Int) <= n1)) (PreH11 : ((0 : Int) <= n2)) (PreH12 : ((0 : Int) <= src)) (PreH13 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH14 : ((0 : Int) <= dest)) (PreH15 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH16 : (dest <= src)) (PreH17 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH18 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining))))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining))))))
  ** ((( &( "x" ) )) # UChar |-> (retval))
  ** ((( &( "n" ) )) # UInt64 |-> (n))
  ** ((( &( "remaining" ) )) # UInt64 |-> ((remaining - 1)))
  ** ((( &( "src" ) )) # Ptr |-> ((src_2 + (1 * sizeof(UCHAR)))))
  ** ((( &( "dest" ) )) # Ptr |-> (dest_2))
|--
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_in  dest_2 b1 n1 b2 n2) ” &&
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - (n - i)))))) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (((n - ((n - i) - 1)) - 1)))))) ” &&
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - (n - i)))))) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (((n - ((n - i) - 1)) - 1)))))) ”
) ∨
(
forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (i : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) (retval : Int) ,
forall (PreH1 : ((remaining - 1) <= 18446744073709551615)) (PreH2 : (n <= 18446744073709551615)) (PreH3 : ((remaining - 1) >= (0 : Int))) (PreH4 : (n >= (0 : Int))) (PreH5 : (( SimpleC.stdlib.glibc.memmove_lib.mm_lookup  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining)))) (src_2)) = ((@Option.some Int) (retval)))) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval <= 255)) (PreH8 : (remaining > (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (remaining = (n - i))) (PreH12 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH13 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH14 : ((0 : Int) <= n1)) (PreH15 : ((0 : Int) <= n2)) (PreH16 : ((0 : Int) <= src)) (PreH17 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH18 : ((0 : Int) <= dest)) (PreH19 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH20 : (dest <= src)) (PreH21 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH22 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining))))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining))))))
  ** ((( &( "x" ) )) # UChar |-> (retval))
  ** ((( &( "n" ) )) # UInt64 |-> (n))
  ** ((( &( "remaining" ) )) # UInt64 |-> ((remaining - 1)))
  ** ((( &( "src" ) )) # Ptr |-> ((src_2 + (1 * sizeof(UCHAR)))))
  ** ((( &( "dest" ) )) # Ptr |-> (dest_2))
|--
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - (n - i)))))) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (((n - ((n - i) - 1)) - 1)))))) ” &&
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - (n - i)))))) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (((n - ((n - i) - 1)) - 1)))))) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_in  dest_2 b1 n1 b2 n2) ”
)

noncomputable def mm_copy_forward_partial_solve_wit_3_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (i : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) (retval : Int) ,
forall (PreH1 : ((remaining - 1) <= 18446744073709551615)) (PreH2 : (n <= 18446744073709551615)) (PreH3 : ((remaining - 1) >= (0 : Int))) (PreH4 : (n >= (0 : Int))) (PreH5 : (( SimpleC.stdlib.glibc.memmove_lib.mm_lookup  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining)))) (src_2)) = ((@Option.some Int) (retval)))) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval <= 255)) (PreH8 : (remaining > (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (remaining = (n - i))) (PreH12 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH13 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH14 : ((0 : Int) <= n1)) (PreH15 : ((0 : Int) <= n2)) (PreH16 : ((0 : Int) <= src)) (PreH17 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH18 : ((0 : Int) <= dest)) (PreH19 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH20 : (dest <= src)) (PreH21 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH22 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining))))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining))))))
  ** ((( &( "x" ) )) # UChar |-> (retval))
  ** ((( &( "n" ) )) # UInt64 |-> (n))
  ** ((( &( "remaining" ) )) # UInt64 |-> ((remaining - 1)))
  ** ((( &( "src" ) )) # Ptr |-> ((src_2 + (1 * sizeof(UCHAR)))))
  ** ((( &( "dest" ) )) # Ptr |-> (dest_2))
|--
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - (n - i)))))) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (((n - ((n - i) - 1)) - 1)))))) ”

noncomputable def mm_copy_forward_partial_solve_wit_3_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (i : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) (retval : Int) ,
forall (PreH1 : ((remaining - 1) <= 18446744073709551615)) (PreH2 : (n <= 18446744073709551615)) (PreH3 : ((remaining - 1) >= (0 : Int))) (PreH4 : (n >= (0 : Int))) (PreH5 : (( SimpleC.stdlib.glibc.memmove_lib.mm_lookup  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining)))) (src_2)) = ((@Option.some Int) (retval)))) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval <= 255)) (PreH8 : (remaining > (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (remaining = (n - i))) (PreH12 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH13 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH14 : ((0 : Int) <= n1)) (PreH15 : ((0 : Int) <= n2)) (PreH16 : ((0 : Int) <= src)) (PreH17 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH18 : ((0 : Int) <= dest)) (PreH19 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH20 : (dest <= src)) (PreH21 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH22 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining))))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining))))))
  ** ((( &( "x" ) )) # UChar |-> (retval))
  ** ((( &( "n" ) )) # UInt64 |-> (n))
  ** ((( &( "remaining" ) )) # UInt64 |-> ((remaining - 1)))
  ** ((( &( "src" ) )) # Ptr |-> ((src_2 + (1 * sizeof(UCHAR)))))
  ** ((( &( "dest" ) )) # Ptr |-> (dest_2))
|--
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - (n - i)))))) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (((n - ((n - i) - 1)) - 1)))))) ”

noncomputable def mm_copy_forward_partial_solve_wit_3_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (i : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) (retval : Int) ,
forall (PreH1 : ((remaining - 1) <= 18446744073709551615)) (PreH2 : (n <= 18446744073709551615)) (PreH3 : ((remaining - 1) >= (0 : Int))) (PreH4 : (n >= (0 : Int))) (PreH5 : (( SimpleC.stdlib.glibc.memmove_lib.mm_lookup  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining)))) (src_2)) = ((@Option.some Int) (retval)))) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval <= 255)) (PreH8 : (remaining > (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (remaining = (n - i))) (PreH12 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH13 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH14 : ((0 : Int) <= n1)) (PreH15 : ((0 : Int) <= n2)) (PreH16 : ((0 : Int) <= src)) (PreH17 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH18 : ((0 : Int) <= dest)) (PreH19 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH20 : (dest <= src)) (PreH21 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH22 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining))))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining))))))
  ** ((( &( "x" ) )) # UChar |-> (retval))
  ** ((( &( "n" ) )) # UInt64 |-> (n))
  ** ((( &( "remaining" ) )) # UInt64 |-> ((remaining - 1)))
  ** ((( &( "src" ) )) # Ptr |-> ((src_2 + (1 * sizeof(UCHAR)))))
  ** ((( &( "dest" ) )) # Ptr |-> (dest_2))
|--
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_in  dest_2 b1 n1 b2 n2) ”

noncomputable def mm_copy_forward_partial_solve_wit_3_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (i : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) (retval : Int) ,
forall (PreH1 : (( SimpleC.stdlib.glibc.memmove_lib.mm_lookup  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining)))) (src_2)) = ((@Option.some Int) (retval)))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= 255)) (PreH4 : (remaining > (0 : Int))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (remaining = (n - i))) (PreH8 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH9 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH10 : ((0 : Int) <= n1)) (PreH11 : ((0 : Int) <= n2)) (PreH12 : ((0 : Int) <= src)) (PreH13 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH14 : ((0 : Int) <= dest)) (PreH15 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH16 : (dest <= src)) (PreH17 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH18 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining))))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining))))))
|--
  “ ((0 : Int) <= n1) ” &&
  “ ((0 : Int) <= n2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_in  dest_2 b1 n1 b2 n2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2) ” &&
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_lookup  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining)))) (src_2)) = ((@Option.some Int) (retval))) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval <= 255) ” &&
  “ (remaining > (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (remaining = (n - i)) ” &&
  “ (src_2 = (src + (i * sizeof(UCHAR)))) ” &&
  “ (dest_2 = (dest + (i * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) <= n1) ” &&
  “ ((0 : Int) <= n2) ” &&
  “ ((0 : Int) <= src) ” &&
  “ ((src + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ ((0 : Int) <= dest) ” &&
  “ ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ (dest <= src) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2) ”
  &&  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (((n - (remaining - 1)) - 1))))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (((n - (remaining - 1)) - 1))))))

noncomputable def mm_copy_forward_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  mm_copy_forward_partial_solve_wit_3_pure (programVariables := programVariables) -> mm_copy_forward_partial_solve_wit_3_aux (programVariables := programVariables)

noncomputable def mm_copy_forward_partial_solve_wit_4_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (i : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) (retval : Int) ,
forall (PreH1 : (( SimpleC.stdlib.glibc.memmove_lib.mm_lookup  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining)))) (src_2)) = ((@Option.some Int) (retval)))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= 255)) (PreH4 : (remaining > (0 : Int))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (remaining = (n - i))) (PreH8 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH9 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH10 : ((0 : Int) <= n1)) (PreH11 : ((0 : Int) <= n2)) (PreH12 : ((0 : Int) <= src)) (PreH13 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH14 : ((0 : Int) <= dest)) (PreH15 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH16 : ((src + (n * sizeof(UCHAR))) <= dest)) (PreH17 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH18 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining))))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining))))))
  ** ((( &( "x" ) )) # UChar |-> (retval))
  ** ((( &( "n" ) )) # UInt64 |-> (n))
  ** ((( &( "remaining" ) )) # UInt64 |-> ((remaining - 1)))
  ** ((( &( "src" ) )) # Ptr |-> ((src_2 + (1 * sizeof(UCHAR)))))
  ** ((( &( "dest" ) )) # Ptr |-> (dest_2))
|--
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_in  dest_2 b1 n1 b2 n2) ” &&
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - (n - i)))))) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (((n - ((n - i) - 1)) - 1)))))) ” &&
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - (n - i)))))) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (((n - ((n - i) - 1)) - 1)))))) ”
) ∨
(
forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (i : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) (retval : Int) ,
forall (PreH1 : ((remaining - 1) <= 18446744073709551615)) (PreH2 : (n <= 18446744073709551615)) (PreH3 : ((remaining - 1) >= (0 : Int))) (PreH4 : (n >= (0 : Int))) (PreH5 : (( SimpleC.stdlib.glibc.memmove_lib.mm_lookup  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining)))) (src_2)) = ((@Option.some Int) (retval)))) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval <= 255)) (PreH8 : (remaining > (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (remaining = (n - i))) (PreH12 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH13 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH14 : ((0 : Int) <= n1)) (PreH15 : ((0 : Int) <= n2)) (PreH16 : ((0 : Int) <= src)) (PreH17 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH18 : ((0 : Int) <= dest)) (PreH19 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH20 : ((src + (n * sizeof(UCHAR))) <= dest)) (PreH21 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH22 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining))))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining))))))
  ** ((( &( "x" ) )) # UChar |-> (retval))
  ** ((( &( "n" ) )) # UInt64 |-> (n))
  ** ((( &( "remaining" ) )) # UInt64 |-> ((remaining - 1)))
  ** ((( &( "src" ) )) # Ptr |-> ((src_2 + (1 * sizeof(UCHAR)))))
  ** ((( &( "dest" ) )) # Ptr |-> (dest_2))
|--
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - (n - i)))))) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (((n - ((n - i) - 1)) - 1)))))) ” &&
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - (n - i)))))) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (((n - ((n - i) - 1)) - 1)))))) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_in  dest_2 b1 n1 b2 n2) ”
)

noncomputable def mm_copy_forward_partial_solve_wit_4_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (i : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) (retval : Int) ,
forall (PreH1 : ((remaining - 1) <= 18446744073709551615)) (PreH2 : (n <= 18446744073709551615)) (PreH3 : ((remaining - 1) >= (0 : Int))) (PreH4 : (n >= (0 : Int))) (PreH5 : (( SimpleC.stdlib.glibc.memmove_lib.mm_lookup  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining)))) (src_2)) = ((@Option.some Int) (retval)))) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval <= 255)) (PreH8 : (remaining > (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (remaining = (n - i))) (PreH12 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH13 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH14 : ((0 : Int) <= n1)) (PreH15 : ((0 : Int) <= n2)) (PreH16 : ((0 : Int) <= src)) (PreH17 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH18 : ((0 : Int) <= dest)) (PreH19 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH20 : ((src + (n * sizeof(UCHAR))) <= dest)) (PreH21 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH22 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining))))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining))))))
  ** ((( &( "x" ) )) # UChar |-> (retval))
  ** ((( &( "n" ) )) # UInt64 |-> (n))
  ** ((( &( "remaining" ) )) # UInt64 |-> ((remaining - 1)))
  ** ((( &( "src" ) )) # Ptr |-> ((src_2 + (1 * sizeof(UCHAR)))))
  ** ((( &( "dest" ) )) # Ptr |-> (dest_2))
|--
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - (n - i)))))) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (((n - ((n - i) - 1)) - 1)))))) ”

noncomputable def mm_copy_forward_partial_solve_wit_4_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (i : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) (retval : Int) ,
forall (PreH1 : ((remaining - 1) <= 18446744073709551615)) (PreH2 : (n <= 18446744073709551615)) (PreH3 : ((remaining - 1) >= (0 : Int))) (PreH4 : (n >= (0 : Int))) (PreH5 : (( SimpleC.stdlib.glibc.memmove_lib.mm_lookup  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining)))) (src_2)) = ((@Option.some Int) (retval)))) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval <= 255)) (PreH8 : (remaining > (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (remaining = (n - i))) (PreH12 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH13 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH14 : ((0 : Int) <= n1)) (PreH15 : ((0 : Int) <= n2)) (PreH16 : ((0 : Int) <= src)) (PreH17 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH18 : ((0 : Int) <= dest)) (PreH19 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH20 : ((src + (n * sizeof(UCHAR))) <= dest)) (PreH21 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH22 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining))))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining))))))
  ** ((( &( "x" ) )) # UChar |-> (retval))
  ** ((( &( "n" ) )) # UInt64 |-> (n))
  ** ((( &( "remaining" ) )) # UInt64 |-> ((remaining - 1)))
  ** ((( &( "src" ) )) # Ptr |-> ((src_2 + (1 * sizeof(UCHAR)))))
  ** ((( &( "dest" ) )) # Ptr |-> (dest_2))
|--
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - (n - i)))))) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (((n - ((n - i) - 1)) - 1)))))) ”

noncomputable def mm_copy_forward_partial_solve_wit_4_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (i : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) (retval : Int) ,
forall (PreH1 : ((remaining - 1) <= 18446744073709551615)) (PreH2 : (n <= 18446744073709551615)) (PreH3 : ((remaining - 1) >= (0 : Int))) (PreH4 : (n >= (0 : Int))) (PreH5 : (( SimpleC.stdlib.glibc.memmove_lib.mm_lookup  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining)))) (src_2)) = ((@Option.some Int) (retval)))) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval <= 255)) (PreH8 : (remaining > (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (remaining = (n - i))) (PreH12 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH13 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH14 : ((0 : Int) <= n1)) (PreH15 : ((0 : Int) <= n2)) (PreH16 : ((0 : Int) <= src)) (PreH17 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH18 : ((0 : Int) <= dest)) (PreH19 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH20 : ((src + (n * sizeof(UCHAR))) <= dest)) (PreH21 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH22 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining))))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining))))))
  ** ((( &( "x" ) )) # UChar |-> (retval))
  ** ((( &( "n" ) )) # UInt64 |-> (n))
  ** ((( &( "remaining" ) )) # UInt64 |-> ((remaining - 1)))
  ** ((( &( "src" ) )) # Ptr |-> ((src_2 + (1 * sizeof(UCHAR)))))
  ** ((( &( "dest" ) )) # Ptr |-> (dest_2))
|--
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_in  dest_2 b1 n1 b2 n2) ”

noncomputable def mm_copy_forward_partial_solve_wit_4_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (i : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) (retval : Int) ,
forall (PreH1 : (( SimpleC.stdlib.glibc.memmove_lib.mm_lookup  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining)))) (src_2)) = ((@Option.some Int) (retval)))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= 255)) (PreH4 : (remaining > (0 : Int))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (remaining = (n - i))) (PreH8 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH9 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH10 : ((0 : Int) <= n1)) (PreH11 : ((0 : Int) <= n2)) (PreH12 : ((0 : Int) <= src)) (PreH13 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH14 : ((0 : Int) <= dest)) (PreH15 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH16 : ((src + (n * sizeof(UCHAR))) <= dest)) (PreH17 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH18 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining))))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining))))))
|--
  “ ((0 : Int) <= n1) ” &&
  “ ((0 : Int) <= n2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_in  dest_2 b1 n1 b2 n2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2) ” &&
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_lookup  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) ((n - remaining)))) (src_2)) = ((@Option.some Int) (retval))) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval <= 255) ” &&
  “ (remaining > (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (remaining = (n - i)) ” &&
  “ (src_2 = (src + (i * sizeof(UCHAR)))) ” &&
  “ (dest_2 = (dest + (i * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) <= n1) ” &&
  “ ((0 : Int) <= n2) ” &&
  “ ((0 : Int) <= src) ” &&
  “ ((src + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ ((0 : Int) <= dest) ” &&
  “ ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ ((src + (n * sizeof(UCHAR))) <= dest) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2) ”
  &&  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (((n - (remaining - 1)) - 1))))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (((n - (remaining - 1)) - 1))))))

noncomputable def mm_copy_forward_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  mm_copy_forward_partial_solve_wit_4_pure (programVariables := programVariables) -> mm_copy_forward_partial_solve_wit_4_aux (programVariables := programVariables)

noncomputable def mm_copy_backward_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) ,
forall (PreH1 : ((0 : Int) <= remaining)) (PreH2 : (remaining <= n)) (PreH3 : (src_2 = (src + (remaining * sizeof(UCHAR))))) (PreH4 : (dest_2 = (dest + (remaining * sizeof(UCHAR))))) (PreH5 : ((0 : Int) <= n1)) (PreH6 : ((0 : Int) <= n2)) (PreH7 : ((0 : Int) <= src)) (PreH8 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH9 : ((0 : Int) <= dest)) (PreH10 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH11 : (src <= dest)) (PreH12 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH13 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  ((( &( "remaining" ) )) # UInt64 |-> (remaining))
  ** ((( &( "n" ) )) # UInt64 |-> (n))
  ** ((( &( "src" ) )) # Ptr |-> (src_2))
  ** ((( &( "dest" ) )) # Ptr |-> (dest_2))
  ** (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining))))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining))))))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def mm_copy_backward_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) ,
forall (PreH1 : (remaining > (0 : Int))) (PreH2 : ((0 : Int) <= remaining)) (PreH3 : (remaining <= n)) (PreH4 : (src_2 = (src + (remaining * sizeof(UCHAR))))) (PreH5 : (dest_2 = (dest + (remaining * sizeof(UCHAR))))) (PreH6 : ((0 : Int) <= n1)) (PreH7 : ((0 : Int) <= n2)) (PreH8 : ((0 : Int) <= src)) (PreH9 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH10 : ((0 : Int) <= dest)) (PreH11 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH12 : (src <= dest)) (PreH13 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH14 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  ((( &( "remaining" ) )) # UInt64 |-> (remaining))
  ** ((( &( "n" ) )) # UInt64 |-> (n))
  ** ((( &( "src" ) )) # Ptr |-> (src_2))
  ** ((( &( "dest" ) )) # Ptr |-> (dest_2))
  ** (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining))))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining))))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def mm_copy_backward_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) (retval : Int) ,
forall (PreH1 : (( SimpleC.stdlib.glibc.memmove_lib.mm_lookup  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining)))) ((src_2 + ((-1) * sizeof(UCHAR))))) = ((@Option.some Int) (retval)))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= 255)) (PreH4 : (remaining > (0 : Int))) (PreH5 : ((0 : Int) <= remaining)) (PreH6 : (remaining <= n)) (PreH7 : (src_2 = (src + (remaining * sizeof(UCHAR))))) (PreH8 : (dest_2 = (dest + (remaining * sizeof(UCHAR))))) (PreH9 : ((0 : Int) <= n1)) (PreH10 : ((0 : Int) <= n2)) (PreH11 : ((0 : Int) <= src)) (PreH12 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH13 : ((0 : Int) <= dest)) (PreH14 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH15 : (src <= dest)) (PreH16 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH17 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining))))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining))))))
  ** ((( &( "x" ) )) # UChar |-> (retval))
  ** ((( &( "remaining" ) )) # UInt64 |-> (remaining))
  ** ((( &( "n" ) )) # UInt64 |-> (n))
  ** ((( &( "src" ) )) # Ptr |-> ((src_2 + ((-1) * sizeof(UCHAR)))))
  ** ((( &( "dest" ) )) # Ptr |-> (dest_2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def mm_copy_backward_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) (retval : Int) ,
forall (PreH1 : (( SimpleC.stdlib.glibc.memmove_lib.mm_lookup  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining)))) ((src_2 + ((-1) * sizeof(UCHAR))))) = ((@Option.some Int) (retval)))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= 255)) (PreH4 : (remaining > (0 : Int))) (PreH5 : ((0 : Int) <= remaining)) (PreH6 : (remaining <= n)) (PreH7 : (src_2 = (src + (remaining * sizeof(UCHAR))))) (PreH8 : (dest_2 = (dest + (remaining * sizeof(UCHAR))))) (PreH9 : ((0 : Int) <= n1)) (PreH10 : ((0 : Int) <= n2)) (PreH11 : ((0 : Int) <= src)) (PreH12 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH13 : ((0 : Int) <= dest)) (PreH14 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH15 : (src <= dest)) (PreH16 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH17 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining))))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining))))))
  ** ((( &( "x" ) )) # UChar |-> (retval))
  ** ((( &( "remaining" ) )) # UInt64 |-> (remaining))
  ** ((( &( "n" ) )) # UInt64 |-> (n))
  ** ((( &( "src" ) )) # Ptr |-> ((src_2 + ((-1) * sizeof(UCHAR)))))
  ** ((( &( "dest" ) )) # Ptr |-> ((dest_2 + ((-1) * sizeof(UCHAR)))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def mm_copy_backward_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : ((0 : Int) <= n1)) (PreH3 : ((0 : Int) <= n2)) (PreH4 : ((0 : Int) <= src)) (PreH5 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH6 : ((0 : Int) <= dest)) (PreH7 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH8 : (src <= dest)) (PreH9 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH10 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m)))
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= n) ” &&
  “ ((src + (n * sizeof(UCHAR))) = (src + (n * sizeof(UCHAR)))) ” &&
  “ ((dest + (n * sizeof(UCHAR))) = (dest + (n * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) <= n1) ” &&
  “ ((0 : Int) <= n2) ” &&
  “ ((0 : Int) <= src) ” &&
  “ ((src + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ ((0 : Int) <= dest) ” &&
  “ ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ (src <= dest) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2) ”
  &&  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (n * sizeof(UCHAR)))) ((dest + (n * sizeof(UCHAR)))) ((n - n))))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (n * sizeof(UCHAR)))) ((dest + (n * sizeof(UCHAR)))) ((n - n))))))
) ∨
(
forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : ((0 : Int) <= n1)) (PreH3 : ((0 : Int) <= n2)) (PreH4 : ((0 : Int) <= src)) (PreH5 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH6 : ((0 : Int) <= dest)) (PreH7 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH8 : (src <= dest)) (PreH9 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH10 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  TT && emp 
|--
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (n * sizeof(UCHAR)))) ((dest + (n * sizeof(UCHAR)))) ((n - n)))))) ” &&
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m)) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (n * sizeof(UCHAR)))) ((dest + (n * sizeof(UCHAR)))) ((n - n)))))) ”
  &&  emp
)

noncomputable def mm_copy_backward_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : ((0 : Int) <= n1)) (PreH3 : ((0 : Int) <= n2)) (PreH4 : ((0 : Int) <= src)) (PreH5 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH6 : ((0 : Int) <= dest)) (PreH7 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH8 : (src <= dest)) (PreH9 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH10 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (n * sizeof(UCHAR)))) ((dest + (n * sizeof(UCHAR)))) ((n - n))))))

noncomputable def mm_copy_backward_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : ((0 : Int) <= n1)) (PreH3 : ((0 : Int) <= n2)) (PreH4 : ((0 : Int) <= src)) (PreH5 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH6 : ((0 : Int) <= dest)) (PreH7 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH8 : (src <= dest)) (PreH9 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH10 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m)) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (n * sizeof(UCHAR)))) ((dest + (n * sizeof(UCHAR)))) ((n - n))))))

noncomputable def mm_copy_backward_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) (retval : Int) ,
forall (PreH1 : (( SimpleC.stdlib.glibc.memmove_lib.mm_lookup  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining)))) ((src_2 + ((-1) * sizeof(UCHAR))))) = ((@Option.some Int) (retval)))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= 255)) (PreH4 : (remaining > (0 : Int))) (PreH5 : ((0 : Int) <= remaining)) (PreH6 : (remaining <= n)) (PreH7 : (src_2 = (src + (remaining * sizeof(UCHAR))))) (PreH8 : (dest_2 = (dest + (remaining * sizeof(UCHAR))))) (PreH9 : ((0 : Int) <= n1)) (PreH10 : ((0 : Int) <= n2)) (PreH11 : ((0 : Int) <= src)) (PreH12 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH13 : ((0 : Int) <= dest)) (PreH14 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH15 : (src <= dest)) (PreH16 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH17 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_write  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (((remaining - 1) + 1) * sizeof(UCHAR)))) ((dest + (((remaining - 1) + 1) * sizeof(UCHAR)))) ((n - ((remaining - 1) + 1))))) ((dest_2 + ((-1) * sizeof(UCHAR)))) (((@Option.some Int) (retval)))))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_write  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (((remaining - 1) + 1) * sizeof(UCHAR)))) ((dest + (((remaining - 1) + 1) * sizeof(UCHAR)))) ((n - ((remaining - 1) + 1))))) ((dest_2 + ((-1) * sizeof(UCHAR)))) (((@Option.some Int) (retval)))))))
|--
  “ ((0 : Int) <= (remaining - 1)) ” &&
  “ ((remaining - 1) <= n) ” &&
  “ ((src_2 + ((-1) * sizeof(UCHAR))) = (src + ((remaining - 1) * sizeof(UCHAR)))) ” &&
  “ ((dest_2 + ((-1) * sizeof(UCHAR))) = (dest + ((remaining - 1) * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) <= n1) ” &&
  “ ((0 : Int) <= n2) ” &&
  “ ((0 : Int) <= src) ” &&
  “ ((src + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ ((0 : Int) <= dest) ” &&
  “ ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ (src <= dest) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2) ”
  &&  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + ((remaining - 1) * sizeof(UCHAR)))) ((dest + ((remaining - 1) * sizeof(UCHAR)))) ((n - (remaining - 1)))))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + ((remaining - 1) * sizeof(UCHAR)))) ((dest + ((remaining - 1) * sizeof(UCHAR)))) ((n - (remaining - 1)))))))
) ∨
(
forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) (retval : Int) ,
forall (PreH1 : (( SimpleC.stdlib.glibc.memmove_lib.mm_lookup  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining)))) ((src_2 + ((-1) * sizeof(UCHAR))))) = ((@Option.some Int) (retval)))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= 255)) (PreH4 : (remaining > (0 : Int))) (PreH5 : ((0 : Int) <= remaining)) (PreH6 : (remaining <= n)) (PreH7 : (src_2 = (src + (remaining * sizeof(UCHAR))))) (PreH8 : (dest_2 = (dest + (remaining * sizeof(UCHAR))))) (PreH9 : ((0 : Int) <= n1)) (PreH10 : ((0 : Int) <= n2)) (PreH11 : ((0 : Int) <= src)) (PreH12 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH13 : ((0 : Int) <= dest)) (PreH14 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH15 : (src <= dest)) (PreH16 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH17 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  TT && emp 
|--
  “ ((dest_2 + ((-1) * sizeof(UCHAR))) = (dest + ((remaining - 1) * sizeof(UCHAR)))) ” &&
  “ ((src_2 + ((-1) * sizeof(UCHAR))) = (src + ((remaining - 1) * sizeof(UCHAR)))) ” &&
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_write  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (((remaining - 1) + 1) * sizeof(UCHAR)))) ((dest + (((remaining - 1) + 1) * sizeof(UCHAR)))) ((n - ((remaining - 1) + 1))))) ((dest_2 + ((-1) * sizeof(UCHAR)))) (((@Option.some Int) (retval)))))) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + ((remaining - 1) * sizeof(UCHAR)))) ((dest + ((remaining - 1) * sizeof(UCHAR)))) ((n - (remaining - 1))))))) ” &&
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_write  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (((remaining - 1) + 1) * sizeof(UCHAR)))) ((dest + (((remaining - 1) + 1) * sizeof(UCHAR)))) ((n - ((remaining - 1) + 1))))) ((dest_2 + ((-1) * sizeof(UCHAR)))) (((@Option.some Int) (retval)))))) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + ((remaining - 1) * sizeof(UCHAR)))) ((dest + ((remaining - 1) * sizeof(UCHAR)))) ((n - (remaining - 1))))))) ”
  &&  emp
)

noncomputable def mm_copy_backward_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) (retval : Int) ,
forall (PreH1 : (( SimpleC.stdlib.glibc.memmove_lib.mm_lookup  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining)))) ((src_2 + ((-1) * sizeof(UCHAR))))) = ((@Option.some Int) (retval)))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= 255)) (PreH4 : (remaining > (0 : Int))) (PreH5 : ((0 : Int) <= remaining)) (PreH6 : (remaining <= n)) (PreH7 : (src_2 = (src + (remaining * sizeof(UCHAR))))) (PreH8 : (dest_2 = (dest + (remaining * sizeof(UCHAR))))) (PreH9 : ((0 : Int) <= n1)) (PreH10 : ((0 : Int) <= n2)) (PreH11 : ((0 : Int) <= src)) (PreH12 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH13 : ((0 : Int) <= dest)) (PreH14 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH15 : (src <= dest)) (PreH16 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH17 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  ((dest_2 + ((-1) * sizeof(UCHAR))) = (dest + ((remaining - 1) * sizeof(UCHAR))))

noncomputable def mm_copy_backward_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) (retval : Int) ,
forall (PreH1 : (( SimpleC.stdlib.glibc.memmove_lib.mm_lookup  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining)))) ((src_2 + ((-1) * sizeof(UCHAR))))) = ((@Option.some Int) (retval)))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= 255)) (PreH4 : (remaining > (0 : Int))) (PreH5 : ((0 : Int) <= remaining)) (PreH6 : (remaining <= n)) (PreH7 : (src_2 = (src + (remaining * sizeof(UCHAR))))) (PreH8 : (dest_2 = (dest + (remaining * sizeof(UCHAR))))) (PreH9 : ((0 : Int) <= n1)) (PreH10 : ((0 : Int) <= n2)) (PreH11 : ((0 : Int) <= src)) (PreH12 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH13 : ((0 : Int) <= dest)) (PreH14 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH15 : (src <= dest)) (PreH16 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH17 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  ((src_2 + ((-1) * sizeof(UCHAR))) = (src + ((remaining - 1) * sizeof(UCHAR))))

noncomputable def mm_copy_backward_entail_wit_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) (retval : Int) ,
forall (PreH1 : (( SimpleC.stdlib.glibc.memmove_lib.mm_lookup  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining)))) ((src_2 + ((-1) * sizeof(UCHAR))))) = ((@Option.some Int) (retval)))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= 255)) (PreH4 : (remaining > (0 : Int))) (PreH5 : ((0 : Int) <= remaining)) (PreH6 : (remaining <= n)) (PreH7 : (src_2 = (src + (remaining * sizeof(UCHAR))))) (PreH8 : (dest_2 = (dest + (remaining * sizeof(UCHAR))))) (PreH9 : ((0 : Int) <= n1)) (PreH10 : ((0 : Int) <= n2)) (PreH11 : ((0 : Int) <= src)) (PreH12 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH13 : ((0 : Int) <= dest)) (PreH14 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH15 : (src <= dest)) (PreH16 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH17 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_write  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (((remaining - 1) + 1) * sizeof(UCHAR)))) ((dest + (((remaining - 1) + 1) * sizeof(UCHAR)))) ((n - ((remaining - 1) + 1))))) ((dest_2 + ((-1) * sizeof(UCHAR)))) (((@Option.some Int) (retval)))))) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + ((remaining - 1) * sizeof(UCHAR)))) ((dest + ((remaining - 1) * sizeof(UCHAR)))) ((n - (remaining - 1)))))))

noncomputable def mm_copy_backward_entail_wit_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) (retval : Int) ,
forall (PreH1 : (( SimpleC.stdlib.glibc.memmove_lib.mm_lookup  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining)))) ((src_2 + ((-1) * sizeof(UCHAR))))) = ((@Option.some Int) (retval)))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= 255)) (PreH4 : (remaining > (0 : Int))) (PreH5 : ((0 : Int) <= remaining)) (PreH6 : (remaining <= n)) (PreH7 : (src_2 = (src + (remaining * sizeof(UCHAR))))) (PreH8 : (dest_2 = (dest + (remaining * sizeof(UCHAR))))) (PreH9 : ((0 : Int) <= n1)) (PreH10 : ((0 : Int) <= n2)) (PreH11 : ((0 : Int) <= src)) (PreH12 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH13 : ((0 : Int) <= dest)) (PreH14 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH15 : (src <= dest)) (PreH16 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH17 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_write  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (((remaining - 1) + 1) * sizeof(UCHAR)))) ((dest + (((remaining - 1) + 1) * sizeof(UCHAR)))) ((n - ((remaining - 1) + 1))))) ((dest_2 + ((-1) * sizeof(UCHAR)))) (((@Option.some Int) (retval)))))) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + ((remaining - 1) * sizeof(UCHAR)))) ((dest + ((remaining - 1) * sizeof(UCHAR)))) ((n - (remaining - 1)))))))

noncomputable def mm_copy_backward_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) ,
forall (PreH1 : (remaining <= (0 : Int))) (PreH2 : ((0 : Int) <= remaining)) (PreH3 : (remaining <= n)) (PreH4 : (src_2 = (src + (remaining * sizeof(UCHAR))))) (PreH5 : (dest_2 = (dest + (remaining * sizeof(UCHAR))))) (PreH6 : ((0 : Int) <= n1)) (PreH7 : ((0 : Int) <= n2)) (PreH8 : ((0 : Int) <= src)) (PreH9 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH10 : ((0 : Int) <= dest)) (PreH11 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH12 : (src <= dest)) (PreH13 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH14 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining))))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining))))))
|--
  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (n)))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (n)))))
) ∨
(
forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) ,
forall (PreH1 : (remaining <= (0 : Int))) (PreH2 : ((0 : Int) <= remaining)) (PreH3 : (remaining <= n)) (PreH4 : (src_2 = (src + (remaining * sizeof(UCHAR))))) (PreH5 : (dest_2 = (dest + (remaining * sizeof(UCHAR))))) (PreH6 : ((0 : Int) <= n1)) (PreH7 : ((0 : Int) <= n2)) (PreH8 : ((0 : Int) <= src)) (PreH9 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH10 : ((0 : Int) <= dest)) (PreH11 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH12 : (src <= dest)) (PreH13 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH14 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  TT && emp 
|--
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src_2) (dest_2) ((n - remaining))))) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (n))))) ” &&
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src_2) (dest_2) ((n - remaining))))) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (n))))) ”
  &&  emp
)

noncomputable def mm_copy_backward_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) ,
forall (PreH1 : (remaining <= (0 : Int))) (PreH2 : ((0 : Int) <= remaining)) (PreH3 : (remaining <= n)) (PreH4 : (src_2 = (src + (remaining * sizeof(UCHAR))))) (PreH5 : (dest_2 = (dest + (remaining * sizeof(UCHAR))))) (PreH6 : ((0 : Int) <= n1)) (PreH7 : ((0 : Int) <= n2)) (PreH8 : ((0 : Int) <= src)) (PreH9 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH10 : ((0 : Int) <= dest)) (PreH11 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH12 : (src <= dest)) (PreH13 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH14 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src_2) (dest_2) ((n - remaining))))) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (n)))))

noncomputable def mm_copy_backward_return_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) ,
forall (PreH1 : (remaining <= (0 : Int))) (PreH2 : ((0 : Int) <= remaining)) (PreH3 : (remaining <= n)) (PreH4 : (src_2 = (src + (remaining * sizeof(UCHAR))))) (PreH5 : (dest_2 = (dest + (remaining * sizeof(UCHAR))))) (PreH6 : ((0 : Int) <= n1)) (PreH7 : ((0 : Int) <= n2)) (PreH8 : ((0 : Int) <= src)) (PreH9 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH10 : ((0 : Int) <= dest)) (PreH11 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH12 : (src <= dest)) (PreH13 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH14 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src_2) (dest_2) ((n - remaining))))) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (n)))))

noncomputable def mm_copy_backward_partial_solve_wit_1_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) ,
forall (PreH1 : (remaining > (0 : Int))) (PreH2 : ((0 : Int) <= remaining)) (PreH3 : (remaining <= n)) (PreH4 : (src_2 = (src + (remaining * sizeof(UCHAR))))) (PreH5 : (dest_2 = (dest + (remaining * sizeof(UCHAR))))) (PreH6 : ((0 : Int) <= n1)) (PreH7 : ((0 : Int) <= n2)) (PreH8 : ((0 : Int) <= src)) (PreH9 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH10 : ((0 : Int) <= dest)) (PreH11 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH12 : (src <= dest)) (PreH13 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH14 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  ((( &( "x" ) )) # UChar |->_)
  ** ((( &( "remaining" ) )) # UInt64 |-> (remaining))
  ** ((( &( "n" ) )) # UInt64 |-> (n))
  ** ((( &( "src" ) )) # Ptr |-> ((src_2 + ((-1) * sizeof(UCHAR)))))
  ** ((( &( "dest" ) )) # Ptr |-> (dest_2))
  ** (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining))))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining))))))
|--
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_initialized  ( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src_2) (dest_2) ((n - remaining))) (src_2 + ((-1) * sizeof(UCHAR)))) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_in  (src_2 + ((-1) * sizeof(UCHAR))) b1 n1 b2 n2) ”
) ∨
(
forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) ,
forall (PreH1 : (n <= 18446744073709551615)) (PreH2 : (remaining <= 18446744073709551615)) (PreH3 : (n >= (0 : Int))) (PreH4 : (remaining >= (0 : Int))) (PreH5 : (remaining > (0 : Int))) (PreH6 : ((0 : Int) <= remaining)) (PreH7 : (remaining <= n)) (PreH8 : (src_2 = (src + (remaining * sizeof(UCHAR))))) (PreH9 : (dest_2 = (dest + (remaining * sizeof(UCHAR))))) (PreH10 : ((0 : Int) <= n1)) (PreH11 : ((0 : Int) <= n2)) (PreH12 : ((0 : Int) <= src)) (PreH13 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH14 : ((0 : Int) <= dest)) (PreH15 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH16 : (src <= dest)) (PreH17 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH18 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  ((( &( "x" ) )) # UChar |->_)
  ** ((( &( "remaining" ) )) # UInt64 |-> (remaining))
  ** ((( &( "n" ) )) # UInt64 |-> (n))
  ** ((( &( "src" ) )) # Ptr |-> ((src_2 + ((-1) * sizeof(UCHAR)))))
  ** ((( &( "dest" ) )) # Ptr |-> (dest_2))
  ** (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining))))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining))))))
|--
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_in  (src_2 + ((-1) * sizeof(UCHAR))) b1 n1 b2 n2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_initialized  ( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src_2) (dest_2) ((n - remaining))) (src_2 + ((-1) * sizeof(UCHAR)))) ”
)

noncomputable def mm_copy_backward_partial_solve_wit_1_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) ,
forall (PreH1 : (n <= 18446744073709551615)) (PreH2 : (remaining <= 18446744073709551615)) (PreH3 : (n >= (0 : Int))) (PreH4 : (remaining >= (0 : Int))) (PreH5 : (remaining > (0 : Int))) (PreH6 : ((0 : Int) <= remaining)) (PreH7 : (remaining <= n)) (PreH8 : (src_2 = (src + (remaining * sizeof(UCHAR))))) (PreH9 : (dest_2 = (dest + (remaining * sizeof(UCHAR))))) (PreH10 : ((0 : Int) <= n1)) (PreH11 : ((0 : Int) <= n2)) (PreH12 : ((0 : Int) <= src)) (PreH13 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH14 : ((0 : Int) <= dest)) (PreH15 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH16 : (src <= dest)) (PreH17 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH18 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  ((( &( "x" ) )) # UChar |->_)
  ** ((( &( "remaining" ) )) # UInt64 |-> (remaining))
  ** ((( &( "n" ) )) # UInt64 |-> (n))
  ** ((( &( "src" ) )) # Ptr |-> ((src_2 + ((-1) * sizeof(UCHAR)))))
  ** ((( &( "dest" ) )) # Ptr |-> (dest_2))
  ** (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining))))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining))))))
|--
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_in  (src_2 + ((-1) * sizeof(UCHAR))) b1 n1 b2 n2) ”

noncomputable def mm_copy_backward_partial_solve_wit_1_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) ,
forall (PreH1 : (n <= 18446744073709551615)) (PreH2 : (remaining <= 18446744073709551615)) (PreH3 : (n >= (0 : Int))) (PreH4 : (remaining >= (0 : Int))) (PreH5 : (remaining > (0 : Int))) (PreH6 : ((0 : Int) <= remaining)) (PreH7 : (remaining <= n)) (PreH8 : (src_2 = (src + (remaining * sizeof(UCHAR))))) (PreH9 : (dest_2 = (dest + (remaining * sizeof(UCHAR))))) (PreH10 : ((0 : Int) <= n1)) (PreH11 : ((0 : Int) <= n2)) (PreH12 : ((0 : Int) <= src)) (PreH13 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH14 : ((0 : Int) <= dest)) (PreH15 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH16 : (src <= dest)) (PreH17 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH18 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  ((( &( "x" ) )) # UChar |->_)
  ** ((( &( "remaining" ) )) # UInt64 |-> (remaining))
  ** ((( &( "n" ) )) # UInt64 |-> (n))
  ** ((( &( "src" ) )) # Ptr |-> ((src_2 + ((-1) * sizeof(UCHAR)))))
  ** ((( &( "dest" ) )) # Ptr |-> (dest_2))
  ** (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining))))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining))))))
|--
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_initialized  ( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src_2) (dest_2) ((n - remaining))) (src_2 + ((-1) * sizeof(UCHAR)))) ”

noncomputable def mm_copy_backward_partial_solve_wit_1_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) ,
forall (PreH1 : (remaining > (0 : Int))) (PreH2 : ((0 : Int) <= remaining)) (PreH3 : (remaining <= n)) (PreH4 : (src_2 = (src + (remaining * sizeof(UCHAR))))) (PreH5 : (dest_2 = (dest + (remaining * sizeof(UCHAR))))) (PreH6 : ((0 : Int) <= n1)) (PreH7 : ((0 : Int) <= n2)) (PreH8 : ((0 : Int) <= src)) (PreH9 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH10 : ((0 : Int) <= dest)) (PreH11 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH12 : (src <= dest)) (PreH13 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH14 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining))))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining))))))
|--
  “ ((0 : Int) <= n1) ” &&
  “ ((0 : Int) <= n2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_in  (src_2 + ((-1) * sizeof(UCHAR))) b1 n1 b2 n2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_initialized  ( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining))) (src_2 + ((-1) * sizeof(UCHAR)))) ” &&
  “ (remaining > (0 : Int)) ” &&
  “ ((0 : Int) <= remaining) ” &&
  “ (remaining <= n) ” &&
  “ (src_2 = (src + (remaining * sizeof(UCHAR)))) ” &&
  “ (dest_2 = (dest + (remaining * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) <= n1) ” &&
  “ ((0 : Int) <= n2) ” &&
  “ ((0 : Int) <= src) ” &&
  “ ((src + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ ((0 : Int) <= dest) ” &&
  “ ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ (src <= dest) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2) ”
  &&  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining))))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining))))))

noncomputable def mm_copy_backward_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  mm_copy_backward_partial_solve_wit_1_pure (programVariables := programVariables) -> mm_copy_backward_partial_solve_wit_1_aux (programVariables := programVariables)

noncomputable def mm_copy_backward_partial_solve_wit_2_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) (retval : Int) ,
forall (PreH1 : (( SimpleC.stdlib.glibc.memmove_lib.mm_lookup  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining)))) ((src_2 + ((-1) * sizeof(UCHAR))))) = ((@Option.some Int) (retval)))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= 255)) (PreH4 : (remaining > (0 : Int))) (PreH5 : ((0 : Int) <= remaining)) (PreH6 : (remaining <= n)) (PreH7 : (src_2 = (src + (remaining * sizeof(UCHAR))))) (PreH8 : (dest_2 = (dest + (remaining * sizeof(UCHAR))))) (PreH9 : ((0 : Int) <= n1)) (PreH10 : ((0 : Int) <= n2)) (PreH11 : ((0 : Int) <= src)) (PreH12 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH13 : ((0 : Int) <= dest)) (PreH14 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH15 : (src <= dest)) (PreH16 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH17 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining))))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining))))))
  ** ((( &( "x" ) )) # UChar |-> (retval))
  ** ((( &( "remaining" ) )) # UInt64 |-> ((remaining - 1)))
  ** ((( &( "n" ) )) # UInt64 |-> (n))
  ** ((( &( "src" ) )) # Ptr |-> ((src_2 + ((-1) * sizeof(UCHAR)))))
  ** ((( &( "dest" ) )) # Ptr |-> ((dest_2 + ((-1) * sizeof(UCHAR)))))
|--
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_in  (dest_2 + ((-1) * sizeof(UCHAR))) b1 n1 b2 n2) ” &&
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src_2) (dest_2) ((n - remaining))))) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (((remaining - 1) + 1) * sizeof(UCHAR)))) ((dest + (((remaining - 1) + 1) * sizeof(UCHAR)))) ((n - ((remaining - 1) + 1))))))) ” &&
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src_2) (dest_2) ((n - remaining))))) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (((remaining - 1) + 1) * sizeof(UCHAR)))) ((dest + (((remaining - 1) + 1) * sizeof(UCHAR)))) ((n - ((remaining - 1) + 1))))))) ”
) ∨
(
forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) (retval : Int) ,
forall (PreH1 : (n <= 18446744073709551615)) (PreH2 : ((remaining - 1) <= 18446744073709551615)) (PreH3 : (n >= (0 : Int))) (PreH4 : ((remaining - 1) >= (0 : Int))) (PreH5 : (( SimpleC.stdlib.glibc.memmove_lib.mm_lookup  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining)))) ((src_2 + ((-1) * sizeof(UCHAR))))) = ((@Option.some Int) (retval)))) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval <= 255)) (PreH8 : (remaining > (0 : Int))) (PreH9 : ((0 : Int) <= remaining)) (PreH10 : (remaining <= n)) (PreH11 : (src_2 = (src + (remaining * sizeof(UCHAR))))) (PreH12 : (dest_2 = (dest + (remaining * sizeof(UCHAR))))) (PreH13 : ((0 : Int) <= n1)) (PreH14 : ((0 : Int) <= n2)) (PreH15 : ((0 : Int) <= src)) (PreH16 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH17 : ((0 : Int) <= dest)) (PreH18 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH19 : (src <= dest)) (PreH20 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH21 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining))))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining))))))
  ** ((( &( "x" ) )) # UChar |-> (retval))
  ** ((( &( "remaining" ) )) # UInt64 |-> ((remaining - 1)))
  ** ((( &( "n" ) )) # UInt64 |-> (n))
  ** ((( &( "src" ) )) # Ptr |-> ((src_2 + ((-1) * sizeof(UCHAR)))))
  ** ((( &( "dest" ) )) # Ptr |-> ((dest_2 + ((-1) * sizeof(UCHAR)))))
|--
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src_2) (dest_2) ((n - remaining))))) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (((remaining - 1) + 1) * sizeof(UCHAR)))) ((dest + (((remaining - 1) + 1) * sizeof(UCHAR)))) ((n - ((remaining - 1) + 1))))))) ” &&
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src_2) (dest_2) ((n - remaining))))) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (((remaining - 1) + 1) * sizeof(UCHAR)))) ((dest + (((remaining - 1) + 1) * sizeof(UCHAR)))) ((n - ((remaining - 1) + 1))))))) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_in  (dest_2 + ((-1) * sizeof(UCHAR))) b1 n1 b2 n2) ”
)

noncomputable def mm_copy_backward_partial_solve_wit_2_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) (retval : Int) ,
forall (PreH1 : (n <= 18446744073709551615)) (PreH2 : ((remaining - 1) <= 18446744073709551615)) (PreH3 : (n >= (0 : Int))) (PreH4 : ((remaining - 1) >= (0 : Int))) (PreH5 : (( SimpleC.stdlib.glibc.memmove_lib.mm_lookup  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining)))) ((src_2 + ((-1) * sizeof(UCHAR))))) = ((@Option.some Int) (retval)))) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval <= 255)) (PreH8 : (remaining > (0 : Int))) (PreH9 : ((0 : Int) <= remaining)) (PreH10 : (remaining <= n)) (PreH11 : (src_2 = (src + (remaining * sizeof(UCHAR))))) (PreH12 : (dest_2 = (dest + (remaining * sizeof(UCHAR))))) (PreH13 : ((0 : Int) <= n1)) (PreH14 : ((0 : Int) <= n2)) (PreH15 : ((0 : Int) <= src)) (PreH16 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH17 : ((0 : Int) <= dest)) (PreH18 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH19 : (src <= dest)) (PreH20 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH21 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining))))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining))))))
  ** ((( &( "x" ) )) # UChar |-> (retval))
  ** ((( &( "remaining" ) )) # UInt64 |-> ((remaining - 1)))
  ** ((( &( "n" ) )) # UInt64 |-> (n))
  ** ((( &( "src" ) )) # Ptr |-> ((src_2 + ((-1) * sizeof(UCHAR)))))
  ** ((( &( "dest" ) )) # Ptr |-> ((dest_2 + ((-1) * sizeof(UCHAR)))))
|--
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src_2) (dest_2) ((n - remaining))))) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (((remaining - 1) + 1) * sizeof(UCHAR)))) ((dest + (((remaining - 1) + 1) * sizeof(UCHAR)))) ((n - ((remaining - 1) + 1))))))) ”

noncomputable def mm_copy_backward_partial_solve_wit_2_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) (retval : Int) ,
forall (PreH1 : (n <= 18446744073709551615)) (PreH2 : ((remaining - 1) <= 18446744073709551615)) (PreH3 : (n >= (0 : Int))) (PreH4 : ((remaining - 1) >= (0 : Int))) (PreH5 : (( SimpleC.stdlib.glibc.memmove_lib.mm_lookup  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining)))) ((src_2 + ((-1) * sizeof(UCHAR))))) = ((@Option.some Int) (retval)))) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval <= 255)) (PreH8 : (remaining > (0 : Int))) (PreH9 : ((0 : Int) <= remaining)) (PreH10 : (remaining <= n)) (PreH11 : (src_2 = (src + (remaining * sizeof(UCHAR))))) (PreH12 : (dest_2 = (dest + (remaining * sizeof(UCHAR))))) (PreH13 : ((0 : Int) <= n1)) (PreH14 : ((0 : Int) <= n2)) (PreH15 : ((0 : Int) <= src)) (PreH16 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH17 : ((0 : Int) <= dest)) (PreH18 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH19 : (src <= dest)) (PreH20 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH21 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining))))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining))))))
  ** ((( &( "x" ) )) # UChar |-> (retval))
  ** ((( &( "remaining" ) )) # UInt64 |-> ((remaining - 1)))
  ** ((( &( "n" ) )) # UInt64 |-> (n))
  ** ((( &( "src" ) )) # Ptr |-> ((src_2 + ((-1) * sizeof(UCHAR)))))
  ** ((( &( "dest" ) )) # Ptr |-> ((dest_2 + ((-1) * sizeof(UCHAR)))))
|--
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src_2) (dest_2) ((n - remaining))))) = ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (((remaining - 1) + 1) * sizeof(UCHAR)))) ((dest + (((remaining - 1) + 1) * sizeof(UCHAR)))) ((n - ((remaining - 1) + 1))))))) ”

noncomputable def mm_copy_backward_partial_solve_wit_2_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) (retval : Int) ,
forall (PreH1 : (n <= 18446744073709551615)) (PreH2 : ((remaining - 1) <= 18446744073709551615)) (PreH3 : (n >= (0 : Int))) (PreH4 : ((remaining - 1) >= (0 : Int))) (PreH5 : (( SimpleC.stdlib.glibc.memmove_lib.mm_lookup  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining)))) ((src_2 + ((-1) * sizeof(UCHAR))))) = ((@Option.some Int) (retval)))) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval <= 255)) (PreH8 : (remaining > (0 : Int))) (PreH9 : ((0 : Int) <= remaining)) (PreH10 : (remaining <= n)) (PreH11 : (src_2 = (src + (remaining * sizeof(UCHAR))))) (PreH12 : (dest_2 = (dest + (remaining * sizeof(UCHAR))))) (PreH13 : ((0 : Int) <= n1)) (PreH14 : ((0 : Int) <= n2)) (PreH15 : ((0 : Int) <= src)) (PreH16 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH17 : ((0 : Int) <= dest)) (PreH18 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH19 : (src <= dest)) (PreH20 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH21 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining))))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining))))))
  ** ((( &( "x" ) )) # UChar |-> (retval))
  ** ((( &( "remaining" ) )) # UInt64 |-> ((remaining - 1)))
  ** ((( &( "n" ) )) # UInt64 |-> (n))
  ** ((( &( "src" ) )) # Ptr |-> ((src_2 + ((-1) * sizeof(UCHAR)))))
  ** ((( &( "dest" ) )) # Ptr |-> ((dest_2 + ((-1) * sizeof(UCHAR)))))
|--
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_in  (dest_2 + ((-1) * sizeof(UCHAR))) b1 n1 b2 n2) ”

noncomputable def mm_copy_backward_partial_solve_wit_2_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) (remaining : Int) (src_2 : Int) (dest_2 : Int) (retval : Int) ,
forall (PreH1 : (( SimpleC.stdlib.glibc.memmove_lib.mm_lookup  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining)))) ((src_2 + ((-1) * sizeof(UCHAR))))) = ((@Option.some Int) (retval)))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= 255)) (PreH4 : (remaining > (0 : Int))) (PreH5 : ((0 : Int) <= remaining)) (PreH6 : (remaining <= n)) (PreH7 : (src_2 = (src + (remaining * sizeof(UCHAR))))) (PreH8 : (dest_2 = (dest + (remaining * sizeof(UCHAR))))) (PreH9 : ((0 : Int) <= n1)) (PreH10 : ((0 : Int) <= n2)) (PreH11 : ((0 : Int) <= src)) (PreH12 : ((src + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH13 : ((0 : Int) <= dest)) (PreH14 : ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615)) (PreH15 : (src <= dest)) (PreH16 : ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2)) (PreH17 : ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2)) ,
  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining))))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining))))))
|--
  “ ((0 : Int) <= n1) ” &&
  “ ((0 : Int) <= n2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_in  (dest_2 + ((-1) * sizeof(UCHAR))) b1 n1 b2 n2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2) ” &&
  “ (( SimpleC.stdlib.glibc.memmove_lib.mm_lookup  (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining)))) ((src_2 + ((-1) * sizeof(UCHAR))))) = ((@Option.some Int) (retval))) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval <= 255) ” &&
  “ (remaining > (0 : Int)) ” &&
  “ ((0 : Int) <= remaining) ” &&
  “ (remaining <= n) ” &&
  “ (src_2 = (src + (remaining * sizeof(UCHAR)))) ” &&
  “ (dest_2 = (dest + (remaining * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) <= n1) ” &&
  “ ((0 : Int) <= n2) ” &&
  “ ((0 : Int) <= src) ” &&
  “ ((src + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ ((0 : Int) <= dest) ” &&
  “ ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ (src <= dest) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2) ”
  &&  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (((remaining - 1) + 1) * sizeof(UCHAR)))) ((dest + (((remaining - 1) + 1) * sizeof(UCHAR)))) ((n - ((remaining - 1) + 1)))))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) ((src + (((remaining - 1) + 1) * sizeof(UCHAR)))) ((dest + (((remaining - 1) + 1) * sizeof(UCHAR)))) ((n - ((remaining - 1) + 1)))))))

noncomputable def mm_copy_backward_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  mm_copy_backward_partial_solve_wit_2_pure (programVariables := programVariables) -> mm_copy_backward_partial_solve_wit_2_aux (programVariables := programVariables)

noncomputable def mm_copy_forward_default_entail_direction_spec [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) ,
  (“ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= n1) ” &&
  “ ((0 : Int) <= n2) ” &&
  “ ((0 : Int) <= src) ” &&
  “ ((src + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ ((0 : Int) <= dest) ” &&
  “ ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_contract_lib.mm_forward_ok  src dest n) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2) ”
  &&  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m))))
|--
  EX b1_2 : Int,
  EX n1_2 : Int,
  EX b2_2 : Int,
  EX n2_2 : Int,
  EX m_2 :  SimpleC.stdlib.glibc.memmove_model.mm_memory ,
  ((“ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= n1_2) ” &&
  “ ((0 : Int) <= n2_2) ” &&
  “ ((0 : Int) <= src) ” &&
  “ ((src + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ ((0 : Int) <= dest) ” &&
  “ ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ (dest <= src) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1_2 n1_2 b2_2 n2_2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m_2 src dest n b1_2 n1_2 b2_2 n2_2) ”
  &&  (ucharArray.mixed_full b1_2 n1_2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1_2) (n1_2) (m_2)))
  ** (ucharArray.mixed_full b2_2 n2_2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2_2) (n2_2) (m_2))))
  ||
  (“ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= n1_2) ” &&
  “ ((0 : Int) <= n2_2) ” &&
  “ ((0 : Int) <= src) ” &&
  “ ((src + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ ((0 : Int) <= dest) ” &&
  “ ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ ((src + (n * sizeof(UCHAR))) <= dest) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1_2 n1_2 b2_2 n2_2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m_2 src dest n b1_2 n1_2 b2_2 n2_2) ”
  &&  (ucharArray.mixed_full b1_2 n1_2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1_2) (n1_2) (m_2)))
  ** (ucharArray.mixed_full b2_2 n2_2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2_2) (n2_2) (m_2)))))
  **
  (  ((ucharArray.mixed_full b1_2 n1_2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1_2) (n1_2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m_2) (src) (dest) (n)))))
  ** (ucharArray.mixed_full b2_2 n2_2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2_2) (n2_2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m_2) (src) (dest) (n))))))
  -*
  ((ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (n)))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (n)))))))


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_mm_copy_forward_safety_wit_1 : mm_copy_forward_safety_wit_1 (programVariables := programVariables)
  proof_of_mm_copy_forward_safety_wit_2 : mm_copy_forward_safety_wit_2 (programVariables := programVariables)
  proof_of_mm_copy_forward_safety_wit_3 : mm_copy_forward_safety_wit_3 (programVariables := programVariables)
  proof_of_mm_copy_forward_safety_wit_4 : mm_copy_forward_safety_wit_4 (programVariables := programVariables)
  proof_of_mm_copy_forward_safety_wit_5 : mm_copy_forward_safety_wit_5 (programVariables := programVariables)
  proof_of_mm_copy_forward_safety_wit_6 : mm_copy_forward_safety_wit_6 (programVariables := programVariables)
  proof_of_mm_copy_forward_safety_wit_7 : mm_copy_forward_safety_wit_7 (programVariables := programVariables)
  proof_of_mm_copy_forward_safety_wit_8 : mm_copy_forward_safety_wit_8 (programVariables := programVariables)
  proof_of_mm_copy_forward_partial_solve_wit_1 : mm_copy_forward_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_mm_copy_forward_partial_solve_wit_2 : mm_copy_forward_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_mm_copy_forward_partial_solve_wit_3 : mm_copy_forward_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_mm_copy_forward_partial_solve_wit_4 : mm_copy_forward_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_mm_copy_backward_safety_wit_1 : mm_copy_backward_safety_wit_1 (programVariables := programVariables)
  proof_of_mm_copy_backward_safety_wit_2 : mm_copy_backward_safety_wit_2 (programVariables := programVariables)
  proof_of_mm_copy_backward_safety_wit_3 : mm_copy_backward_safety_wit_3 (programVariables := programVariables)
  proof_of_mm_copy_backward_safety_wit_4 : mm_copy_backward_safety_wit_4 (programVariables := programVariables)
  proof_of_mm_copy_backward_partial_solve_wit_1 : mm_copy_backward_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_mm_copy_backward_partial_solve_wit_2 : mm_copy_backward_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_mm_copy_forward_entail_wit_1_1 : mm_copy_forward_entail_wit_1_1 (programVariables := programVariables)
  proof_of_mm_copy_forward_entail_wit_1_2 : mm_copy_forward_entail_wit_1_2 (programVariables := programVariables)
  proof_of_mm_copy_forward_entail_wit_2_1 : mm_copy_forward_entail_wit_2_1 (programVariables := programVariables)
  proof_of_mm_copy_forward_entail_wit_2_2 : mm_copy_forward_entail_wit_2_2 (programVariables := programVariables)
  proof_of_mm_copy_forward_return_wit_1 : mm_copy_forward_return_wit_1 (programVariables := programVariables)
  proof_of_mm_copy_forward_return_wit_2 : mm_copy_forward_return_wit_2 (programVariables := programVariables)
  proof_of_mm_copy_forward_partial_solve_wit_1_pure : mm_copy_forward_partial_solve_wit_1_pure (programVariables := programVariables)
  proof_of_mm_copy_forward_partial_solve_wit_2_pure : mm_copy_forward_partial_solve_wit_2_pure (programVariables := programVariables)
  proof_of_mm_copy_forward_partial_solve_wit_3_pure : mm_copy_forward_partial_solve_wit_3_pure (programVariables := programVariables)
  proof_of_mm_copy_forward_partial_solve_wit_4_pure : mm_copy_forward_partial_solve_wit_4_pure (programVariables := programVariables)
  proof_of_mm_copy_backward_entail_wit_1 : mm_copy_backward_entail_wit_1 (programVariables := programVariables)
  proof_of_mm_copy_backward_entail_wit_2 : mm_copy_backward_entail_wit_2 (programVariables := programVariables)
  proof_of_mm_copy_backward_return_wit_1 : mm_copy_backward_return_wit_1 (programVariables := programVariables)
  proof_of_mm_copy_backward_partial_solve_wit_1_pure : mm_copy_backward_partial_solve_wit_1_pure (programVariables := programVariables)
  proof_of_mm_copy_backward_partial_solve_wit_2_pure : mm_copy_backward_partial_solve_wit_2_pure (programVariables := programVariables)
  proof_of_mm_copy_forward_default_entail_direction_spec : mm_copy_forward_default_entail_direction_spec (programVariables := programVariables)

end SimpleC.stdlib.glibc.memmove_loops_goal
