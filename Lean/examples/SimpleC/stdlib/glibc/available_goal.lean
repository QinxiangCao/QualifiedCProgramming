import SimpleC.SL.LeanPrinterPrelude
import SimpleC.stdlib.glibc.available_c_program
import SimpleC.stdlib.glibc.available_c_program_spec
import SimpleC.stdlib.glibc.available_h_program
import SimpleC.stdlib.glibc.two_way_dynamic_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.stdlib.glibc.available_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.stdlib.glibc.available_c_program
open SimpleC.stdlib.glibc.available_h_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.stdlib.glibc.available_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance available_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def available_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.available_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bytes : (List Int)) (total : Int) (known : Int) (h : Int) (h_l : Int) (j : Int) (n_l : Int) ,
forall (PreH1 : ((j + n_l) <= known)) (PreH2 : ((0 : Int) <= known)) (PreH3 : (known <= total)) (PreH4 : (total <= INT_MAX)) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j <= known)) (PreH7 : ((0 : Int) < n_l)) (PreH8 : (n_l <= INT_MAX)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  bytes)) ,
  ((( &( "h" ) )) # Ptr |-> (h))
  ** ((( &( "h_l" ) )) # Ptr |-> (h_l))
  ** ((( &( "j" ) )) # UInt64 |-> (j))
  ** ((( &( "n_l" ) )) # UInt64 |-> (n_l))
  ** ((h_l) # UInt64 |-> (known))
  ** (ucharArray.full h total bytes)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  h total)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def available_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.available_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bytes : (List Int)) (total : Int) (known : Int) (h : Int) (h_l : Int) (j : Int) (n_l : Int) ,
forall (PreH1 : ((j + n_l) > known)) (PreH2 : ((0 : Int) <= known)) (PreH3 : (known <= total)) (PreH4 : (total <= INT_MAX)) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j <= known)) (PreH7 : ((0 : Int) < n_l)) (PreH8 : (n_l <= INT_MAX)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  bytes)) ,
  ((( &( "h" ) )) # Ptr |-> (h))
  ** ((( &( "h_l" ) )) # Ptr |-> (h_l))
  ** ((( &( "j" ) )) # UInt64 |-> (j))
  ** ((( &( "n_l" ) )) # UInt64 |-> (n_l))
  ** ((h_l) # UInt64 |-> (known))
  ** (ucharArray.full h total bytes)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  h total)
|--
  “ (512 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 512) ”

noncomputable def available_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.available_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bytes : (List Int)) (total : Int) (known : Int) (h : Int) (h_l : Int) (j : Int) (n_l : Int) (retval : Int) ,
forall (PreH1 : ((j + n_l) > (known + retval))) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_probe_result  total known (n_l + 512) retval)) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval <= (n_l + 512))) (PreH5 : ((known + retval) <= total)) (PreH6 : ((retval < (n_l + 512)) -> ((known + retval) = total))) (PreH7 : ((j + n_l) > known)) (PreH8 : ((0 : Int) <= known)) (PreH9 : (known <= total)) (PreH10 : (total <= INT_MAX)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= known)) (PreH13 : ((0 : Int) < n_l)) (PreH14 : (n_l <= INT_MAX)) (PreH15 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  bytes)) ,
  (ucharArray.full h total bytes)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  h total)
  ** ((h_l) # UInt64 |-> ((known + retval)))
|--
  EX next : Int,
  “ (known <= next) ” &&
  “ (next <= total) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (next = total) ” &&
  “ (total < (j + n_l)) ”
  &&  ((h_l) # UInt64 |-> (next))
  ** (ucharArray.full h total bytes)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  h total)

noncomputable def available_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.available_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bytes : (List Int)) (total : Int) (known : Int) (h : Int) (h_l : Int) (j : Int) (n_l : Int) (retval : Int) ,
forall (PreH1 : ((j + n_l) <= (known + retval))) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_probe_result  total known (n_l + 512) retval)) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval <= (n_l + 512))) (PreH5 : ((known + retval) <= total)) (PreH6 : ((retval < (n_l + 512)) -> ((known + retval) = total))) (PreH7 : ((j + n_l) > known)) (PreH8 : ((0 : Int) <= known)) (PreH9 : (known <= total)) (PreH10 : (total <= INT_MAX)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= known)) (PreH13 : ((0 : Int) < n_l)) (PreH14 : (n_l <= INT_MAX)) (PreH15 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  bytes)) ,
  (ucharArray.full h total bytes)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  h total)
  ** ((h_l) # UInt64 |-> ((known + retval)))
|--
  EX next : Int,
  “ (known <= next) ” &&
  “ (next <= total) ” &&
  “ (1 = 1) ” &&
  “ ((j + n_l) <= next) ”
  &&  ((h_l) # UInt64 |-> (next))
  ** (ucharArray.full h total bytes)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  h total)

noncomputable def available_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.available_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bytes : (List Int)) (total : Int) (known : Int) (h : Int) (h_l : Int) (j : Int) (n_l : Int) ,
forall (PreH1 : ((j + n_l) <= known)) (PreH2 : ((0 : Int) <= known)) (PreH3 : (known <= total)) (PreH4 : (total <= INT_MAX)) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j <= known)) (PreH7 : ((0 : Int) < n_l)) (PreH8 : (n_l <= INT_MAX)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  bytes)) ,
  ((h_l) # UInt64 |-> (known))
  ** (ucharArray.full h total bytes)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  h total)
|--
  EX next : Int,
  “ (known <= next) ” &&
  “ (next <= total) ” &&
  “ (1 = 1) ” &&
  “ ((j + n_l) <= next) ”
  &&  ((h_l) # UInt64 |-> (next))
  ** (ucharArray.full h total bytes)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  h total)

noncomputable def available_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.available_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bytes : (List Int)) (total : Int) (known : Int) (h : Int) (h_l : Int) (j : Int) (n_l : Int) ,
forall (PreH1 : ((j + n_l) > known)) (PreH2 : ((0 : Int) <= known)) (PreH3 : (known <= total)) (PreH4 : (total <= INT_MAX)) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j <= known)) (PreH7 : ((0 : Int) < n_l)) (PreH8 : (n_l <= INT_MAX)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  bytes)) ,
  ((h_l) # UInt64 |-> (known))
  ** (ucharArray.full h total bytes)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  h total)
|--
  “ ((h + (known * sizeof(UCHAR))) = (h + known)) ” &&
  “ ((0 : Int) <= known) ” &&
  “ (known <= total) ” &&
  “ (total <= INT_MAX) ” &&
  “ ((0 : Int) <= (n_l + 512)) ” &&
  “ ((n_l + 512) <= 18446744073709551615) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  bytes) ” &&
  “ ((j + n_l) > known) ” &&
  “ ((0 : Int) <= known) ” &&
  “ (known <= total) ” &&
  “ (total <= INT_MAX) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= known) ” &&
  “ ((0 : Int) < n_l) ” &&
  “ (n_l <= INT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  bytes) ”
  &&  (ucharArray.full h total bytes)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  h total)
  ** ((h_l) # UInt64 |-> (known))


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_available_safety_wit_1 : available_safety_wit_1 (programVariables := programVariables)
  proof_of_available_safety_wit_2 : available_safety_wit_2 (programVariables := programVariables)
  proof_of_available_return_wit_1 : available_return_wit_1 (programVariables := programVariables)
  proof_of_available_return_wit_2 : available_return_wit_2 (programVariables := programVariables)
  proof_of_available_return_wit_3 : available_return_wit_3 (programVariables := programVariables)
  proof_of_available_partial_solve_wit_1 : available_partial_solve_wit_1 (programVariables := programVariables)

end SimpleC.stdlib.glibc.available_goal
