import SimpleC.SL.LeanPrinterPrelude
import SimpleC.stdlib.glibc.two_way_RL_c_program
import MonadLib.MonadErr.monadesafe_lib
import SimpleC.stdlib.glibc.two_way_rel_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.stdlib.glibc.two_way_RL_c_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.stdlib.glibc.two_way_RL_c_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.stdlib.glibc.two_way_RL_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance two_way_RL_c_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.two_way_long_needle.low_level_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_basic (CT_int Signed I32))], (CT_pointer (CT_basic CT_void))) :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL hay0 : (List Int),
ALL needle0 : (List Int),
ALL hn : Int,
ALL nn : Int,
ALL X : ((Option Int) -> (Unit -> Prop)),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_basic (CT_int Signed I32))], (CT_pointer (CT_basic CT_void)))
(fun ((haystack, (haystack_len, (needle, needle_len))) : Int × Int × Int × Int) =>
  (“ (haystack_len = hn) ” &&
  “ (needle_len = nn) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= INT_MAX) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_prog  (hay0) (needle0)) X) ”
  &&  (ucharArray.full haystack haystack_len hay0)
  ** (ucharArray.full needle needle_len needle0)))
(fun ((haystack, (haystack_len, (needle, needle_len))) : Int × Int × Int × Int) (retval : Int) =>
  (“ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@MonadLib.MonadErr.ret Unit (Option Int)) (( SimpleC.stdlib.glibc.two_way_rel_lib.uchar_ptr_option_repr  (haystack) (retval) (sizeof(UCHAR))))) X) ”
  &&  (ucharArray.full haystack haystack_len hay0)
  ** (ucharArray.full needle needle_len needle0))) F)

noncomputable def FnPtrSpec.two_way_long_needle.low_level_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "two_way_long_needle" ) ) (Specs.two_way_long_needle.low_level_spec (programVariables := programVariables))

noncomputable def Specs.two_way_long_needle.high_level_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_basic (CT_int Signed I32))], (CT_pointer (CT_basic CT_void))) :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL hay0 : (List Int),
ALL needle0 : (List Int),
ALL hn : Int,
ALL nn : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_basic (CT_int Signed I32))], (CT_pointer (CT_basic CT_void)))
(fun ((haystack, (haystack_len, (needle, needle_len))) : Int × Int × Int × Int) =>
  (“ (haystack_len = hn) ” &&
  “ (needle_len = nn) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= INT_MAX) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ”
  &&  (ucharArray.full haystack haystack_len hay0)
  ** (ucharArray.full needle needle_len needle0)))
(fun ((haystack, (haystack_len, (needle, needle_len))) : Int × Int × Int × Int) (retval : Int) =>
  (EX ret_2 : (Option Int),
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.match_post  hay0 needle0 ret_2) ” &&
  “ (( SimpleC.stdlib.glibc.two_way_rel_lib.uchar_ptr_option_repr  (haystack) (retval) (sizeof(UCHAR))) = ret_2) ”
  &&  (ucharArray.full haystack haystack_len hay0)
  ** (ucharArray.full needle needle_len needle0))) F)

noncomputable def FnPtrSpec.two_way_long_needle.high_level_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "two_way_long_needle" ) ) (Specs.two_way_long_needle.high_level_spec (programVariables := programVariables))

noncomputable def Specs.two_way_short_needle.low_level_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_basic (CT_int Signed I32))], (CT_pointer (CT_basic CT_void))) :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL hay0 : (List Int),
ALL needle0 : (List Int),
ALL hn : Int,
ALL nn : Int,
ALL X : ((Option Int) -> (Unit -> Prop)),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_basic (CT_int Signed I32))], (CT_pointer (CT_basic CT_void)))
(fun ((haystack, (haystack_len, (needle, needle_len))) : Int × Int × Int × Int) =>
  (“ (haystack_len = hn) ” &&
  “ (needle_len = nn) ” &&
  “ ((0 : Int) < needle_len) ” &&
  “ (needle_len <= 32) ” &&
  “ ((0 : Int) < haystack_len) ” &&
  “ (haystack_len <= INT_MAX) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_prog  (hay0) (needle0)) X) ”
  &&  (ucharArray.full haystack haystack_len hay0)
  ** (ucharArray.full needle needle_len needle0)))
(fun ((haystack, (haystack_len, (needle, needle_len))) : Int × Int × Int × Int) (retval : Int) =>
  (“ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@MonadLib.MonadErr.ret Unit (Option Int)) (( SimpleC.stdlib.glibc.two_way_rel_lib.uchar_ptr_option_repr  (haystack) (retval) (sizeof(UCHAR))))) X) ”
  &&  (ucharArray.full haystack haystack_len hay0)
  ** (ucharArray.full needle needle_len needle0))) F)

noncomputable def FnPtrSpec.two_way_short_needle.low_level_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "two_way_short_needle" ) ) (Specs.two_way_short_needle.low_level_spec (programVariables := programVariables))

noncomputable def Specs.two_way_short_needle.high_level_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_basic (CT_int Signed I32))], (CT_pointer (CT_basic CT_void))) :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL hay0 : (List Int),
ALL needle0 : (List Int),
ALL hn : Int,
ALL nn : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_basic (CT_int Signed I32))], (CT_pointer (CT_basic CT_void)))
(fun ((haystack, (haystack_len, (needle, needle_len))) : Int × Int × Int × Int) =>
  (“ (haystack_len = hn) ” &&
  “ (needle_len = nn) ” &&
  “ ((0 : Int) < needle_len) ” &&
  “ (needle_len <= 32) ” &&
  “ ((0 : Int) < haystack_len) ” &&
  “ (haystack_len <= INT_MAX) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ”
  &&  (ucharArray.full haystack haystack_len hay0)
  ** (ucharArray.full needle needle_len needle0)))
(fun ((haystack, (haystack_len, (needle, needle_len))) : Int × Int × Int × Int) (retval : Int) =>
  (EX ret_2 : (Option Int),
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.match_post  hay0 needle0 ret_2) ” &&
  “ (( SimpleC.stdlib.glibc.two_way_rel_lib.uchar_ptr_option_repr  (haystack) (retval) (sizeof(UCHAR))) = ret_2) ”
  &&  (ucharArray.full haystack haystack_len hay0)
  ** (ucharArray.full needle needle_len needle0))) F)

noncomputable def FnPtrSpec.two_way_short_needle.high_level_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "two_way_short_needle" ) ) (Specs.two_way_short_needle.high_level_spec (programVariables := programVariables))

noncomputable def Specs.critical_factorization.low_level_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL needle0 : (List Int),
ALL n0 : Int,
ALL X : ((Int × Int) -> (Unit -> Prop)),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic (CT_int Signed I32)))
(fun ((needle, (needle_len, period)) : Int × Int × Int) =>
  (“ ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_prog  (needle0)) X) ” &&
  “ (needle_len = n0) ” &&
  “ ((0 : Int) < needle_len) ” &&
  “ (needle_len <= INT_MAX) ”
  &&  (ucharArray.full needle needle_len needle0)
  ** ((period) # Int |->_)))
(fun ((needle, (needle_len, period)) : Int × Int × Int) (retval : Int) =>
  (EX mp : Int,
  “ ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.MonadErr.ret Unit (Int × Int)) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (retval) (mp)))) X) ” &&
  “ ((0 : Int) < mp) ” &&
  “ (mp <= needle_len) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < needle_len) ” &&
  “ ((mp + retval) <= needle_len) ”
  &&  (ucharArray.full needle needle_len needle0)
  ** ((period) # Int |-> (mp)))) F)

noncomputable def FnPtrSpec.critical_factorization.low_level_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "critical_factorization" ) ) (Specs.critical_factorization.low_level_spec (programVariables := programVariables))

noncomputable def Specs.critical_factorization.bind_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL B : Type,
ALL needle0 : (List Int),
ALL n0 : Int,
ALL X : ((B) -> (Unit -> Prop)),
ALL f : ((Int × Int) -> ( MonadLib.program  Unit (B))),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic (CT_int Signed I32)))
(fun ((needle, (needle_len, period)) : Int × Int × Int) =>
  (“ ((@MonadLib.safeExec Unit (B)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.program  Unit) _ (Int × Int) (B)) (( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_prog  (needle0))) (f)) X) ” &&
  “ (needle_len = n0) ” &&
  “ ((0 : Int) < needle_len) ” &&
  “ (needle_len <= INT_MAX) ”
  &&  (ucharArray.full needle needle_len needle0)
  ** ((period) # Int |->_)))
(fun ((needle, (needle_len, period)) : Int × Int × Int) (retval : Int) =>
  (EX mp : Int,
  “ ((@MonadLib.safeExec Unit (B)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (B))) (f) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (retval) (mp)))) X) ” &&
  “ ((0 : Int) < mp) ” &&
  “ (mp <= needle_len) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < needle_len) ” &&
  “ ((mp + retval) <= needle_len) ”
  &&  (ucharArray.full needle needle_len needle0)
  ** ((period) # Int |-> (mp)))) F)

noncomputable def FnPtrSpec.critical_factorization.bind_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "critical_factorization" ) ) (Specs.critical_factorization.bind_spec (programVariables := programVariables))

noncomputable def Specs.critical_factorization.long_needle_bind_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL C : Type,
ALL needle0 : (List Int),
ALL n0 : Int,
ALL X : ((C) -> (Unit -> Prop)),
ALL f : ((Int × Int) -> ( MonadLib.program  Unit (C))),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic (CT_int Signed I32)))
(fun ((needle, (needle_len, period)) : Int × Int × Int) =>
  (“ ((@MonadLib.safeExec Unit (C)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.program  Unit) _ (Int × Int) (C)) (( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_prog  (needle0))) (f)) X) ” &&
  “ (needle_len = n0) ” &&
  “ ((0 : Int) < needle_len) ” &&
  “ (needle_len <= INT_MAX) ”
  &&  (ucharArray.full needle needle_len needle0)
  ** ((period) # Int |->_)))
(fun ((needle, (needle_len, period)) : Int × Int × Int) (retval : Int) =>
  (EX mp : Int,
  “ ((@MonadLib.safeExec Unit (C)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (C))) (f) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (retval) (mp)))) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (retval) (mp))) ” &&
  “ ((0 : Int) < mp) ” &&
  “ (mp <= needle_len) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < needle_len) ” &&
  “ ((mp + retval) <= needle_len) ”
  &&  (ucharArray.full needle needle_len needle0)
  ** ((period) # Int |-> (mp)))) F)

noncomputable def FnPtrSpec.critical_factorization.long_needle_bind_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "critical_factorization" ) ) (Specs.critical_factorization.long_needle_bind_spec (programVariables := programVariables))

noncomputable def Specs.memcmp.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL base : Int,
ALL bytes : (List Int),
ALL len : Int,
ALL off1 : Int,
ALL off2 : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32)))
(fun ((s1, (s2, n)) : Int × Int × Int) =>
  (“ (s1 = (base + (off1 * sizeof(UCHAR)))) ” &&
  “ (s2 = (base + (off2 * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) <= off1) ” &&
  “ ((0 : Int) <= off2) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((off1 + n) <= len) ” &&
  “ ((off2 + n) <= len) ”
  &&  (ucharArray.full base len bytes)))
(fun ((s1, (s2, n)) : Int × Int × Int) (retval : Int) =>
  (“ ( SimpleC.stdlib.glibc.two_way_rel_lib.memcmp_result  bytes off1 off2 n retval) ” &&
  “ (INT_MIN <= retval) ” &&
  “ (retval <= INT_MAX) ”
  &&  (ucharArray.full base len bytes))) F)

noncomputable def FnPtrSpec.memcmp.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "memcmp" ) ) (Specs.memcmp.default (programVariables := programVariables))

end SimpleC.stdlib.glibc.two_way_RL_c_program_spec
