import SimpleC.SL.LeanPrinterPrelude
import SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program
import SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program_spec
import SimpleC.stdlib.glibc.available_h_program
import SimpleC.stdlib.glibc.two_way_dynamic_lib
import MonadLib.MonadErr.monadesafe_lib
import SimpleC.stdlib.glibc.two_way_rel_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.stdlib.glibc.two_way_dynamic_RL_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program
open SimpleC.stdlib.glibc.available_h_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance two_way_dynamic_RL_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def critical_factorization_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_prog  (needle0)) X)) (PreH2 : (needle_len = n0)) (PreH3 : ((0 : Int) < needle_len)) (PreH4 : (needle_len <= INT_MAX)) ,
  ((( &( "b" ) )) # UChar |->_)
  ** ((( &( "a" ) )) # UChar |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "k" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "max_suffix_rev" ) )) # Int |->_)
  ** ((( &( "max_suffix" ) )) # Int |->_)
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "period" ) )) # Ptr |-> (period))
  ** (ucharArray.full needle needle_len needle0)
  ** ((period) # Int |->_)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def critical_factorization_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_prog  (needle0)) X)) (PreH2 : (needle_len = n0)) (PreH3 : ((0 : Int) < needle_len)) (PreH4 : (needle_len <= INT_MAX)) ,
  ((( &( "b" ) )) # UChar |->_)
  ** ((( &( "a" ) )) # UChar |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "k" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "max_suffix_rev" ) )) # Int |->_)
  ** ((( &( "max_suffix" ) )) # Int |->_)
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "period" ) )) # Ptr |-> (period))
  ** (ucharArray.full needle needle_len needle0)
  ** ((period) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def critical_factorization_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_prog  (needle0)) X)) (PreH2 : (needle_len = n0)) (PreH3 : ((0 : Int) < needle_len)) (PreH4 : (needle_len <= INT_MAX)) ,
  ((( &( "b" ) )) # UChar |->_)
  ** ((( &( "a" ) )) # UChar |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "k" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "max_suffix_rev" ) )) # Int |->_)
  ** ((( &( "max_suffix" ) )) # Int |-> ((-1)))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "period" ) )) # Ptr |-> (period))
  ** (ucharArray.full needle needle_len needle0)
  ** ((period) # Int |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def critical_factorization_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_prog  (needle0)) X)) (PreH2 : (needle_len = n0)) (PreH3 : ((0 : Int) < needle_len)) (PreH4 : (needle_len <= INT_MAX)) ,
  ((( &( "b" ) )) # UChar |->_)
  ** ((( &( "a" ) )) # UChar |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "k" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "max_suffix_rev" ) )) # Int |->_)
  ** ((( &( "max_suffix" ) )) # Int |-> ((-1)))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "period" ) )) # Ptr |-> (period))
  ** (ucharArray.full needle needle_len needle0)
  ** ((period) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def critical_factorization_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) (p : Int) (k : Int) (j : Int) (max_suffix : Int) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.first_loop_bind  (needle0) (max_suffix) (j) (k) (p)) X)) (PreH2 : (needle_len = n0)) (PreH3 : ((0 : Int) < needle_len)) (PreH4 : (needle_len <= INT_MAX)) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j <= needle_len)) (PreH7 : ((0 : Int) < p)) (PreH8 : (p <= needle_len)) (PreH9 : ((0 : Int) < k)) (PreH10 : (k <= p)) (PreH11 : ((0 : Int) <= (max_suffix + 1))) (PreH12 : ((max_suffix + 1) <= j)) (PreH13 : (((p + max_suffix) + 1) <= needle_len)) (PreH14 : ((j + k) <= needle_len)) (PreH15 : ((0 : Int) <= (max_suffix + k))) (PreH16 : ((max_suffix + k) < needle_len)) ,
  ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "max_suffix" ) )) # Int |-> (max_suffix))
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "period" ) )) # Ptr |-> (period))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "a" ) )) # UChar |->_)
  ** ((( &( "b" ) )) # UChar |->_)
  ** ((period) # Int |->_)
  ** ((( &( "max_suffix_rev" ) )) # Int |->_)
  ** (ucharArray.full needle needle_len needle0)
|--
  “ ((j + k) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + k)) ”

noncomputable def critical_factorization_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) (p : Int) (k : Int) (j : Int) (max_suffix : Int) ,
forall (PreH1 : ((j + k) < needle_len)) (PreH2 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.first_loop_bind  (needle0) (max_suffix) (j) (k) (p)) X)) (PreH3 : (needle_len = n0)) (PreH4 : ((0 : Int) < needle_len)) (PreH5 : (needle_len <= INT_MAX)) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= needle_len)) (PreH8 : ((0 : Int) < p)) (PreH9 : (p <= needle_len)) (PreH10 : ((0 : Int) < k)) (PreH11 : (k <= p)) (PreH12 : ((0 : Int) <= (max_suffix + 1))) (PreH13 : ((max_suffix + 1) <= j)) (PreH14 : (((p + max_suffix) + 1) <= needle_len)) (PreH15 : ((j + k) <= needle_len)) (PreH16 : ((0 : Int) <= (max_suffix + k))) (PreH17 : ((max_suffix + k) < needle_len)) ,
  ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "max_suffix" ) )) # Int |-> (max_suffix))
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "period" ) )) # Ptr |-> (period))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "a" ) )) # UChar |->_)
  ** ((( &( "b" ) )) # UChar |->_)
  ** ((period) # Int |->_)
  ** ((( &( "max_suffix_rev" ) )) # Int |->_)
  ** (ucharArray.full needle needle_len needle0)
|--
  “ ((j + k) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + k)) ”

noncomputable def critical_factorization_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) (p : Int) (k : Int) (j : Int) (max_suffix : Int) ,
forall (PreH1 : ((j + k) < needle_len)) (PreH2 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.first_loop_bind  (needle0) (max_suffix) (j) (k) (p)) X)) (PreH3 : (needle_len = n0)) (PreH4 : ((0 : Int) < needle_len)) (PreH5 : (needle_len <= INT_MAX)) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= needle_len)) (PreH8 : ((0 : Int) < p)) (PreH9 : (p <= needle_len)) (PreH10 : ((0 : Int) < k)) (PreH11 : (k <= p)) (PreH12 : ((0 : Int) <= (max_suffix + 1))) (PreH13 : ((max_suffix + 1) <= j)) (PreH14 : (((p + max_suffix) + 1) <= needle_len)) (PreH15 : ((j + k) <= needle_len)) (PreH16 : ((0 : Int) <= (max_suffix + k))) (PreH17 : ((max_suffix + k) < needle_len)) ,
  (ucharArray.full needle needle_len needle0)
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "max_suffix" ) )) # Int |-> (max_suffix))
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "period" ) )) # Ptr |-> (period))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "a" ) )) # UChar |-> ((Znth (j + k) needle0 (0 : Int))))
  ** ((( &( "b" ) )) # UChar |->_)
  ** ((period) # Int |->_)
  ** ((( &( "max_suffix_rev" ) )) # Int |->_)
|--
  “ ((max_suffix + k) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (max_suffix + k)) ”

noncomputable def critical_factorization_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) (p : Int) (k : Int) (j : Int) (max_suffix : Int) ,
forall (PreH1 : ((Znth (j + k) needle0 (0 : Int)) < (Znth (max_suffix + k) needle0 (0 : Int)))) (PreH2 : ((j + k) < needle_len)) (PreH3 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.first_loop_bind  (needle0) (max_suffix) (j) (k) (p)) X)) (PreH4 : (needle_len = n0)) (PreH5 : ((0 : Int) < needle_len)) (PreH6 : (needle_len <= INT_MAX)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= needle_len)) (PreH9 : ((0 : Int) < p)) (PreH10 : (p <= needle_len)) (PreH11 : ((0 : Int) < k)) (PreH12 : (k <= p)) (PreH13 : ((0 : Int) <= (max_suffix + 1))) (PreH14 : ((max_suffix + 1) <= j)) (PreH15 : (((p + max_suffix) + 1) <= needle_len)) (PreH16 : ((j + k) <= needle_len)) (PreH17 : ((0 : Int) <= (max_suffix + k))) (PreH18 : ((max_suffix + k) < needle_len)) ,
  (ucharArray.full needle needle_len needle0)
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "max_suffix" ) )) # Int |-> (max_suffix))
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "period" ) )) # Ptr |-> (period))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "a" ) )) # UChar |-> ((Znth (j + k) needle0 (0 : Int))))
  ** ((( &( "b" ) )) # UChar |-> ((Znth (max_suffix + k) needle0 (0 : Int))))
  ** ((period) # Int |->_)
  ** ((( &( "max_suffix_rev" ) )) # Int |->_)
|--
  “ ((j + k) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + k)) ”

noncomputable def critical_factorization_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) (p : Int) (k : Int) (j : Int) (max_suffix : Int) ,
forall (PreH1 : ((Znth (j + k) needle0 (0 : Int)) < (Znth (max_suffix + k) needle0 (0 : Int)))) (PreH2 : ((j + k) < needle_len)) (PreH3 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.first_loop_bind  (needle0) (max_suffix) (j) (k) (p)) X)) (PreH4 : (needle_len = n0)) (PreH5 : ((0 : Int) < needle_len)) (PreH6 : (needle_len <= INT_MAX)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= needle_len)) (PreH9 : ((0 : Int) < p)) (PreH10 : (p <= needle_len)) (PreH11 : ((0 : Int) < k)) (PreH12 : (k <= p)) (PreH13 : ((0 : Int) <= (max_suffix + 1))) (PreH14 : ((max_suffix + 1) <= j)) (PreH15 : (((p + max_suffix) + 1) <= needle_len)) (PreH16 : ((j + k) <= needle_len)) (PreH17 : ((0 : Int) <= (max_suffix + k))) (PreH18 : ((max_suffix + k) < needle_len)) ,
  (ucharArray.full needle needle_len needle0)
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "j" ) )) # Int |-> ((j + k)))
  ** ((( &( "max_suffix" ) )) # Int |-> (max_suffix))
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "period" ) )) # Ptr |-> (period))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "a" ) )) # UChar |-> ((Znth (j + k) needle0 (0 : Int))))
  ** ((( &( "b" ) )) # UChar |-> ((Znth (max_suffix + k) needle0 (0 : Int))))
  ** ((period) # Int |->_)
  ** ((( &( "max_suffix_rev" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def critical_factorization_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) (p : Int) (k : Int) (j : Int) (max_suffix : Int) ,
forall (PreH1 : ((Znth (j + k) needle0 (0 : Int)) < (Znth (max_suffix + k) needle0 (0 : Int)))) (PreH2 : ((j + k) < needle_len)) (PreH3 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.first_loop_bind  (needle0) (max_suffix) (j) (k) (p)) X)) (PreH4 : (needle_len = n0)) (PreH5 : ((0 : Int) < needle_len)) (PreH6 : (needle_len <= INT_MAX)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= needle_len)) (PreH9 : ((0 : Int) < p)) (PreH10 : (p <= needle_len)) (PreH11 : ((0 : Int) < k)) (PreH12 : (k <= p)) (PreH13 : ((0 : Int) <= (max_suffix + 1))) (PreH14 : ((max_suffix + 1) <= j)) (PreH15 : (((p + max_suffix) + 1) <= needle_len)) (PreH16 : ((j + k) <= needle_len)) (PreH17 : ((0 : Int) <= (max_suffix + k))) (PreH18 : ((max_suffix + k) < needle_len)) ,
  (ucharArray.full needle needle_len needle0)
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "k" ) )) # Int |-> (1))
  ** ((( &( "j" ) )) # Int |-> ((j + k)))
  ** ((( &( "max_suffix" ) )) # Int |-> (max_suffix))
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "period" ) )) # Ptr |-> (period))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "a" ) )) # UChar |-> ((Znth (j + k) needle0 (0 : Int))))
  ** ((( &( "b" ) )) # UChar |-> ((Znth (max_suffix + k) needle0 (0 : Int))))
  ** ((period) # Int |->_)
  ** ((( &( "max_suffix_rev" ) )) # Int |->_)
|--
  “ (((j + k) - max_suffix) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((j + k) - max_suffix)) ”

noncomputable def critical_factorization_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) (p : Int) (k : Int) (j : Int) (max_suffix : Int) ,
forall (PreH1 : (k ≠ p)) (PreH2 : ((Znth (j + k) needle0 (0 : Int)) = (Znth (max_suffix + k) needle0 (0 : Int)))) (PreH3 : ((Znth (j + k) needle0 (0 : Int)) >= (Znth (max_suffix + k) needle0 (0 : Int)))) (PreH4 : ((j + k) < needle_len)) (PreH5 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.first_loop_bind  (needle0) (max_suffix) (j) (k) (p)) X)) (PreH6 : (needle_len = n0)) (PreH7 : ((0 : Int) < needle_len)) (PreH8 : (needle_len <= INT_MAX)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= needle_len)) (PreH11 : ((0 : Int) < p)) (PreH12 : (p <= needle_len)) (PreH13 : ((0 : Int) < k)) (PreH14 : (k <= p)) (PreH15 : ((0 : Int) <= (max_suffix + 1))) (PreH16 : ((max_suffix + 1) <= j)) (PreH17 : (((p + max_suffix) + 1) <= needle_len)) (PreH18 : ((j + k) <= needle_len)) (PreH19 : ((0 : Int) <= (max_suffix + k))) (PreH20 : ((max_suffix + k) < needle_len)) ,
  (ucharArray.full needle needle_len needle0)
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "max_suffix" ) )) # Int |-> (max_suffix))
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "period" ) )) # Ptr |-> (period))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "a" ) )) # UChar |-> ((Znth (j + k) needle0 (0 : Int))))
  ** ((( &( "b" ) )) # UChar |-> ((Znth (max_suffix + k) needle0 (0 : Int))))
  ** ((period) # Int |->_)
  ** ((( &( "max_suffix_rev" ) )) # Int |->_)
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def critical_factorization_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) (p : Int) (k : Int) (j : Int) (max_suffix : Int) ,
forall (PreH1 : (k ≠ p)) (PreH2 : ((Znth (j + k) needle0 (0 : Int)) = (Znth (max_suffix + k) needle0 (0 : Int)))) (PreH3 : ((Znth (j + k) needle0 (0 : Int)) >= (Znth (max_suffix + k) needle0 (0 : Int)))) (PreH4 : ((j + k) < needle_len)) (PreH5 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.first_loop_bind  (needle0) (max_suffix) (j) (k) (p)) X)) (PreH6 : (needle_len = n0)) (PreH7 : ((0 : Int) < needle_len)) (PreH8 : (needle_len <= INT_MAX)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= needle_len)) (PreH11 : ((0 : Int) < p)) (PreH12 : (p <= needle_len)) (PreH13 : ((0 : Int) < k)) (PreH14 : (k <= p)) (PreH15 : ((0 : Int) <= (max_suffix + 1))) (PreH16 : ((max_suffix + 1) <= j)) (PreH17 : (((p + max_suffix) + 1) <= needle_len)) (PreH18 : ((j + k) <= needle_len)) (PreH19 : ((0 : Int) <= (max_suffix + k))) (PreH20 : ((max_suffix + k) < needle_len)) ,
  (ucharArray.full needle needle_len needle0)
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "max_suffix" ) )) # Int |-> (max_suffix))
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "period" ) )) # Ptr |-> (period))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "a" ) )) # UChar |-> ((Znth (j + k) needle0 (0 : Int))))
  ** ((( &( "b" ) )) # UChar |-> ((Znth (max_suffix + k) needle0 (0 : Int))))
  ** ((period) # Int |->_)
  ** ((( &( "max_suffix_rev" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def critical_factorization_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) (p : Int) (k : Int) (j : Int) (max_suffix : Int) ,
forall (PreH1 : (k = p)) (PreH2 : ((Znth (j + k) needle0 (0 : Int)) = (Znth (max_suffix + k) needle0 (0 : Int)))) (PreH3 : ((Znth (j + k) needle0 (0 : Int)) >= (Znth (max_suffix + k) needle0 (0 : Int)))) (PreH4 : ((j + k) < needle_len)) (PreH5 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.first_loop_bind  (needle0) (max_suffix) (j) (k) (p)) X)) (PreH6 : (needle_len = n0)) (PreH7 : ((0 : Int) < needle_len)) (PreH8 : (needle_len <= INT_MAX)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= needle_len)) (PreH11 : ((0 : Int) < p)) (PreH12 : (p <= needle_len)) (PreH13 : ((0 : Int) < k)) (PreH14 : (k <= p)) (PreH15 : ((0 : Int) <= (max_suffix + 1))) (PreH16 : ((max_suffix + 1) <= j)) (PreH17 : (((p + max_suffix) + 1) <= needle_len)) (PreH18 : ((j + k) <= needle_len)) (PreH19 : ((0 : Int) <= (max_suffix + k))) (PreH20 : ((max_suffix + k) < needle_len)) ,
  (ucharArray.full needle needle_len needle0)
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "max_suffix" ) )) # Int |-> (max_suffix))
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "period" ) )) # Ptr |-> (period))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "a" ) )) # UChar |-> ((Znth (j + k) needle0 (0 : Int))))
  ** ((( &( "b" ) )) # UChar |-> ((Znth (max_suffix + k) needle0 (0 : Int))))
  ** ((period) # Int |->_)
  ** ((( &( "max_suffix_rev" ) )) # Int |->_)
|--
  “ ((j + p) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + p)) ”

noncomputable def critical_factorization_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) (p : Int) (k : Int) (j : Int) (max_suffix : Int) ,
forall (PreH1 : (k = p)) (PreH2 : ((Znth (j + k) needle0 (0 : Int)) = (Znth (max_suffix + k) needle0 (0 : Int)))) (PreH3 : ((Znth (j + k) needle0 (0 : Int)) >= (Znth (max_suffix + k) needle0 (0 : Int)))) (PreH4 : ((j + k) < needle_len)) (PreH5 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.first_loop_bind  (needle0) (max_suffix) (j) (k) (p)) X)) (PreH6 : (needle_len = n0)) (PreH7 : ((0 : Int) < needle_len)) (PreH8 : (needle_len <= INT_MAX)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= needle_len)) (PreH11 : ((0 : Int) < p)) (PreH12 : (p <= needle_len)) (PreH13 : ((0 : Int) < k)) (PreH14 : (k <= p)) (PreH15 : ((0 : Int) <= (max_suffix + 1))) (PreH16 : ((max_suffix + 1) <= j)) (PreH17 : (((p + max_suffix) + 1) <= needle_len)) (PreH18 : ((j + k) <= needle_len)) (PreH19 : ((0 : Int) <= (max_suffix + k))) (PreH20 : ((max_suffix + k) < needle_len)) ,
  (ucharArray.full needle needle_len needle0)
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "j" ) )) # Int |-> ((j + p)))
  ** ((( &( "max_suffix" ) )) # Int |-> (max_suffix))
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "period" ) )) # Ptr |-> (period))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "a" ) )) # UChar |-> ((Znth (j + k) needle0 (0 : Int))))
  ** ((( &( "b" ) )) # UChar |-> ((Znth (max_suffix + k) needle0 (0 : Int))))
  ** ((period) # Int |->_)
  ** ((( &( "max_suffix_rev" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def critical_factorization_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) (p : Int) (k : Int) (j : Int) (max_suffix : Int) ,
forall (PreH1 : ((Znth (j + k) needle0 (0 : Int)) ≠ (Znth (max_suffix + k) needle0 (0 : Int)))) (PreH2 : ((Znth (j + k) needle0 (0 : Int)) >= (Znth (max_suffix + k) needle0 (0 : Int)))) (PreH3 : ((j + k) < needle_len)) (PreH4 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.first_loop_bind  (needle0) (max_suffix) (j) (k) (p)) X)) (PreH5 : (needle_len = n0)) (PreH6 : ((0 : Int) < needle_len)) (PreH7 : (needle_len <= INT_MAX)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= needle_len)) (PreH10 : ((0 : Int) < p)) (PreH11 : (p <= needle_len)) (PreH12 : ((0 : Int) < k)) (PreH13 : (k <= p)) (PreH14 : ((0 : Int) <= (max_suffix + 1))) (PreH15 : ((max_suffix + 1) <= j)) (PreH16 : (((p + max_suffix) + 1) <= needle_len)) (PreH17 : ((j + k) <= needle_len)) (PreH18 : ((0 : Int) <= (max_suffix + k))) (PreH19 : ((max_suffix + k) < needle_len)) ,
  (ucharArray.full needle needle_len needle0)
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "max_suffix" ) )) # Int |-> (j))
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "period" ) )) # Ptr |-> (period))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "a" ) )) # UChar |-> ((Znth (j + k) needle0 (0 : Int))))
  ** ((( &( "b" ) )) # UChar |-> ((Znth (max_suffix + k) needle0 (0 : Int))))
  ** ((period) # Int |->_)
  ** ((( &( "max_suffix_rev" ) )) # Int |->_)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def critical_factorization_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) (p : Int) (k : Int) (j : Int) (max_suffix : Int) ,
forall (PreH1 : ((Znth (j + k) needle0 (0 : Int)) ≠ (Znth (max_suffix + k) needle0 (0 : Int)))) (PreH2 : ((Znth (j + k) needle0 (0 : Int)) >= (Znth (max_suffix + k) needle0 (0 : Int)))) (PreH3 : ((j + k) < needle_len)) (PreH4 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.first_loop_bind  (needle0) (max_suffix) (j) (k) (p)) X)) (PreH5 : (needle_len = n0)) (PreH6 : ((0 : Int) < needle_len)) (PreH7 : (needle_len <= INT_MAX)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= needle_len)) (PreH10 : ((0 : Int) < p)) (PreH11 : (p <= needle_len)) (PreH12 : ((0 : Int) < k)) (PreH13 : (k <= p)) (PreH14 : ((0 : Int) <= (max_suffix + 1))) (PreH15 : ((max_suffix + 1) <= j)) (PreH16 : (((p + max_suffix) + 1) <= needle_len)) (PreH17 : ((j + k) <= needle_len)) (PreH18 : ((0 : Int) <= (max_suffix + k))) (PreH19 : ((max_suffix + k) < needle_len)) ,
  (ucharArray.full needle needle_len needle0)
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "max_suffix" ) )) # Int |-> (j))
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "period" ) )) # Ptr |-> (period))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "a" ) )) # UChar |-> ((Znth (j + k) needle0 (0 : Int))))
  ** ((( &( "b" ) )) # UChar |-> ((Znth (max_suffix + k) needle0 (0 : Int))))
  ** ((period) # Int |->_)
  ** ((( &( "max_suffix_rev" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def critical_factorization_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) (p : Int) (k : Int) (j : Int) (max_suffix : Int) ,
forall (PreH1 : ((Znth (j + k) needle0 (0 : Int)) ≠ (Znth (max_suffix + k) needle0 (0 : Int)))) (PreH2 : ((Znth (j + k) needle0 (0 : Int)) >= (Znth (max_suffix + k) needle0 (0 : Int)))) (PreH3 : ((j + k) < needle_len)) (PreH4 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.first_loop_bind  (needle0) (max_suffix) (j) (k) (p)) X)) (PreH5 : (needle_len = n0)) (PreH6 : ((0 : Int) < needle_len)) (PreH7 : (needle_len <= INT_MAX)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= needle_len)) (PreH10 : ((0 : Int) < p)) (PreH11 : (p <= needle_len)) (PreH12 : ((0 : Int) < k)) (PreH13 : (k <= p)) (PreH14 : ((0 : Int) <= (max_suffix + 1))) (PreH15 : ((max_suffix + 1) <= j)) (PreH16 : (((p + max_suffix) + 1) <= needle_len)) (PreH17 : ((j + k) <= needle_len)) (PreH18 : ((0 : Int) <= (max_suffix + k))) (PreH19 : ((max_suffix + k) < needle_len)) ,
  (ucharArray.full needle needle_len needle0)
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "j" ) )) # Int |-> ((j + 1)))
  ** ((( &( "max_suffix" ) )) # Int |-> (j))
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "period" ) )) # Ptr |-> (period))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "a" ) )) # UChar |-> ((Znth (j + k) needle0 (0 : Int))))
  ** ((( &( "b" ) )) # UChar |-> ((Znth (max_suffix + k) needle0 (0 : Int))))
  ** ((period) # Int |->_)
  ** ((( &( "max_suffix_rev" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def critical_factorization_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) (p : Int) (k : Int) (j : Int) (max_suffix : Int) ,
forall (PreH1 : ((j + k) >= needle_len)) (PreH2 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.first_loop_bind  (needle0) (max_suffix) (j) (k) (p)) X)) (PreH3 : (needle_len = n0)) (PreH4 : ((0 : Int) < needle_len)) (PreH5 : (needle_len <= INT_MAX)) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= needle_len)) (PreH8 : ((0 : Int) < p)) (PreH9 : (p <= needle_len)) (PreH10 : ((0 : Int) < k)) (PreH11 : (k <= p)) (PreH12 : ((0 : Int) <= (max_suffix + 1))) (PreH13 : ((max_suffix + 1) <= j)) (PreH14 : (((p + max_suffix) + 1) <= needle_len)) (PreH15 : ((j + k) <= needle_len)) (PreH16 : ((0 : Int) <= (max_suffix + k))) (PreH17 : ((max_suffix + k) < needle_len)) ,
  ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "max_suffix" ) )) # Int |-> (max_suffix))
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "period" ) )) # Ptr |-> (period))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "a" ) )) # UChar |->_)
  ** ((( &( "b" ) )) # UChar |->_)
  ** ((period) # Int |-> (p))
  ** ((( &( "max_suffix_rev" ) )) # Int |->_)
  ** (ucharArray.full needle needle_len needle0)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def critical_factorization_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) (p : Int) (k : Int) (j : Int) (max_suffix : Int) ,
forall (PreH1 : ((j + k) >= needle_len)) (PreH2 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.first_loop_bind  (needle0) (max_suffix) (j) (k) (p)) X)) (PreH3 : (needle_len = n0)) (PreH4 : ((0 : Int) < needle_len)) (PreH5 : (needle_len <= INT_MAX)) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= needle_len)) (PreH8 : ((0 : Int) < p)) (PreH9 : (p <= needle_len)) (PreH10 : ((0 : Int) < k)) (PreH11 : (k <= p)) (PreH12 : ((0 : Int) <= (max_suffix + 1))) (PreH13 : ((max_suffix + 1) <= j)) (PreH14 : (((p + max_suffix) + 1) <= needle_len)) (PreH15 : ((j + k) <= needle_len)) (PreH16 : ((0 : Int) <= (max_suffix + k))) (PreH17 : ((max_suffix + k) < needle_len)) ,
  ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "max_suffix" ) )) # Int |-> (max_suffix))
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "period" ) )) # Ptr |-> (period))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "a" ) )) # UChar |->_)
  ** ((( &( "b" ) )) # UChar |->_)
  ** ((period) # Int |-> (p))
  ** ((( &( "max_suffix_rev" ) )) # Int |->_)
  ** (ucharArray.full needle needle_len needle0)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def critical_factorization_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) (p : Int) (k : Int) (j : Int) (max_suffix : Int) ,
forall (PreH1 : ((j + k) >= needle_len)) (PreH2 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.first_loop_bind  (needle0) (max_suffix) (j) (k) (p)) X)) (PreH3 : (needle_len = n0)) (PreH4 : ((0 : Int) < needle_len)) (PreH5 : (needle_len <= INT_MAX)) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= needle_len)) (PreH8 : ((0 : Int) < p)) (PreH9 : (p <= needle_len)) (PreH10 : ((0 : Int) < k)) (PreH11 : (k <= p)) (PreH12 : ((0 : Int) <= (max_suffix + 1))) (PreH13 : ((max_suffix + 1) <= j)) (PreH14 : (((p + max_suffix) + 1) <= needle_len)) (PreH15 : ((j + k) <= needle_len)) (PreH16 : ((0 : Int) <= (max_suffix + k))) (PreH17 : ((max_suffix + k) < needle_len)) ,
  ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "max_suffix" ) )) # Int |-> (max_suffix))
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "period" ) )) # Ptr |-> (period))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "a" ) )) # UChar |->_)
  ** ((( &( "b" ) )) # UChar |->_)
  ** ((period) # Int |-> (p))
  ** ((( &( "max_suffix_rev" ) )) # Int |-> ((-1)))
  ** (ucharArray.full needle needle_len needle0)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def critical_factorization_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) (p : Int) (k : Int) (j : Int) (max_suffix : Int) ,
forall (PreH1 : ((j + k) >= needle_len)) (PreH2 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.first_loop_bind  (needle0) (max_suffix) (j) (k) (p)) X)) (PreH3 : (needle_len = n0)) (PreH4 : ((0 : Int) < needle_len)) (PreH5 : (needle_len <= INT_MAX)) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= needle_len)) (PreH8 : ((0 : Int) < p)) (PreH9 : (p <= needle_len)) (PreH10 : ((0 : Int) < k)) (PreH11 : (k <= p)) (PreH12 : ((0 : Int) <= (max_suffix + 1))) (PreH13 : ((max_suffix + 1) <= j)) (PreH14 : (((p + max_suffix) + 1) <= needle_len)) (PreH15 : ((j + k) <= needle_len)) (PreH16 : ((0 : Int) <= (max_suffix + k))) (PreH17 : ((max_suffix + k) < needle_len)) ,
  ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "j" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "max_suffix" ) )) # Int |-> (max_suffix))
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "period" ) )) # Ptr |-> (period))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "a" ) )) # UChar |->_)
  ** ((( &( "b" ) )) # UChar |->_)
  ** ((period) # Int |-> (p))
  ** ((( &( "max_suffix_rev" ) )) # Int |-> ((-1)))
  ** (ucharArray.full needle needle_len needle0)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def critical_factorization_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) (mp : Int) (max_suffix : Int) (p : Int) (k : Int) (j : Int) (max_suffix_rev : Int) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X)) (PreH2 : (needle_len = n0)) (PreH3 : ((0 : Int) < needle_len)) (PreH4 : (needle_len <= INT_MAX)) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j <= needle_len)) (PreH7 : ((0 : Int) < p)) (PreH8 : (p <= needle_len)) (PreH9 : ((0 : Int) < k)) (PreH10 : (k <= p)) (PreH11 : ((0 : Int) < mp)) (PreH12 : (mp <= needle_len)) (PreH13 : ((0 : Int) <= (max_suffix + 1))) (PreH14 : ((max_suffix + 1) < needle_len)) (PreH15 : (((mp + max_suffix) + 1) <= needle_len)) (PreH16 : ((0 : Int) <= (max_suffix_rev + 1))) (PreH17 : ((max_suffix_rev + 1) <= j)) (PreH18 : (((p + max_suffix_rev) + 1) <= needle_len)) (PreH19 : ((j + k) <= needle_len)) (PreH20 : ((0 : Int) <= (max_suffix_rev + k))) (PreH21 : ((max_suffix_rev + k) < needle_len)) ,
  ((( &( "max_suffix" ) )) # Int |-> (max_suffix))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "max_suffix_rev" ) )) # Int |-> (max_suffix_rev))
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "period" ) )) # Ptr |-> (period))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "a" ) )) # UChar |->_)
  ** ((( &( "b" ) )) # UChar |->_)
  ** ((period) # Int |-> (mp))
  ** (ucharArray.full needle needle_len needle0)
|--
  “ ((j + k) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + k)) ”

noncomputable def critical_factorization_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) (mp : Int) (max_suffix : Int) (p : Int) (k : Int) (j : Int) (max_suffix_rev : Int) ,
forall (PreH1 : ((j + k) < needle_len)) (PreH2 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X)) (PreH3 : (needle_len = n0)) (PreH4 : ((0 : Int) < needle_len)) (PreH5 : (needle_len <= INT_MAX)) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= needle_len)) (PreH8 : ((0 : Int) < p)) (PreH9 : (p <= needle_len)) (PreH10 : ((0 : Int) < k)) (PreH11 : (k <= p)) (PreH12 : ((0 : Int) < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : ((0 : Int) <= (max_suffix + 1))) (PreH15 : ((max_suffix + 1) < needle_len)) (PreH16 : (((mp + max_suffix) + 1) <= needle_len)) (PreH17 : ((0 : Int) <= (max_suffix_rev + 1))) (PreH18 : ((max_suffix_rev + 1) <= j)) (PreH19 : (((p + max_suffix_rev) + 1) <= needle_len)) (PreH20 : ((j + k) <= needle_len)) (PreH21 : ((0 : Int) <= (max_suffix_rev + k))) (PreH22 : ((max_suffix_rev + k) < needle_len)) ,
  ((( &( "max_suffix" ) )) # Int |-> (max_suffix))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "max_suffix_rev" ) )) # Int |-> (max_suffix_rev))
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "period" ) )) # Ptr |-> (period))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "a" ) )) # UChar |->_)
  ** ((( &( "b" ) )) # UChar |->_)
  ** ((period) # Int |-> (mp))
  ** (ucharArray.full needle needle_len needle0)
|--
  “ ((j + k) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + k)) ”

noncomputable def critical_factorization_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) (mp : Int) (max_suffix : Int) (p : Int) (k : Int) (j : Int) (max_suffix_rev : Int) ,
forall (PreH1 : ((j + k) < needle_len)) (PreH2 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X)) (PreH3 : (needle_len = n0)) (PreH4 : ((0 : Int) < needle_len)) (PreH5 : (needle_len <= INT_MAX)) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= needle_len)) (PreH8 : ((0 : Int) < p)) (PreH9 : (p <= needle_len)) (PreH10 : ((0 : Int) < k)) (PreH11 : (k <= p)) (PreH12 : ((0 : Int) < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : ((0 : Int) <= (max_suffix + 1))) (PreH15 : ((max_suffix + 1) < needle_len)) (PreH16 : (((mp + max_suffix) + 1) <= needle_len)) (PreH17 : ((0 : Int) <= (max_suffix_rev + 1))) (PreH18 : ((max_suffix_rev + 1) <= j)) (PreH19 : (((p + max_suffix_rev) + 1) <= needle_len)) (PreH20 : ((j + k) <= needle_len)) (PreH21 : ((0 : Int) <= (max_suffix_rev + k))) (PreH22 : ((max_suffix_rev + k) < needle_len)) ,
  (ucharArray.full needle needle_len needle0)
  ** ((( &( "max_suffix" ) )) # Int |-> (max_suffix))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "max_suffix_rev" ) )) # Int |-> (max_suffix_rev))
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "period" ) )) # Ptr |-> (period))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "a" ) )) # UChar |-> ((Znth (j + k) needle0 (0 : Int))))
  ** ((( &( "b" ) )) # UChar |->_)
  ** ((period) # Int |-> (mp))
|--
  “ ((max_suffix_rev + k) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (max_suffix_rev + k)) ”

noncomputable def critical_factorization_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) (mp : Int) (max_suffix : Int) (p : Int) (k : Int) (j : Int) (max_suffix_rev : Int) ,
forall (PreH1 : ((Znth (max_suffix_rev + k) needle0 (0 : Int)) < (Znth (j + k) needle0 (0 : Int)))) (PreH2 : ((j + k) < needle_len)) (PreH3 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X)) (PreH4 : (needle_len = n0)) (PreH5 : ((0 : Int) < needle_len)) (PreH6 : (needle_len <= INT_MAX)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= needle_len)) (PreH9 : ((0 : Int) < p)) (PreH10 : (p <= needle_len)) (PreH11 : ((0 : Int) < k)) (PreH12 : (k <= p)) (PreH13 : ((0 : Int) < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : ((0 : Int) <= (max_suffix + 1))) (PreH16 : ((max_suffix + 1) < needle_len)) (PreH17 : (((mp + max_suffix) + 1) <= needle_len)) (PreH18 : ((0 : Int) <= (max_suffix_rev + 1))) (PreH19 : ((max_suffix_rev + 1) <= j)) (PreH20 : (((p + max_suffix_rev) + 1) <= needle_len)) (PreH21 : ((j + k) <= needle_len)) (PreH22 : ((0 : Int) <= (max_suffix_rev + k))) (PreH23 : ((max_suffix_rev + k) < needle_len)) ,
  (ucharArray.full needle needle_len needle0)
  ** ((( &( "max_suffix" ) )) # Int |-> (max_suffix))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "max_suffix_rev" ) )) # Int |-> (max_suffix_rev))
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "period" ) )) # Ptr |-> (period))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "a" ) )) # UChar |-> ((Znth (j + k) needle0 (0 : Int))))
  ** ((( &( "b" ) )) # UChar |-> ((Znth (max_suffix_rev + k) needle0 (0 : Int))))
  ** ((period) # Int |-> (mp))
|--
  “ ((j + k) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + k)) ”

noncomputable def critical_factorization_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) (mp : Int) (max_suffix : Int) (p : Int) (k : Int) (j : Int) (max_suffix_rev : Int) ,
forall (PreH1 : ((Znth (max_suffix_rev + k) needle0 (0 : Int)) < (Znth (j + k) needle0 (0 : Int)))) (PreH2 : ((j + k) < needle_len)) (PreH3 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X)) (PreH4 : (needle_len = n0)) (PreH5 : ((0 : Int) < needle_len)) (PreH6 : (needle_len <= INT_MAX)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= needle_len)) (PreH9 : ((0 : Int) < p)) (PreH10 : (p <= needle_len)) (PreH11 : ((0 : Int) < k)) (PreH12 : (k <= p)) (PreH13 : ((0 : Int) < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : ((0 : Int) <= (max_suffix + 1))) (PreH16 : ((max_suffix + 1) < needle_len)) (PreH17 : (((mp + max_suffix) + 1) <= needle_len)) (PreH18 : ((0 : Int) <= (max_suffix_rev + 1))) (PreH19 : ((max_suffix_rev + 1) <= j)) (PreH20 : (((p + max_suffix_rev) + 1) <= needle_len)) (PreH21 : ((j + k) <= needle_len)) (PreH22 : ((0 : Int) <= (max_suffix_rev + k))) (PreH23 : ((max_suffix_rev + k) < needle_len)) ,
  (ucharArray.full needle needle_len needle0)
  ** ((( &( "max_suffix" ) )) # Int |-> (max_suffix))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "j" ) )) # Int |-> ((j + k)))
  ** ((( &( "max_suffix_rev" ) )) # Int |-> (max_suffix_rev))
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "period" ) )) # Ptr |-> (period))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "a" ) )) # UChar |-> ((Znth (j + k) needle0 (0 : Int))))
  ** ((( &( "b" ) )) # UChar |-> ((Znth (max_suffix_rev + k) needle0 (0 : Int))))
  ** ((period) # Int |-> (mp))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def critical_factorization_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) (mp : Int) (max_suffix : Int) (p : Int) (k : Int) (j : Int) (max_suffix_rev : Int) ,
forall (PreH1 : ((Znth (max_suffix_rev + k) needle0 (0 : Int)) < (Znth (j + k) needle0 (0 : Int)))) (PreH2 : ((j + k) < needle_len)) (PreH3 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X)) (PreH4 : (needle_len = n0)) (PreH5 : ((0 : Int) < needle_len)) (PreH6 : (needle_len <= INT_MAX)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= needle_len)) (PreH9 : ((0 : Int) < p)) (PreH10 : (p <= needle_len)) (PreH11 : ((0 : Int) < k)) (PreH12 : (k <= p)) (PreH13 : ((0 : Int) < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : ((0 : Int) <= (max_suffix + 1))) (PreH16 : ((max_suffix + 1) < needle_len)) (PreH17 : (((mp + max_suffix) + 1) <= needle_len)) (PreH18 : ((0 : Int) <= (max_suffix_rev + 1))) (PreH19 : ((max_suffix_rev + 1) <= j)) (PreH20 : (((p + max_suffix_rev) + 1) <= needle_len)) (PreH21 : ((j + k) <= needle_len)) (PreH22 : ((0 : Int) <= (max_suffix_rev + k))) (PreH23 : ((max_suffix_rev + k) < needle_len)) ,
  (ucharArray.full needle needle_len needle0)
  ** ((( &( "max_suffix" ) )) # Int |-> (max_suffix))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "k" ) )) # Int |-> (1))
  ** ((( &( "j" ) )) # Int |-> ((j + k)))
  ** ((( &( "max_suffix_rev" ) )) # Int |-> (max_suffix_rev))
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "period" ) )) # Ptr |-> (period))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "a" ) )) # UChar |-> ((Znth (j + k) needle0 (0 : Int))))
  ** ((( &( "b" ) )) # UChar |-> ((Znth (max_suffix_rev + k) needle0 (0 : Int))))
  ** ((period) # Int |-> (mp))
|--
  “ (((j + k) - max_suffix_rev) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((j + k) - max_suffix_rev)) ”

noncomputable def critical_factorization_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) (mp : Int) (max_suffix : Int) (p : Int) (k : Int) (j : Int) (max_suffix_rev : Int) ,
forall (PreH1 : (k ≠ p)) (PreH2 : ((Znth (j + k) needle0 (0 : Int)) = (Znth (max_suffix_rev + k) needle0 (0 : Int)))) (PreH3 : ((Znth (max_suffix_rev + k) needle0 (0 : Int)) >= (Znth (j + k) needle0 (0 : Int)))) (PreH4 : ((j + k) < needle_len)) (PreH5 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X)) (PreH6 : (needle_len = n0)) (PreH7 : ((0 : Int) < needle_len)) (PreH8 : (needle_len <= INT_MAX)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= needle_len)) (PreH11 : ((0 : Int) < p)) (PreH12 : (p <= needle_len)) (PreH13 : ((0 : Int) < k)) (PreH14 : (k <= p)) (PreH15 : ((0 : Int) < mp)) (PreH16 : (mp <= needle_len)) (PreH17 : ((0 : Int) <= (max_suffix + 1))) (PreH18 : ((max_suffix + 1) < needle_len)) (PreH19 : (((mp + max_suffix) + 1) <= needle_len)) (PreH20 : ((0 : Int) <= (max_suffix_rev + 1))) (PreH21 : ((max_suffix_rev + 1) <= j)) (PreH22 : (((p + max_suffix_rev) + 1) <= needle_len)) (PreH23 : ((j + k) <= needle_len)) (PreH24 : ((0 : Int) <= (max_suffix_rev + k))) (PreH25 : ((max_suffix_rev + k) < needle_len)) ,
  (ucharArray.full needle needle_len needle0)
  ** ((( &( "max_suffix" ) )) # Int |-> (max_suffix))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "max_suffix_rev" ) )) # Int |-> (max_suffix_rev))
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "period" ) )) # Ptr |-> (period))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "a" ) )) # UChar |-> ((Znth (j + k) needle0 (0 : Int))))
  ** ((( &( "b" ) )) # UChar |-> ((Znth (max_suffix_rev + k) needle0 (0 : Int))))
  ** ((period) # Int |-> (mp))
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def critical_factorization_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) (mp : Int) (max_suffix : Int) (p : Int) (k : Int) (j : Int) (max_suffix_rev : Int) ,
forall (PreH1 : (k ≠ p)) (PreH2 : ((Znth (j + k) needle0 (0 : Int)) = (Znth (max_suffix_rev + k) needle0 (0 : Int)))) (PreH3 : ((Znth (max_suffix_rev + k) needle0 (0 : Int)) >= (Znth (j + k) needle0 (0 : Int)))) (PreH4 : ((j + k) < needle_len)) (PreH5 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X)) (PreH6 : (needle_len = n0)) (PreH7 : ((0 : Int) < needle_len)) (PreH8 : (needle_len <= INT_MAX)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= needle_len)) (PreH11 : ((0 : Int) < p)) (PreH12 : (p <= needle_len)) (PreH13 : ((0 : Int) < k)) (PreH14 : (k <= p)) (PreH15 : ((0 : Int) < mp)) (PreH16 : (mp <= needle_len)) (PreH17 : ((0 : Int) <= (max_suffix + 1))) (PreH18 : ((max_suffix + 1) < needle_len)) (PreH19 : (((mp + max_suffix) + 1) <= needle_len)) (PreH20 : ((0 : Int) <= (max_suffix_rev + 1))) (PreH21 : ((max_suffix_rev + 1) <= j)) (PreH22 : (((p + max_suffix_rev) + 1) <= needle_len)) (PreH23 : ((j + k) <= needle_len)) (PreH24 : ((0 : Int) <= (max_suffix_rev + k))) (PreH25 : ((max_suffix_rev + k) < needle_len)) ,
  (ucharArray.full needle needle_len needle0)
  ** ((( &( "max_suffix" ) )) # Int |-> (max_suffix))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "max_suffix_rev" ) )) # Int |-> (max_suffix_rev))
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "period" ) )) # Ptr |-> (period))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "a" ) )) # UChar |-> ((Znth (j + k) needle0 (0 : Int))))
  ** ((( &( "b" ) )) # UChar |-> ((Znth (max_suffix_rev + k) needle0 (0 : Int))))
  ** ((period) # Int |-> (mp))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def critical_factorization_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) (mp : Int) (max_suffix : Int) (p : Int) (k : Int) (j : Int) (max_suffix_rev : Int) ,
forall (PreH1 : (k = p)) (PreH2 : ((Znth (j + k) needle0 (0 : Int)) = (Znth (max_suffix_rev + k) needle0 (0 : Int)))) (PreH3 : ((Znth (max_suffix_rev + k) needle0 (0 : Int)) >= (Znth (j + k) needle0 (0 : Int)))) (PreH4 : ((j + k) < needle_len)) (PreH5 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X)) (PreH6 : (needle_len = n0)) (PreH7 : ((0 : Int) < needle_len)) (PreH8 : (needle_len <= INT_MAX)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= needle_len)) (PreH11 : ((0 : Int) < p)) (PreH12 : (p <= needle_len)) (PreH13 : ((0 : Int) < k)) (PreH14 : (k <= p)) (PreH15 : ((0 : Int) < mp)) (PreH16 : (mp <= needle_len)) (PreH17 : ((0 : Int) <= (max_suffix + 1))) (PreH18 : ((max_suffix + 1) < needle_len)) (PreH19 : (((mp + max_suffix) + 1) <= needle_len)) (PreH20 : ((0 : Int) <= (max_suffix_rev + 1))) (PreH21 : ((max_suffix_rev + 1) <= j)) (PreH22 : (((p + max_suffix_rev) + 1) <= needle_len)) (PreH23 : ((j + k) <= needle_len)) (PreH24 : ((0 : Int) <= (max_suffix_rev + k))) (PreH25 : ((max_suffix_rev + k) < needle_len)) ,
  (ucharArray.full needle needle_len needle0)
  ** ((( &( "max_suffix" ) )) # Int |-> (max_suffix))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "max_suffix_rev" ) )) # Int |-> (max_suffix_rev))
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "period" ) )) # Ptr |-> (period))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "a" ) )) # UChar |-> ((Znth (j + k) needle0 (0 : Int))))
  ** ((( &( "b" ) )) # UChar |-> ((Znth (max_suffix_rev + k) needle0 (0 : Int))))
  ** ((period) # Int |-> (mp))
|--
  “ ((j + p) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + p)) ”

noncomputable def critical_factorization_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) (mp : Int) (max_suffix : Int) (p : Int) (k : Int) (j : Int) (max_suffix_rev : Int) ,
forall (PreH1 : (k = p)) (PreH2 : ((Znth (j + k) needle0 (0 : Int)) = (Znth (max_suffix_rev + k) needle0 (0 : Int)))) (PreH3 : ((Znth (max_suffix_rev + k) needle0 (0 : Int)) >= (Znth (j + k) needle0 (0 : Int)))) (PreH4 : ((j + k) < needle_len)) (PreH5 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X)) (PreH6 : (needle_len = n0)) (PreH7 : ((0 : Int) < needle_len)) (PreH8 : (needle_len <= INT_MAX)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= needle_len)) (PreH11 : ((0 : Int) < p)) (PreH12 : (p <= needle_len)) (PreH13 : ((0 : Int) < k)) (PreH14 : (k <= p)) (PreH15 : ((0 : Int) < mp)) (PreH16 : (mp <= needle_len)) (PreH17 : ((0 : Int) <= (max_suffix + 1))) (PreH18 : ((max_suffix + 1) < needle_len)) (PreH19 : (((mp + max_suffix) + 1) <= needle_len)) (PreH20 : ((0 : Int) <= (max_suffix_rev + 1))) (PreH21 : ((max_suffix_rev + 1) <= j)) (PreH22 : (((p + max_suffix_rev) + 1) <= needle_len)) (PreH23 : ((j + k) <= needle_len)) (PreH24 : ((0 : Int) <= (max_suffix_rev + k))) (PreH25 : ((max_suffix_rev + k) < needle_len)) ,
  (ucharArray.full needle needle_len needle0)
  ** ((( &( "max_suffix" ) )) # Int |-> (max_suffix))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "j" ) )) # Int |-> ((j + p)))
  ** ((( &( "max_suffix_rev" ) )) # Int |-> (max_suffix_rev))
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "period" ) )) # Ptr |-> (period))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "a" ) )) # UChar |-> ((Znth (j + k) needle0 (0 : Int))))
  ** ((( &( "b" ) )) # UChar |-> ((Znth (max_suffix_rev + k) needle0 (0 : Int))))
  ** ((period) # Int |-> (mp))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def critical_factorization_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) (mp : Int) (max_suffix : Int) (p : Int) (k : Int) (j : Int) (max_suffix_rev : Int) ,
forall (PreH1 : ((Znth (j + k) needle0 (0 : Int)) ≠ (Znth (max_suffix_rev + k) needle0 (0 : Int)))) (PreH2 : ((Znth (max_suffix_rev + k) needle0 (0 : Int)) >= (Znth (j + k) needle0 (0 : Int)))) (PreH3 : ((j + k) < needle_len)) (PreH4 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X)) (PreH5 : (needle_len = n0)) (PreH6 : ((0 : Int) < needle_len)) (PreH7 : (needle_len <= INT_MAX)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= needle_len)) (PreH10 : ((0 : Int) < p)) (PreH11 : (p <= needle_len)) (PreH12 : ((0 : Int) < k)) (PreH13 : (k <= p)) (PreH14 : ((0 : Int) < mp)) (PreH15 : (mp <= needle_len)) (PreH16 : ((0 : Int) <= (max_suffix + 1))) (PreH17 : ((max_suffix + 1) < needle_len)) (PreH18 : (((mp + max_suffix) + 1) <= needle_len)) (PreH19 : ((0 : Int) <= (max_suffix_rev + 1))) (PreH20 : ((max_suffix_rev + 1) <= j)) (PreH21 : (((p + max_suffix_rev) + 1) <= needle_len)) (PreH22 : ((j + k) <= needle_len)) (PreH23 : ((0 : Int) <= (max_suffix_rev + k))) (PreH24 : ((max_suffix_rev + k) < needle_len)) ,
  (ucharArray.full needle needle_len needle0)
  ** ((( &( "max_suffix" ) )) # Int |-> (max_suffix))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "max_suffix_rev" ) )) # Int |-> (j))
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "period" ) )) # Ptr |-> (period))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "a" ) )) # UChar |-> ((Znth (j + k) needle0 (0 : Int))))
  ** ((( &( "b" ) )) # UChar |-> ((Znth (max_suffix_rev + k) needle0 (0 : Int))))
  ** ((period) # Int |-> (mp))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def critical_factorization_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) (mp : Int) (max_suffix : Int) (p : Int) (k : Int) (j : Int) (max_suffix_rev : Int) ,
forall (PreH1 : ((Znth (j + k) needle0 (0 : Int)) ≠ (Znth (max_suffix_rev + k) needle0 (0 : Int)))) (PreH2 : ((Znth (max_suffix_rev + k) needle0 (0 : Int)) >= (Znth (j + k) needle0 (0 : Int)))) (PreH3 : ((j + k) < needle_len)) (PreH4 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X)) (PreH5 : (needle_len = n0)) (PreH6 : ((0 : Int) < needle_len)) (PreH7 : (needle_len <= INT_MAX)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= needle_len)) (PreH10 : ((0 : Int) < p)) (PreH11 : (p <= needle_len)) (PreH12 : ((0 : Int) < k)) (PreH13 : (k <= p)) (PreH14 : ((0 : Int) < mp)) (PreH15 : (mp <= needle_len)) (PreH16 : ((0 : Int) <= (max_suffix + 1))) (PreH17 : ((max_suffix + 1) < needle_len)) (PreH18 : (((mp + max_suffix) + 1) <= needle_len)) (PreH19 : ((0 : Int) <= (max_suffix_rev + 1))) (PreH20 : ((max_suffix_rev + 1) <= j)) (PreH21 : (((p + max_suffix_rev) + 1) <= needle_len)) (PreH22 : ((j + k) <= needle_len)) (PreH23 : ((0 : Int) <= (max_suffix_rev + k))) (PreH24 : ((max_suffix_rev + k) < needle_len)) ,
  (ucharArray.full needle needle_len needle0)
  ** ((( &( "max_suffix" ) )) # Int |-> (max_suffix))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "max_suffix_rev" ) )) # Int |-> (j))
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "period" ) )) # Ptr |-> (period))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "a" ) )) # UChar |-> ((Znth (j + k) needle0 (0 : Int))))
  ** ((( &( "b" ) )) # UChar |-> ((Znth (max_suffix_rev + k) needle0 (0 : Int))))
  ** ((period) # Int |-> (mp))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def critical_factorization_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) (mp : Int) (max_suffix : Int) (p : Int) (k : Int) (j : Int) (max_suffix_rev : Int) ,
forall (PreH1 : ((Znth (j + k) needle0 (0 : Int)) ≠ (Znth (max_suffix_rev + k) needle0 (0 : Int)))) (PreH2 : ((Znth (max_suffix_rev + k) needle0 (0 : Int)) >= (Znth (j + k) needle0 (0 : Int)))) (PreH3 : ((j + k) < needle_len)) (PreH4 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X)) (PreH5 : (needle_len = n0)) (PreH6 : ((0 : Int) < needle_len)) (PreH7 : (needle_len <= INT_MAX)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= needle_len)) (PreH10 : ((0 : Int) < p)) (PreH11 : (p <= needle_len)) (PreH12 : ((0 : Int) < k)) (PreH13 : (k <= p)) (PreH14 : ((0 : Int) < mp)) (PreH15 : (mp <= needle_len)) (PreH16 : ((0 : Int) <= (max_suffix + 1))) (PreH17 : ((max_suffix + 1) < needle_len)) (PreH18 : (((mp + max_suffix) + 1) <= needle_len)) (PreH19 : ((0 : Int) <= (max_suffix_rev + 1))) (PreH20 : ((max_suffix_rev + 1) <= j)) (PreH21 : (((p + max_suffix_rev) + 1) <= needle_len)) (PreH22 : ((j + k) <= needle_len)) (PreH23 : ((0 : Int) <= (max_suffix_rev + k))) (PreH24 : ((max_suffix_rev + k) < needle_len)) ,
  (ucharArray.full needle needle_len needle0)
  ** ((( &( "max_suffix" ) )) # Int |-> (max_suffix))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "j" ) )) # Int |-> ((j + 1)))
  ** ((( &( "max_suffix_rev" ) )) # Int |-> (j))
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "period" ) )) # Ptr |-> (period))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "a" ) )) # UChar |-> ((Znth (j + k) needle0 (0 : Int))))
  ** ((( &( "b" ) )) # UChar |-> ((Znth (max_suffix_rev + k) needle0 (0 : Int))))
  ** ((period) # Int |-> (mp))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def critical_factorization_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) (mp : Int) (max_suffix : Int) (p : Int) (k : Int) (j : Int) (max_suffix_rev : Int) ,
forall (PreH1 : ((j + k) >= needle_len)) (PreH2 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X)) (PreH3 : (needle_len = n0)) (PreH4 : ((0 : Int) < needle_len)) (PreH5 : (needle_len <= INT_MAX)) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= needle_len)) (PreH8 : ((0 : Int) < p)) (PreH9 : (p <= needle_len)) (PreH10 : ((0 : Int) < k)) (PreH11 : (k <= p)) (PreH12 : ((0 : Int) < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : ((0 : Int) <= (max_suffix + 1))) (PreH15 : ((max_suffix + 1) < needle_len)) (PreH16 : (((mp + max_suffix) + 1) <= needle_len)) (PreH17 : ((0 : Int) <= (max_suffix_rev + 1))) (PreH18 : ((max_suffix_rev + 1) <= j)) (PreH19 : (((p + max_suffix_rev) + 1) <= needle_len)) (PreH20 : ((j + k) <= needle_len)) (PreH21 : ((0 : Int) <= (max_suffix_rev + k))) (PreH22 : ((max_suffix_rev + k) < needle_len)) ,
  ((( &( "max_suffix" ) )) # Int |-> (max_suffix))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "max_suffix_rev" ) )) # Int |-> (max_suffix_rev))
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "period" ) )) # Ptr |-> (period))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "a" ) )) # UChar |->_)
  ** ((( &( "b" ) )) # UChar |->_)
  ** ((period) # Int |-> (mp))
  ** (ucharArray.full needle needle_len needle0)
|--
  “ ((max_suffix + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (max_suffix + 1)) ”

noncomputable def critical_factorization_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) (mp : Int) (max_suffix : Int) (p : Int) (k : Int) (j : Int) (max_suffix_rev : Int) ,
forall (PreH1 : ((j + k) >= needle_len)) (PreH2 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X)) (PreH3 : (needle_len = n0)) (PreH4 : ((0 : Int) < needle_len)) (PreH5 : (needle_len <= INT_MAX)) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= needle_len)) (PreH8 : ((0 : Int) < p)) (PreH9 : (p <= needle_len)) (PreH10 : ((0 : Int) < k)) (PreH11 : (k <= p)) (PreH12 : ((0 : Int) < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : ((0 : Int) <= (max_suffix + 1))) (PreH15 : ((max_suffix + 1) < needle_len)) (PreH16 : (((mp + max_suffix) + 1) <= needle_len)) (PreH17 : ((0 : Int) <= (max_suffix_rev + 1))) (PreH18 : ((max_suffix_rev + 1) <= j)) (PreH19 : (((p + max_suffix_rev) + 1) <= needle_len)) (PreH20 : ((j + k) <= needle_len)) (PreH21 : ((0 : Int) <= (max_suffix_rev + k))) (PreH22 : ((max_suffix_rev + k) < needle_len)) ,
  ((( &( "max_suffix" ) )) # Int |-> (max_suffix))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "max_suffix_rev" ) )) # Int |-> (max_suffix_rev))
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "period" ) )) # Ptr |-> (period))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "a" ) )) # UChar |->_)
  ** ((( &( "b" ) )) # UChar |->_)
  ** ((period) # Int |-> (mp))
  ** (ucharArray.full needle needle_len needle0)
|--
  “ ((max_suffix_rev + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (max_suffix_rev + 1)) ”

noncomputable def critical_factorization_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) (mp : Int) (max_suffix : Int) (p : Int) (k : Int) (j : Int) (max_suffix_rev : Int) ,
forall (PreH1 : ((j + k) >= needle_len)) (PreH2 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X)) (PreH3 : (needle_len = n0)) (PreH4 : ((0 : Int) < needle_len)) (PreH5 : (needle_len <= INT_MAX)) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= needle_len)) (PreH8 : ((0 : Int) < p)) (PreH9 : (p <= needle_len)) (PreH10 : ((0 : Int) < k)) (PreH11 : (k <= p)) (PreH12 : ((0 : Int) < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : ((0 : Int) <= (max_suffix + 1))) (PreH15 : ((max_suffix + 1) < needle_len)) (PreH16 : (((mp + max_suffix) + 1) <= needle_len)) (PreH17 : ((0 : Int) <= (max_suffix_rev + 1))) (PreH18 : ((max_suffix_rev + 1) <= j)) (PreH19 : (((p + max_suffix_rev) + 1) <= needle_len)) (PreH20 : ((j + k) <= needle_len)) (PreH21 : ((0 : Int) <= (max_suffix_rev + k))) (PreH22 : ((max_suffix_rev + k) < needle_len)) ,
  ((( &( "max_suffix" ) )) # Int |-> (max_suffix))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "max_suffix_rev" ) )) # Int |-> (max_suffix_rev))
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "period" ) )) # Ptr |-> (period))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "a" ) )) # UChar |->_)
  ** ((( &( "b" ) )) # UChar |->_)
  ** ((period) # Int |-> (mp))
  ** (ucharArray.full needle needle_len needle0)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def critical_factorization_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) (mp : Int) (max_suffix : Int) (p : Int) (k : Int) (j : Int) (max_suffix_rev : Int) ,
forall (PreH1 : ((j + k) >= needle_len)) (PreH2 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X)) (PreH3 : (needle_len = n0)) (PreH4 : ((0 : Int) < needle_len)) (PreH5 : (needle_len <= INT_MAX)) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= needle_len)) (PreH8 : ((0 : Int) < p)) (PreH9 : (p <= needle_len)) (PreH10 : ((0 : Int) < k)) (PreH11 : (k <= p)) (PreH12 : ((0 : Int) < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : ((0 : Int) <= (max_suffix + 1))) (PreH15 : ((max_suffix + 1) < needle_len)) (PreH16 : (((mp + max_suffix) + 1) <= needle_len)) (PreH17 : ((0 : Int) <= (max_suffix_rev + 1))) (PreH18 : ((max_suffix_rev + 1) <= j)) (PreH19 : (((p + max_suffix_rev) + 1) <= needle_len)) (PreH20 : ((j + k) <= needle_len)) (PreH21 : ((0 : Int) <= (max_suffix_rev + k))) (PreH22 : ((max_suffix_rev + k) < needle_len)) ,
  ((( &( "max_suffix" ) )) # Int |-> (max_suffix))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "max_suffix_rev" ) )) # Int |-> (max_suffix_rev))
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "period" ) )) # Ptr |-> (period))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "a" ) )) # UChar |->_)
  ** ((( &( "b" ) )) # UChar |->_)
  ** ((period) # Int |-> (mp))
  ** (ucharArray.full needle needle_len needle0)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def critical_factorization_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) (mp : Int) (max_suffix : Int) (p : Int) (k : Int) (j : Int) (max_suffix_rev : Int) ,
forall (PreH1 : ((max_suffix_rev + 1) < (max_suffix + 1))) (PreH2 : ((j + k) >= needle_len)) (PreH3 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X)) (PreH4 : (needle_len = n0)) (PreH5 : ((0 : Int) < needle_len)) (PreH6 : (needle_len <= INT_MAX)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= needle_len)) (PreH9 : ((0 : Int) < p)) (PreH10 : (p <= needle_len)) (PreH11 : ((0 : Int) < k)) (PreH12 : (k <= p)) (PreH13 : ((0 : Int) < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : ((0 : Int) <= (max_suffix + 1))) (PreH16 : ((max_suffix + 1) < needle_len)) (PreH17 : (((mp + max_suffix) + 1) <= needle_len)) (PreH18 : ((0 : Int) <= (max_suffix_rev + 1))) (PreH19 : ((max_suffix_rev + 1) <= j)) (PreH20 : (((p + max_suffix_rev) + 1) <= needle_len)) (PreH21 : ((j + k) <= needle_len)) (PreH22 : ((0 : Int) <= (max_suffix_rev + k))) (PreH23 : ((max_suffix_rev + k) < needle_len)) ,
  ((( &( "max_suffix" ) )) # Int |-> (max_suffix))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "max_suffix_rev" ) )) # Int |-> (max_suffix_rev))
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "period" ) )) # Ptr |-> (period))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "a" ) )) # UChar |->_)
  ** ((( &( "b" ) )) # UChar |->_)
  ** ((period) # Int |-> (mp))
  ** (ucharArray.full needle needle_len needle0)
|--
  “ ((max_suffix + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (max_suffix + 1)) ”

noncomputable def critical_factorization_safety_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) (mp : Int) (max_suffix : Int) (p : Int) (k : Int) (j : Int) (max_suffix_rev : Int) ,
forall (PreH1 : ((max_suffix_rev + 1) < (max_suffix + 1))) (PreH2 : ((j + k) >= needle_len)) (PreH3 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X)) (PreH4 : (needle_len = n0)) (PreH5 : ((0 : Int) < needle_len)) (PreH6 : (needle_len <= INT_MAX)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= needle_len)) (PreH9 : ((0 : Int) < p)) (PreH10 : (p <= needle_len)) (PreH11 : ((0 : Int) < k)) (PreH12 : (k <= p)) (PreH13 : ((0 : Int) < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : ((0 : Int) <= (max_suffix + 1))) (PreH16 : ((max_suffix + 1) < needle_len)) (PreH17 : (((mp + max_suffix) + 1) <= needle_len)) (PreH18 : ((0 : Int) <= (max_suffix_rev + 1))) (PreH19 : ((max_suffix_rev + 1) <= j)) (PreH20 : (((p + max_suffix_rev) + 1) <= needle_len)) (PreH21 : ((j + k) <= needle_len)) (PreH22 : ((0 : Int) <= (max_suffix_rev + k))) (PreH23 : ((max_suffix_rev + k) < needle_len)) ,
  ((( &( "max_suffix" ) )) # Int |-> (max_suffix))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "max_suffix_rev" ) )) # Int |-> (max_suffix_rev))
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "period" ) )) # Ptr |-> (period))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "a" ) )) # UChar |->_)
  ** ((( &( "b" ) )) # UChar |->_)
  ** ((period) # Int |-> (mp))
  ** (ucharArray.full needle needle_len needle0)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def critical_factorization_safety_wit_41 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) (mp : Int) (max_suffix : Int) (p : Int) (k : Int) (j : Int) (max_suffix_rev : Int) ,
forall (PreH1 : ((max_suffix_rev + 1) >= (max_suffix + 1))) (PreH2 : ((j + k) >= needle_len)) (PreH3 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X)) (PreH4 : (needle_len = n0)) (PreH5 : ((0 : Int) < needle_len)) (PreH6 : (needle_len <= INT_MAX)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= needle_len)) (PreH9 : ((0 : Int) < p)) (PreH10 : (p <= needle_len)) (PreH11 : ((0 : Int) < k)) (PreH12 : (k <= p)) (PreH13 : ((0 : Int) < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : ((0 : Int) <= (max_suffix + 1))) (PreH16 : ((max_suffix + 1) < needle_len)) (PreH17 : (((mp + max_suffix) + 1) <= needle_len)) (PreH18 : ((0 : Int) <= (max_suffix_rev + 1))) (PreH19 : ((max_suffix_rev + 1) <= j)) (PreH20 : (((p + max_suffix_rev) + 1) <= needle_len)) (PreH21 : ((j + k) <= needle_len)) (PreH22 : ((0 : Int) <= (max_suffix_rev + k))) (PreH23 : ((max_suffix_rev + k) < needle_len)) ,
  ((( &( "max_suffix" ) )) # Int |-> (max_suffix))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "max_suffix_rev" ) )) # Int |-> (max_suffix_rev))
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "period" ) )) # Ptr |-> (period))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "a" ) )) # UChar |->_)
  ** ((( &( "b" ) )) # UChar |->_)
  ** ((period) # Int |-> (p))
  ** (ucharArray.full needle needle_len needle0)
|--
  “ ((max_suffix_rev + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (max_suffix_rev + 1)) ”

noncomputable def critical_factorization_safety_wit_42 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) (mp : Int) (max_suffix : Int) (p : Int) (k : Int) (j : Int) (max_suffix_rev : Int) ,
forall (PreH1 : ((max_suffix_rev + 1) >= (max_suffix + 1))) (PreH2 : ((j + k) >= needle_len)) (PreH3 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X)) (PreH4 : (needle_len = n0)) (PreH5 : ((0 : Int) < needle_len)) (PreH6 : (needle_len <= INT_MAX)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= needle_len)) (PreH9 : ((0 : Int) < p)) (PreH10 : (p <= needle_len)) (PreH11 : ((0 : Int) < k)) (PreH12 : (k <= p)) (PreH13 : ((0 : Int) < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : ((0 : Int) <= (max_suffix + 1))) (PreH16 : ((max_suffix + 1) < needle_len)) (PreH17 : (((mp + max_suffix) + 1) <= needle_len)) (PreH18 : ((0 : Int) <= (max_suffix_rev + 1))) (PreH19 : ((max_suffix_rev + 1) <= j)) (PreH20 : (((p + max_suffix_rev) + 1) <= needle_len)) (PreH21 : ((j + k) <= needle_len)) (PreH22 : ((0 : Int) <= (max_suffix_rev + k))) (PreH23 : ((max_suffix_rev + k) < needle_len)) ,
  ((( &( "max_suffix" ) )) # Int |-> (max_suffix))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "max_suffix_rev" ) )) # Int |-> (max_suffix_rev))
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "period" ) )) # Ptr |-> (period))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "a" ) )) # UChar |->_)
  ** ((( &( "b" ) )) # UChar |->_)
  ** ((period) # Int |-> (p))
  ** (ucharArray.full needle needle_len needle0)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def critical_factorization_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_prog  (needle0)) X)) (PreH2 : (needle_len = n0)) (PreH3 : ((0 : Int) < needle_len)) (PreH4 : (needle_len <= INT_MAX)) ,
  (ucharArray.full needle needle_len needle0)
  ** ((period) # Int |->_)
|--
  “ ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.first_loop_bind  (needle0) ((-1)) ((0 : Int)) (1) (1)) X) ” &&
  “ (needle_len = n0) ” &&
  “ ((0 : Int) < needle_len) ” &&
  “ (needle_len <= INT_MAX) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= needle_len) ” &&
  “ ((0 : Int) < 1) ” &&
  “ (1 <= needle_len) ” &&
  “ ((0 : Int) < 1) ” &&
  “ (1 <= 1) ” &&
  “ ((0 : Int) <= ((-1) + 1)) ” &&
  “ (((-1) + 1) <= (0 : Int)) ” &&
  “ (((1 + (-1)) + 1) <= needle_len) ” &&
  “ (((0 : Int) + 1) <= needle_len) ” &&
  “ ((0 : Int) <= ((-1) + 1)) ” &&
  “ (((-1) + 1) < needle_len) ”
  &&  ((period) # Int |->_)
  ** (ucharArray.full needle needle_len needle0)
) ∨
(
forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle_len : Int) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_prog  (needle0)) X)) (PreH2 : (needle_len = n0)) (PreH3 : ((0 : Int) < needle_len)) (PreH4 : (needle_len <= INT_MAX)) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.first_loop_bind  (needle0) ((-1)) ((0 : Int)) (1) (1)) X) ”
  &&  emp
)

noncomputable def critical_factorization_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle_len : Int) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_prog  (needle0)) X)) (PreH2 : (needle_len = n0)) (PreH3 : ((0 : Int) < needle_len)) (PreH4 : (needle_len <= INT_MAX)) ,
  ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.first_loop_bind  (needle0) ((-1)) ((0 : Int)) (1) (1)) X)

noncomputable def critical_factorization_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) (p : Int) (k : Int) (j : Int) (max_suffix : Int) ,
forall (PreH1 : ((Znth (j + k) needle0 (0 : Int)) < (Znth (max_suffix + k) needle0 (0 : Int)))) (PreH2 : ((j + k) < needle_len)) (PreH3 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.first_loop_bind  (needle0) (max_suffix) (j) (k) (p)) X)) (PreH4 : (needle_len = n0)) (PreH5 : ((0 : Int) < needle_len)) (PreH6 : (needle_len <= INT_MAX)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= needle_len)) (PreH9 : ((0 : Int) < p)) (PreH10 : (p <= needle_len)) (PreH11 : ((0 : Int) < k)) (PreH12 : (k <= p)) (PreH13 : ((0 : Int) <= (max_suffix + 1))) (PreH14 : ((max_suffix + 1) <= j)) (PreH15 : (((p + max_suffix) + 1) <= needle_len)) (PreH16 : ((j + k) <= needle_len)) (PreH17 : ((0 : Int) <= (max_suffix + k))) (PreH18 : ((max_suffix + k) < needle_len)) ,
  (ucharArray.full needle needle_len needle0)
  ** ((( &( "a" ) )) # UChar |-> ((Znth (j + k) needle0 (0 : Int))))
  ** ((( &( "b" ) )) # UChar |-> ((Znth (max_suffix + k) needle0 (0 : Int))))
  ** ((period) # Int |->_)
|--
  “ ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.first_loop_bind  (needle0) (max_suffix) ((j + k)) (1) (((j + k) - max_suffix))) X) ” &&
  “ (needle_len = n0) ” &&
  “ ((0 : Int) < needle_len) ” &&
  “ (needle_len <= INT_MAX) ” &&
  “ ((0 : Int) <= (j + k)) ” &&
  “ ((j + k) <= needle_len) ” &&
  “ ((0 : Int) < ((j + k) - max_suffix)) ” &&
  “ (((j + k) - max_suffix) <= needle_len) ” &&
  “ ((0 : Int) < 1) ” &&
  “ (1 <= ((j + k) - max_suffix)) ” &&
  “ ((0 : Int) <= (max_suffix + 1)) ” &&
  “ ((max_suffix + 1) <= (j + k)) ” &&
  “ (((((j + k) - max_suffix) + max_suffix) + 1) <= needle_len) ” &&
  “ (((j + k) + 1) <= needle_len) ” &&
  “ ((0 : Int) <= (max_suffix + 1)) ” &&
  “ ((max_suffix + 1) < needle_len) ”
  &&  ((( &( "a" ) )) # UChar |->_)
  ** ((( &( "b" ) )) # UChar |->_)
  ** ((period) # Int |->_)
  ** (ucharArray.full needle needle_len needle0)
) ∨
(
forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle_len : Int) (p : Int) (k : Int) (j : Int) (max_suffix : Int) ,
forall (PreH1 : ((Znth (j + k) needle0 (0 : Int)) < (Znth (max_suffix + k) needle0 (0 : Int)))) (PreH2 : ((j + k) < needle_len)) (PreH3 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.first_loop_bind  (needle0) (max_suffix) (j) (k) (p)) X)) (PreH4 : (needle_len = n0)) (PreH5 : ((0 : Int) < needle_len)) (PreH6 : (needle_len <= INT_MAX)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= needle_len)) (PreH9 : ((0 : Int) < p)) (PreH10 : (p <= needle_len)) (PreH11 : ((0 : Int) < k)) (PreH12 : (k <= p)) (PreH13 : ((0 : Int) <= (max_suffix + 1))) (PreH14 : ((max_suffix + 1) <= j)) (PreH15 : (((p + max_suffix) + 1) <= needle_len)) (PreH16 : ((j + k) <= needle_len)) (PreH17 : ((0 : Int) <= (max_suffix + k))) (PreH18 : ((max_suffix + k) < needle_len)) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.first_loop_bind  (needle0) (max_suffix) ((j + k)) (1) (((j + k) - max_suffix))) X) ”
  &&  emp
)

noncomputable def critical_factorization_entail_wit_2_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle_len : Int) (p : Int) (k : Int) (j : Int) (max_suffix : Int) ,
forall (PreH1 : ((Znth (j + k) needle0 (0 : Int)) < (Znth (max_suffix + k) needle0 (0 : Int)))) (PreH2 : ((j + k) < needle_len)) (PreH3 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.first_loop_bind  (needle0) (max_suffix) (j) (k) (p)) X)) (PreH4 : (needle_len = n0)) (PreH5 : ((0 : Int) < needle_len)) (PreH6 : (needle_len <= INT_MAX)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= needle_len)) (PreH9 : ((0 : Int) < p)) (PreH10 : (p <= needle_len)) (PreH11 : ((0 : Int) < k)) (PreH12 : (k <= p)) (PreH13 : ((0 : Int) <= (max_suffix + 1))) (PreH14 : ((max_suffix + 1) <= j)) (PreH15 : (((p + max_suffix) + 1) <= needle_len)) (PreH16 : ((j + k) <= needle_len)) (PreH17 : ((0 : Int) <= (max_suffix + k))) (PreH18 : ((max_suffix + k) < needle_len)) ,
  ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.first_loop_bind  (needle0) (max_suffix) ((j + k)) (1) (((j + k) - max_suffix))) X)

noncomputable def critical_factorization_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) (p : Int) (k : Int) (j : Int) (max_suffix : Int) ,
forall (PreH1 : (k ≠ p)) (PreH2 : ((Znth (j + k) needle0 (0 : Int)) = (Znth (max_suffix + k) needle0 (0 : Int)))) (PreH3 : ((Znth (j + k) needle0 (0 : Int)) >= (Znth (max_suffix + k) needle0 (0 : Int)))) (PreH4 : ((j + k) < needle_len)) (PreH5 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.first_loop_bind  (needle0) (max_suffix) (j) (k) (p)) X)) (PreH6 : (needle_len = n0)) (PreH7 : ((0 : Int) < needle_len)) (PreH8 : (needle_len <= INT_MAX)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= needle_len)) (PreH11 : ((0 : Int) < p)) (PreH12 : (p <= needle_len)) (PreH13 : ((0 : Int) < k)) (PreH14 : (k <= p)) (PreH15 : ((0 : Int) <= (max_suffix + 1))) (PreH16 : ((max_suffix + 1) <= j)) (PreH17 : (((p + max_suffix) + 1) <= needle_len)) (PreH18 : ((j + k) <= needle_len)) (PreH19 : ((0 : Int) <= (max_suffix + k))) (PreH20 : ((max_suffix + k) < needle_len)) ,
  (ucharArray.full needle needle_len needle0)
  ** ((( &( "a" ) )) # UChar |-> ((Znth (j + k) needle0 (0 : Int))))
  ** ((( &( "b" ) )) # UChar |-> ((Znth (max_suffix + k) needle0 (0 : Int))))
  ** ((period) # Int |->_)
|--
  “ ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.first_loop_bind  (needle0) (max_suffix) (j) ((k + 1)) (p)) X) ” &&
  “ (needle_len = n0) ” &&
  “ ((0 : Int) < needle_len) ” &&
  “ (needle_len <= INT_MAX) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= needle_len) ” &&
  “ ((0 : Int) < p) ” &&
  “ (p <= needle_len) ” &&
  “ ((0 : Int) < (k + 1)) ” &&
  “ ((k + 1) <= p) ” &&
  “ ((0 : Int) <= (max_suffix + 1)) ” &&
  “ ((max_suffix + 1) <= j) ” &&
  “ (((p + max_suffix) + 1) <= needle_len) ” &&
  “ ((j + (k + 1)) <= needle_len) ” &&
  “ ((0 : Int) <= (max_suffix + (k + 1))) ” &&
  “ ((max_suffix + (k + 1)) < needle_len) ”
  &&  ((( &( "a" ) )) # UChar |->_)
  ** ((( &( "b" ) )) # UChar |->_)
  ** ((period) # Int |->_)
  ** (ucharArray.full needle needle_len needle0)
) ∨
(
forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle_len : Int) (p : Int) (k : Int) (j : Int) (max_suffix : Int) ,
forall (PreH1 : (k ≠ p)) (PreH2 : ((Znth (j + k) needle0 (0 : Int)) = (Znth (max_suffix + k) needle0 (0 : Int)))) (PreH3 : ((Znth (j + k) needle0 (0 : Int)) >= (Znth (max_suffix + k) needle0 (0 : Int)))) (PreH4 : ((j + k) < needle_len)) (PreH5 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.first_loop_bind  (needle0) (max_suffix) (j) (k) (p)) X)) (PreH6 : (needle_len = n0)) (PreH7 : ((0 : Int) < needle_len)) (PreH8 : (needle_len <= INT_MAX)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= needle_len)) (PreH11 : ((0 : Int) < p)) (PreH12 : (p <= needle_len)) (PreH13 : ((0 : Int) < k)) (PreH14 : (k <= p)) (PreH15 : ((0 : Int) <= (max_suffix + 1))) (PreH16 : ((max_suffix + 1) <= j)) (PreH17 : (((p + max_suffix) + 1) <= needle_len)) (PreH18 : ((j + k) <= needle_len)) (PreH19 : ((0 : Int) <= (max_suffix + k))) (PreH20 : ((max_suffix + k) < needle_len)) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.first_loop_bind  (needle0) (max_suffix) (j) ((k + 1)) (p)) X) ”
  &&  emp
)

noncomputable def critical_factorization_entail_wit_2_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle_len : Int) (p : Int) (k : Int) (j : Int) (max_suffix : Int) ,
forall (PreH1 : (k ≠ p)) (PreH2 : ((Znth (j + k) needle0 (0 : Int)) = (Znth (max_suffix + k) needle0 (0 : Int)))) (PreH3 : ((Znth (j + k) needle0 (0 : Int)) >= (Znth (max_suffix + k) needle0 (0 : Int)))) (PreH4 : ((j + k) < needle_len)) (PreH5 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.first_loop_bind  (needle0) (max_suffix) (j) (k) (p)) X)) (PreH6 : (needle_len = n0)) (PreH7 : ((0 : Int) < needle_len)) (PreH8 : (needle_len <= INT_MAX)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= needle_len)) (PreH11 : ((0 : Int) < p)) (PreH12 : (p <= needle_len)) (PreH13 : ((0 : Int) < k)) (PreH14 : (k <= p)) (PreH15 : ((0 : Int) <= (max_suffix + 1))) (PreH16 : ((max_suffix + 1) <= j)) (PreH17 : (((p + max_suffix) + 1) <= needle_len)) (PreH18 : ((j + k) <= needle_len)) (PreH19 : ((0 : Int) <= (max_suffix + k))) (PreH20 : ((max_suffix + k) < needle_len)) ,
  ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.first_loop_bind  (needle0) (max_suffix) (j) ((k + 1)) (p)) X)

noncomputable def critical_factorization_entail_wit_2_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) (p : Int) (k : Int) (j : Int) (max_suffix : Int) ,
forall (PreH1 : (k = p)) (PreH2 : ((Znth (j + k) needle0 (0 : Int)) = (Znth (max_suffix + k) needle0 (0 : Int)))) (PreH3 : ((Znth (j + k) needle0 (0 : Int)) >= (Znth (max_suffix + k) needle0 (0 : Int)))) (PreH4 : ((j + k) < needle_len)) (PreH5 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.first_loop_bind  (needle0) (max_suffix) (j) (k) (p)) X)) (PreH6 : (needle_len = n0)) (PreH7 : ((0 : Int) < needle_len)) (PreH8 : (needle_len <= INT_MAX)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= needle_len)) (PreH11 : ((0 : Int) < p)) (PreH12 : (p <= needle_len)) (PreH13 : ((0 : Int) < k)) (PreH14 : (k <= p)) (PreH15 : ((0 : Int) <= (max_suffix + 1))) (PreH16 : ((max_suffix + 1) <= j)) (PreH17 : (((p + max_suffix) + 1) <= needle_len)) (PreH18 : ((j + k) <= needle_len)) (PreH19 : ((0 : Int) <= (max_suffix + k))) (PreH20 : ((max_suffix + k) < needle_len)) ,
  (ucharArray.full needle needle_len needle0)
  ** ((( &( "a" ) )) # UChar |-> ((Znth (j + k) needle0 (0 : Int))))
  ** ((( &( "b" ) )) # UChar |-> ((Znth (max_suffix + k) needle0 (0 : Int))))
  ** ((period) # Int |->_)
|--
  “ ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.first_loop_bind  (needle0) (max_suffix) ((j + p)) (1) (p)) X) ” &&
  “ (needle_len = n0) ” &&
  “ ((0 : Int) < needle_len) ” &&
  “ (needle_len <= INT_MAX) ” &&
  “ ((0 : Int) <= (j + p)) ” &&
  “ ((j + p) <= needle_len) ” &&
  “ ((0 : Int) < p) ” &&
  “ (p <= needle_len) ” &&
  “ ((0 : Int) < 1) ” &&
  “ (1 <= p) ” &&
  “ ((0 : Int) <= (max_suffix + 1)) ” &&
  “ ((max_suffix + 1) <= (j + p)) ” &&
  “ (((p + max_suffix) + 1) <= needle_len) ” &&
  “ (((j + p) + 1) <= needle_len) ” &&
  “ ((0 : Int) <= (max_suffix + 1)) ” &&
  “ ((max_suffix + 1) < needle_len) ”
  &&  ((( &( "a" ) )) # UChar |->_)
  ** ((( &( "b" ) )) # UChar |->_)
  ** ((period) # Int |->_)
  ** (ucharArray.full needle needle_len needle0)
) ∨
(
forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle_len : Int) (p : Int) (k : Int) (j : Int) (max_suffix : Int) ,
forall (PreH1 : (k = p)) (PreH2 : ((Znth (j + k) needle0 (0 : Int)) = (Znth (max_suffix + k) needle0 (0 : Int)))) (PreH3 : ((Znth (j + k) needle0 (0 : Int)) >= (Znth (max_suffix + k) needle0 (0 : Int)))) (PreH4 : ((j + k) < needle_len)) (PreH5 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.first_loop_bind  (needle0) (max_suffix) (j) (k) (p)) X)) (PreH6 : (needle_len = n0)) (PreH7 : ((0 : Int) < needle_len)) (PreH8 : (needle_len <= INT_MAX)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= needle_len)) (PreH11 : ((0 : Int) < p)) (PreH12 : (p <= needle_len)) (PreH13 : ((0 : Int) < k)) (PreH14 : (k <= p)) (PreH15 : ((0 : Int) <= (max_suffix + 1))) (PreH16 : ((max_suffix + 1) <= j)) (PreH17 : (((p + max_suffix) + 1) <= needle_len)) (PreH18 : ((j + k) <= needle_len)) (PreH19 : ((0 : Int) <= (max_suffix + k))) (PreH20 : ((max_suffix + k) < needle_len)) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.first_loop_bind  (needle0) (max_suffix) ((j + p)) (1) (p)) X) ”
  &&  emp
)

noncomputable def critical_factorization_entail_wit_2_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle_len : Int) (p : Int) (k : Int) (j : Int) (max_suffix : Int) ,
forall (PreH1 : (k = p)) (PreH2 : ((Znth (j + k) needle0 (0 : Int)) = (Znth (max_suffix + k) needle0 (0 : Int)))) (PreH3 : ((Znth (j + k) needle0 (0 : Int)) >= (Znth (max_suffix + k) needle0 (0 : Int)))) (PreH4 : ((j + k) < needle_len)) (PreH5 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.first_loop_bind  (needle0) (max_suffix) (j) (k) (p)) X)) (PreH6 : (needle_len = n0)) (PreH7 : ((0 : Int) < needle_len)) (PreH8 : (needle_len <= INT_MAX)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= needle_len)) (PreH11 : ((0 : Int) < p)) (PreH12 : (p <= needle_len)) (PreH13 : ((0 : Int) < k)) (PreH14 : (k <= p)) (PreH15 : ((0 : Int) <= (max_suffix + 1))) (PreH16 : ((max_suffix + 1) <= j)) (PreH17 : (((p + max_suffix) + 1) <= needle_len)) (PreH18 : ((j + k) <= needle_len)) (PreH19 : ((0 : Int) <= (max_suffix + k))) (PreH20 : ((max_suffix + k) < needle_len)) ,
  ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.first_loop_bind  (needle0) (max_suffix) ((j + p)) (1) (p)) X)

noncomputable def critical_factorization_entail_wit_2_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) (p : Int) (k : Int) (j : Int) (max_suffix : Int) ,
forall (PreH1 : ((Znth (j + k) needle0 (0 : Int)) ≠ (Znth (max_suffix + k) needle0 (0 : Int)))) (PreH2 : ((Znth (j + k) needle0 (0 : Int)) >= (Znth (max_suffix + k) needle0 (0 : Int)))) (PreH3 : ((j + k) < needle_len)) (PreH4 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.first_loop_bind  (needle0) (max_suffix) (j) (k) (p)) X)) (PreH5 : (needle_len = n0)) (PreH6 : ((0 : Int) < needle_len)) (PreH7 : (needle_len <= INT_MAX)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= needle_len)) (PreH10 : ((0 : Int) < p)) (PreH11 : (p <= needle_len)) (PreH12 : ((0 : Int) < k)) (PreH13 : (k <= p)) (PreH14 : ((0 : Int) <= (max_suffix + 1))) (PreH15 : ((max_suffix + 1) <= j)) (PreH16 : (((p + max_suffix) + 1) <= needle_len)) (PreH17 : ((j + k) <= needle_len)) (PreH18 : ((0 : Int) <= (max_suffix + k))) (PreH19 : ((max_suffix + k) < needle_len)) ,
  (ucharArray.full needle needle_len needle0)
  ** ((( &( "a" ) )) # UChar |-> ((Znth (j + k) needle0 (0 : Int))))
  ** ((( &( "b" ) )) # UChar |-> ((Znth (max_suffix + k) needle0 (0 : Int))))
  ** ((period) # Int |->_)
|--
  “ ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.first_loop_bind  (needle0) (j) ((j + 1)) (1) (1)) X) ” &&
  “ (needle_len = n0) ” &&
  “ ((0 : Int) < needle_len) ” &&
  “ (needle_len <= INT_MAX) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= needle_len) ” &&
  “ ((0 : Int) < 1) ” &&
  “ (1 <= needle_len) ” &&
  “ ((0 : Int) < 1) ” &&
  “ (1 <= 1) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= (j + 1)) ” &&
  “ (((1 + j) + 1) <= needle_len) ” &&
  “ (((j + 1) + 1) <= needle_len) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) < needle_len) ”
  &&  ((( &( "a" ) )) # UChar |->_)
  ** ((( &( "b" ) )) # UChar |->_)
  ** ((period) # Int |->_)
  ** (ucharArray.full needle needle_len needle0)
) ∨
(
forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle_len : Int) (p : Int) (k : Int) (j : Int) (max_suffix : Int) ,
forall (PreH1 : ((Znth (j + k) needle0 (0 : Int)) ≠ (Znth (max_suffix + k) needle0 (0 : Int)))) (PreH2 : ((Znth (j + k) needle0 (0 : Int)) >= (Znth (max_suffix + k) needle0 (0 : Int)))) (PreH3 : ((j + k) < needle_len)) (PreH4 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.first_loop_bind  (needle0) (max_suffix) (j) (k) (p)) X)) (PreH5 : (needle_len = n0)) (PreH6 : ((0 : Int) < needle_len)) (PreH7 : (needle_len <= INT_MAX)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= needle_len)) (PreH10 : ((0 : Int) < p)) (PreH11 : (p <= needle_len)) (PreH12 : ((0 : Int) < k)) (PreH13 : (k <= p)) (PreH14 : ((0 : Int) <= (max_suffix + 1))) (PreH15 : ((max_suffix + 1) <= j)) (PreH16 : (((p + max_suffix) + 1) <= needle_len)) (PreH17 : ((j + k) <= needle_len)) (PreH18 : ((0 : Int) <= (max_suffix + k))) (PreH19 : ((max_suffix + k) < needle_len)) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.first_loop_bind  (needle0) (j) ((j + 1)) (1) (1)) X) ”
  &&  emp
)

noncomputable def critical_factorization_entail_wit_2_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle_len : Int) (p : Int) (k : Int) (j : Int) (max_suffix : Int) ,
forall (PreH1 : ((Znth (j + k) needle0 (0 : Int)) ≠ (Znth (max_suffix + k) needle0 (0 : Int)))) (PreH2 : ((Znth (j + k) needle0 (0 : Int)) >= (Znth (max_suffix + k) needle0 (0 : Int)))) (PreH3 : ((j + k) < needle_len)) (PreH4 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.first_loop_bind  (needle0) (max_suffix) (j) (k) (p)) X)) (PreH5 : (needle_len = n0)) (PreH6 : ((0 : Int) < needle_len)) (PreH7 : (needle_len <= INT_MAX)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= needle_len)) (PreH10 : ((0 : Int) < p)) (PreH11 : (p <= needle_len)) (PreH12 : ((0 : Int) < k)) (PreH13 : (k <= p)) (PreH14 : ((0 : Int) <= (max_suffix + 1))) (PreH15 : ((max_suffix + 1) <= j)) (PreH16 : (((p + max_suffix) + 1) <= needle_len)) (PreH17 : ((j + k) <= needle_len)) (PreH18 : ((0 : Int) <= (max_suffix + k))) (PreH19 : ((max_suffix + k) < needle_len)) ,
  ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.first_loop_bind  (needle0) (j) ((j + 1)) (1) (1)) X)

noncomputable def critical_factorization_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) (p : Int) (k : Int) (j : Int) (max_suffix : Int) ,
forall (PreH1 : ((j + k) >= needle_len)) (PreH2 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.first_loop_bind  (needle0) (max_suffix) (j) (k) (p)) X)) (PreH3 : (needle_len = n0)) (PreH4 : ((0 : Int) < needle_len)) (PreH5 : (needle_len <= INT_MAX)) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= needle_len)) (PreH8 : ((0 : Int) < p)) (PreH9 : (p <= needle_len)) (PreH10 : ((0 : Int) < k)) (PreH11 : (k <= p)) (PreH12 : ((0 : Int) <= (max_suffix + 1))) (PreH13 : ((max_suffix + 1) <= j)) (PreH14 : (((p + max_suffix) + 1) <= needle_len)) (PreH15 : ((j + k) <= needle_len)) (PreH16 : ((0 : Int) <= (max_suffix + k))) (PreH17 : ((max_suffix + k) < needle_len)) ,
  ((period) # Int |-> (p))
  ** (ucharArray.full needle needle_len needle0)
|--
  EX mp : Int,
  “ ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) ((-1)) ((0 : Int)) (1) (1) (max_suffix) (mp)) X) ” &&
  “ (needle_len = n0) ” &&
  “ ((0 : Int) < needle_len) ” &&
  “ (needle_len <= INT_MAX) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= needle_len) ” &&
  “ ((0 : Int) < 1) ” &&
  “ (1 <= needle_len) ” &&
  “ ((0 : Int) < 1) ” &&
  “ (1 <= 1) ” &&
  “ ((0 : Int) < mp) ” &&
  “ (mp <= needle_len) ” &&
  “ ((0 : Int) <= (max_suffix + 1)) ” &&
  “ ((max_suffix + 1) < needle_len) ” &&
  “ (((mp + max_suffix) + 1) <= needle_len) ” &&
  “ ((0 : Int) <= ((-1) + 1)) ” &&
  “ (((-1) + 1) <= (0 : Int)) ” &&
  “ (((1 + (-1)) + 1) <= needle_len) ” &&
  “ (((0 : Int) + 1) <= needle_len) ” &&
  “ ((0 : Int) <= ((-1) + 1)) ” &&
  “ (((-1) + 1) < needle_len) ”
  &&  ((period) # Int |-> (mp))
  ** (ucharArray.full needle needle_len needle0)
) ∨
(
forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle_len : Int) (p : Int) (k : Int) (j : Int) (max_suffix : Int) ,
forall (PreH1 : ((j + k) >= needle_len)) (PreH2 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.first_loop_bind  (needle0) (max_suffix) (j) (k) (p)) X)) (PreH3 : (needle_len = n0)) (PreH4 : ((0 : Int) < needle_len)) (PreH5 : (needle_len <= INT_MAX)) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= needle_len)) (PreH8 : ((0 : Int) < p)) (PreH9 : (p <= needle_len)) (PreH10 : ((0 : Int) < k)) (PreH11 : (k <= p)) (PreH12 : ((0 : Int) <= (max_suffix + 1))) (PreH13 : ((max_suffix + 1) <= j)) (PreH14 : (((p + max_suffix) + 1) <= needle_len)) (PreH15 : ((j + k) <= needle_len)) (PreH16 : ((0 : Int) <= (max_suffix + k))) (PreH17 : ((max_suffix + k) < needle_len)) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) ((-1)) ((0 : Int)) (1) (1) (max_suffix) (p)) X) ”
  &&  emp
)

noncomputable def critical_factorization_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle_len : Int) (p : Int) (k : Int) (j : Int) (max_suffix : Int) ,
forall (PreH1 : ((j + k) >= needle_len)) (PreH2 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.first_loop_bind  (needle0) (max_suffix) (j) (k) (p)) X)) (PreH3 : (needle_len = n0)) (PreH4 : ((0 : Int) < needle_len)) (PreH5 : (needle_len <= INT_MAX)) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= needle_len)) (PreH8 : ((0 : Int) < p)) (PreH9 : (p <= needle_len)) (PreH10 : ((0 : Int) < k)) (PreH11 : (k <= p)) (PreH12 : ((0 : Int) <= (max_suffix + 1))) (PreH13 : ((max_suffix + 1) <= j)) (PreH14 : (((p + max_suffix) + 1) <= needle_len)) (PreH15 : ((j + k) <= needle_len)) (PreH16 : ((0 : Int) <= (max_suffix + k))) (PreH17 : ((max_suffix + k) < needle_len)) ,
  ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) ((-1)) ((0 : Int)) (1) (1) (max_suffix) (p)) X)

noncomputable def critical_factorization_entail_wit_4_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) (mp : Int) (max_suffix : Int) (p : Int) (k : Int) (j : Int) (max_suffix_rev : Int) ,
forall (PreH1 : ((Znth (max_suffix_rev + k) needle0 (0 : Int)) < (Znth (j + k) needle0 (0 : Int)))) (PreH2 : ((j + k) < needle_len)) (PreH3 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X)) (PreH4 : (needle_len = n0)) (PreH5 : ((0 : Int) < needle_len)) (PreH6 : (needle_len <= INT_MAX)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= needle_len)) (PreH9 : ((0 : Int) < p)) (PreH10 : (p <= needle_len)) (PreH11 : ((0 : Int) < k)) (PreH12 : (k <= p)) (PreH13 : ((0 : Int) < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : ((0 : Int) <= (max_suffix + 1))) (PreH16 : ((max_suffix + 1) < needle_len)) (PreH17 : (((mp + max_suffix) + 1) <= needle_len)) (PreH18 : ((0 : Int) <= (max_suffix_rev + 1))) (PreH19 : ((max_suffix_rev + 1) <= j)) (PreH20 : (((p + max_suffix_rev) + 1) <= needle_len)) (PreH21 : ((j + k) <= needle_len)) (PreH22 : ((0 : Int) <= (max_suffix_rev + k))) (PreH23 : ((max_suffix_rev + k) < needle_len)) ,
  (ucharArray.full needle needle_len needle0)
  ** ((( &( "a" ) )) # UChar |-> ((Znth (j + k) needle0 (0 : Int))))
  ** ((( &( "b" ) )) # UChar |-> ((Znth (max_suffix_rev + k) needle0 (0 : Int))))
  ** ((period) # Int |-> (mp))
|--
  EX mp_2 : Int,
  “ ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) (max_suffix_rev) ((j + k)) (1) (((j + k) - max_suffix_rev)) (max_suffix) (mp_2)) X) ” &&
  “ (needle_len = n0) ” &&
  “ ((0 : Int) < needle_len) ” &&
  “ (needle_len <= INT_MAX) ” &&
  “ ((0 : Int) <= (j + k)) ” &&
  “ ((j + k) <= needle_len) ” &&
  “ ((0 : Int) < ((j + k) - max_suffix_rev)) ” &&
  “ (((j + k) - max_suffix_rev) <= needle_len) ” &&
  “ ((0 : Int) < 1) ” &&
  “ (1 <= ((j + k) - max_suffix_rev)) ” &&
  “ ((0 : Int) < mp_2) ” &&
  “ (mp_2 <= needle_len) ” &&
  “ ((0 : Int) <= (max_suffix + 1)) ” &&
  “ ((max_suffix + 1) < needle_len) ” &&
  “ (((mp_2 + max_suffix) + 1) <= needle_len) ” &&
  “ ((0 : Int) <= (max_suffix_rev + 1)) ” &&
  “ ((max_suffix_rev + 1) <= (j + k)) ” &&
  “ (((((j + k) - max_suffix_rev) + max_suffix_rev) + 1) <= needle_len) ” &&
  “ (((j + k) + 1) <= needle_len) ” &&
  “ ((0 : Int) <= (max_suffix_rev + 1)) ” &&
  “ ((max_suffix_rev + 1) < needle_len) ”
  &&  ((( &( "a" ) )) # UChar |->_)
  ** ((( &( "b" ) )) # UChar |->_)
  ** ((period) # Int |-> (mp_2))
  ** (ucharArray.full needle needle_len needle0)
) ∨
(
forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle_len : Int) (mp : Int) (max_suffix : Int) (p : Int) (k : Int) (j : Int) (max_suffix_rev : Int) ,
forall (PreH1 : ((Znth (max_suffix_rev + k) needle0 (0 : Int)) < (Znth (j + k) needle0 (0 : Int)))) (PreH2 : ((j + k) < needle_len)) (PreH3 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X)) (PreH4 : (needle_len = n0)) (PreH5 : ((0 : Int) < needle_len)) (PreH6 : (needle_len <= INT_MAX)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= needle_len)) (PreH9 : ((0 : Int) < p)) (PreH10 : (p <= needle_len)) (PreH11 : ((0 : Int) < k)) (PreH12 : (k <= p)) (PreH13 : ((0 : Int) < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : ((0 : Int) <= (max_suffix + 1))) (PreH16 : ((max_suffix + 1) < needle_len)) (PreH17 : (((mp + max_suffix) + 1) <= needle_len)) (PreH18 : ((0 : Int) <= (max_suffix_rev + 1))) (PreH19 : ((max_suffix_rev + 1) <= j)) (PreH20 : (((p + max_suffix_rev) + 1) <= needle_len)) (PreH21 : ((j + k) <= needle_len)) (PreH22 : ((0 : Int) <= (max_suffix_rev + k))) (PreH23 : ((max_suffix_rev + k) < needle_len)) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) (max_suffix_rev) ((j + k)) (1) (((j + k) - max_suffix_rev)) (max_suffix) (mp)) X) ”
  &&  emp
)

noncomputable def critical_factorization_entail_wit_4_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle_len : Int) (mp : Int) (max_suffix : Int) (p : Int) (k : Int) (j : Int) (max_suffix_rev : Int) ,
forall (PreH1 : ((Znth (max_suffix_rev + k) needle0 (0 : Int)) < (Znth (j + k) needle0 (0 : Int)))) (PreH2 : ((j + k) < needle_len)) (PreH3 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X)) (PreH4 : (needle_len = n0)) (PreH5 : ((0 : Int) < needle_len)) (PreH6 : (needle_len <= INT_MAX)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= needle_len)) (PreH9 : ((0 : Int) < p)) (PreH10 : (p <= needle_len)) (PreH11 : ((0 : Int) < k)) (PreH12 : (k <= p)) (PreH13 : ((0 : Int) < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : ((0 : Int) <= (max_suffix + 1))) (PreH16 : ((max_suffix + 1) < needle_len)) (PreH17 : (((mp + max_suffix) + 1) <= needle_len)) (PreH18 : ((0 : Int) <= (max_suffix_rev + 1))) (PreH19 : ((max_suffix_rev + 1) <= j)) (PreH20 : (((p + max_suffix_rev) + 1) <= needle_len)) (PreH21 : ((j + k) <= needle_len)) (PreH22 : ((0 : Int) <= (max_suffix_rev + k))) (PreH23 : ((max_suffix_rev + k) < needle_len)) ,
  ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) (max_suffix_rev) ((j + k)) (1) (((j + k) - max_suffix_rev)) (max_suffix) (mp)) X)

noncomputable def critical_factorization_entail_wit_4_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) (mp : Int) (max_suffix : Int) (p : Int) (k : Int) (j : Int) (max_suffix_rev : Int) ,
forall (PreH1 : (k ≠ p)) (PreH2 : ((Znth (j + k) needle0 (0 : Int)) = (Znth (max_suffix_rev + k) needle0 (0 : Int)))) (PreH3 : ((Znth (max_suffix_rev + k) needle0 (0 : Int)) >= (Znth (j + k) needle0 (0 : Int)))) (PreH4 : ((j + k) < needle_len)) (PreH5 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X)) (PreH6 : (needle_len = n0)) (PreH7 : ((0 : Int) < needle_len)) (PreH8 : (needle_len <= INT_MAX)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= needle_len)) (PreH11 : ((0 : Int) < p)) (PreH12 : (p <= needle_len)) (PreH13 : ((0 : Int) < k)) (PreH14 : (k <= p)) (PreH15 : ((0 : Int) < mp)) (PreH16 : (mp <= needle_len)) (PreH17 : ((0 : Int) <= (max_suffix + 1))) (PreH18 : ((max_suffix + 1) < needle_len)) (PreH19 : (((mp + max_suffix) + 1) <= needle_len)) (PreH20 : ((0 : Int) <= (max_suffix_rev + 1))) (PreH21 : ((max_suffix_rev + 1) <= j)) (PreH22 : (((p + max_suffix_rev) + 1) <= needle_len)) (PreH23 : ((j + k) <= needle_len)) (PreH24 : ((0 : Int) <= (max_suffix_rev + k))) (PreH25 : ((max_suffix_rev + k) < needle_len)) ,
  (ucharArray.full needle needle_len needle0)
  ** ((( &( "a" ) )) # UChar |-> ((Znth (j + k) needle0 (0 : Int))))
  ** ((( &( "b" ) )) # UChar |-> ((Znth (max_suffix_rev + k) needle0 (0 : Int))))
  ** ((period) # Int |-> (mp))
|--
  EX mp_2 : Int,
  “ ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) (max_suffix_rev) (j) ((k + 1)) (p) (max_suffix) (mp_2)) X) ” &&
  “ (needle_len = n0) ” &&
  “ ((0 : Int) < needle_len) ” &&
  “ (needle_len <= INT_MAX) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= needle_len) ” &&
  “ ((0 : Int) < p) ” &&
  “ (p <= needle_len) ” &&
  “ ((0 : Int) < (k + 1)) ” &&
  “ ((k + 1) <= p) ” &&
  “ ((0 : Int) < mp_2) ” &&
  “ (mp_2 <= needle_len) ” &&
  “ ((0 : Int) <= (max_suffix + 1)) ” &&
  “ ((max_suffix + 1) < needle_len) ” &&
  “ (((mp_2 + max_suffix) + 1) <= needle_len) ” &&
  “ ((0 : Int) <= (max_suffix_rev + 1)) ” &&
  “ ((max_suffix_rev + 1) <= j) ” &&
  “ (((p + max_suffix_rev) + 1) <= needle_len) ” &&
  “ ((j + (k + 1)) <= needle_len) ” &&
  “ ((0 : Int) <= (max_suffix_rev + (k + 1))) ” &&
  “ ((max_suffix_rev + (k + 1)) < needle_len) ”
  &&  ((( &( "a" ) )) # UChar |->_)
  ** ((( &( "b" ) )) # UChar |->_)
  ** ((period) # Int |-> (mp_2))
  ** (ucharArray.full needle needle_len needle0)
) ∨
(
forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle_len : Int) (mp : Int) (max_suffix : Int) (p : Int) (k : Int) (j : Int) (max_suffix_rev : Int) ,
forall (PreH1 : (k ≠ p)) (PreH2 : ((Znth (j + k) needle0 (0 : Int)) = (Znth (max_suffix_rev + k) needle0 (0 : Int)))) (PreH3 : ((Znth (max_suffix_rev + k) needle0 (0 : Int)) >= (Znth (j + k) needle0 (0 : Int)))) (PreH4 : ((j + k) < needle_len)) (PreH5 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X)) (PreH6 : (needle_len = n0)) (PreH7 : ((0 : Int) < needle_len)) (PreH8 : (needle_len <= INT_MAX)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= needle_len)) (PreH11 : ((0 : Int) < p)) (PreH12 : (p <= needle_len)) (PreH13 : ((0 : Int) < k)) (PreH14 : (k <= p)) (PreH15 : ((0 : Int) < mp)) (PreH16 : (mp <= needle_len)) (PreH17 : ((0 : Int) <= (max_suffix + 1))) (PreH18 : ((max_suffix + 1) < needle_len)) (PreH19 : (((mp + max_suffix) + 1) <= needle_len)) (PreH20 : ((0 : Int) <= (max_suffix_rev + 1))) (PreH21 : ((max_suffix_rev + 1) <= j)) (PreH22 : (((p + max_suffix_rev) + 1) <= needle_len)) (PreH23 : ((j + k) <= needle_len)) (PreH24 : ((0 : Int) <= (max_suffix_rev + k))) (PreH25 : ((max_suffix_rev + k) < needle_len)) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) (max_suffix_rev) (j) ((k + 1)) (p) (max_suffix) (mp)) X) ”
  &&  emp
)

noncomputable def critical_factorization_entail_wit_4_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle_len : Int) (mp : Int) (max_suffix : Int) (p : Int) (k : Int) (j : Int) (max_suffix_rev : Int) ,
forall (PreH1 : (k ≠ p)) (PreH2 : ((Znth (j + k) needle0 (0 : Int)) = (Znth (max_suffix_rev + k) needle0 (0 : Int)))) (PreH3 : ((Znth (max_suffix_rev + k) needle0 (0 : Int)) >= (Znth (j + k) needle0 (0 : Int)))) (PreH4 : ((j + k) < needle_len)) (PreH5 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X)) (PreH6 : (needle_len = n0)) (PreH7 : ((0 : Int) < needle_len)) (PreH8 : (needle_len <= INT_MAX)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= needle_len)) (PreH11 : ((0 : Int) < p)) (PreH12 : (p <= needle_len)) (PreH13 : ((0 : Int) < k)) (PreH14 : (k <= p)) (PreH15 : ((0 : Int) < mp)) (PreH16 : (mp <= needle_len)) (PreH17 : ((0 : Int) <= (max_suffix + 1))) (PreH18 : ((max_suffix + 1) < needle_len)) (PreH19 : (((mp + max_suffix) + 1) <= needle_len)) (PreH20 : ((0 : Int) <= (max_suffix_rev + 1))) (PreH21 : ((max_suffix_rev + 1) <= j)) (PreH22 : (((p + max_suffix_rev) + 1) <= needle_len)) (PreH23 : ((j + k) <= needle_len)) (PreH24 : ((0 : Int) <= (max_suffix_rev + k))) (PreH25 : ((max_suffix_rev + k) < needle_len)) ,
  ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) (max_suffix_rev) (j) ((k + 1)) (p) (max_suffix) (mp)) X)

noncomputable def critical_factorization_entail_wit_4_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) (mp : Int) (max_suffix : Int) (p : Int) (k : Int) (j : Int) (max_suffix_rev : Int) ,
forall (PreH1 : (k = p)) (PreH2 : ((Znth (j + k) needle0 (0 : Int)) = (Znth (max_suffix_rev + k) needle0 (0 : Int)))) (PreH3 : ((Znth (max_suffix_rev + k) needle0 (0 : Int)) >= (Znth (j + k) needle0 (0 : Int)))) (PreH4 : ((j + k) < needle_len)) (PreH5 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X)) (PreH6 : (needle_len = n0)) (PreH7 : ((0 : Int) < needle_len)) (PreH8 : (needle_len <= INT_MAX)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= needle_len)) (PreH11 : ((0 : Int) < p)) (PreH12 : (p <= needle_len)) (PreH13 : ((0 : Int) < k)) (PreH14 : (k <= p)) (PreH15 : ((0 : Int) < mp)) (PreH16 : (mp <= needle_len)) (PreH17 : ((0 : Int) <= (max_suffix + 1))) (PreH18 : ((max_suffix + 1) < needle_len)) (PreH19 : (((mp + max_suffix) + 1) <= needle_len)) (PreH20 : ((0 : Int) <= (max_suffix_rev + 1))) (PreH21 : ((max_suffix_rev + 1) <= j)) (PreH22 : (((p + max_suffix_rev) + 1) <= needle_len)) (PreH23 : ((j + k) <= needle_len)) (PreH24 : ((0 : Int) <= (max_suffix_rev + k))) (PreH25 : ((max_suffix_rev + k) < needle_len)) ,
  (ucharArray.full needle needle_len needle0)
  ** ((( &( "a" ) )) # UChar |-> ((Znth (j + k) needle0 (0 : Int))))
  ** ((( &( "b" ) )) # UChar |-> ((Znth (max_suffix_rev + k) needle0 (0 : Int))))
  ** ((period) # Int |-> (mp))
|--
  EX mp_2 : Int,
  “ ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) (max_suffix_rev) ((j + p)) (1) (p) (max_suffix) (mp_2)) X) ” &&
  “ (needle_len = n0) ” &&
  “ ((0 : Int) < needle_len) ” &&
  “ (needle_len <= INT_MAX) ” &&
  “ ((0 : Int) <= (j + p)) ” &&
  “ ((j + p) <= needle_len) ” &&
  “ ((0 : Int) < p) ” &&
  “ (p <= needle_len) ” &&
  “ ((0 : Int) < 1) ” &&
  “ (1 <= p) ” &&
  “ ((0 : Int) < mp_2) ” &&
  “ (mp_2 <= needle_len) ” &&
  “ ((0 : Int) <= (max_suffix + 1)) ” &&
  “ ((max_suffix + 1) < needle_len) ” &&
  “ (((mp_2 + max_suffix) + 1) <= needle_len) ” &&
  “ ((0 : Int) <= (max_suffix_rev + 1)) ” &&
  “ ((max_suffix_rev + 1) <= (j + p)) ” &&
  “ (((p + max_suffix_rev) + 1) <= needle_len) ” &&
  “ (((j + p) + 1) <= needle_len) ” &&
  “ ((0 : Int) <= (max_suffix_rev + 1)) ” &&
  “ ((max_suffix_rev + 1) < needle_len) ”
  &&  ((( &( "a" ) )) # UChar |->_)
  ** ((( &( "b" ) )) # UChar |->_)
  ** ((period) # Int |-> (mp_2))
  ** (ucharArray.full needle needle_len needle0)
) ∨
(
forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle_len : Int) (mp : Int) (max_suffix : Int) (p : Int) (k : Int) (j : Int) (max_suffix_rev : Int) ,
forall (PreH1 : (k = p)) (PreH2 : ((Znth (j + k) needle0 (0 : Int)) = (Znth (max_suffix_rev + k) needle0 (0 : Int)))) (PreH3 : ((Znth (max_suffix_rev + k) needle0 (0 : Int)) >= (Znth (j + k) needle0 (0 : Int)))) (PreH4 : ((j + k) < needle_len)) (PreH5 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X)) (PreH6 : (needle_len = n0)) (PreH7 : ((0 : Int) < needle_len)) (PreH8 : (needle_len <= INT_MAX)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= needle_len)) (PreH11 : ((0 : Int) < p)) (PreH12 : (p <= needle_len)) (PreH13 : ((0 : Int) < k)) (PreH14 : (k <= p)) (PreH15 : ((0 : Int) < mp)) (PreH16 : (mp <= needle_len)) (PreH17 : ((0 : Int) <= (max_suffix + 1))) (PreH18 : ((max_suffix + 1) < needle_len)) (PreH19 : (((mp + max_suffix) + 1) <= needle_len)) (PreH20 : ((0 : Int) <= (max_suffix_rev + 1))) (PreH21 : ((max_suffix_rev + 1) <= j)) (PreH22 : (((p + max_suffix_rev) + 1) <= needle_len)) (PreH23 : ((j + k) <= needle_len)) (PreH24 : ((0 : Int) <= (max_suffix_rev + k))) (PreH25 : ((max_suffix_rev + k) < needle_len)) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) (max_suffix_rev) ((j + p)) (1) (p) (max_suffix) (mp)) X) ”
  &&  emp
)

noncomputable def critical_factorization_entail_wit_4_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle_len : Int) (mp : Int) (max_suffix : Int) (p : Int) (k : Int) (j : Int) (max_suffix_rev : Int) ,
forall (PreH1 : (k = p)) (PreH2 : ((Znth (j + k) needle0 (0 : Int)) = (Znth (max_suffix_rev + k) needle0 (0 : Int)))) (PreH3 : ((Znth (max_suffix_rev + k) needle0 (0 : Int)) >= (Znth (j + k) needle0 (0 : Int)))) (PreH4 : ((j + k) < needle_len)) (PreH5 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X)) (PreH6 : (needle_len = n0)) (PreH7 : ((0 : Int) < needle_len)) (PreH8 : (needle_len <= INT_MAX)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= needle_len)) (PreH11 : ((0 : Int) < p)) (PreH12 : (p <= needle_len)) (PreH13 : ((0 : Int) < k)) (PreH14 : (k <= p)) (PreH15 : ((0 : Int) < mp)) (PreH16 : (mp <= needle_len)) (PreH17 : ((0 : Int) <= (max_suffix + 1))) (PreH18 : ((max_suffix + 1) < needle_len)) (PreH19 : (((mp + max_suffix) + 1) <= needle_len)) (PreH20 : ((0 : Int) <= (max_suffix_rev + 1))) (PreH21 : ((max_suffix_rev + 1) <= j)) (PreH22 : (((p + max_suffix_rev) + 1) <= needle_len)) (PreH23 : ((j + k) <= needle_len)) (PreH24 : ((0 : Int) <= (max_suffix_rev + k))) (PreH25 : ((max_suffix_rev + k) < needle_len)) ,
  ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) (max_suffix_rev) ((j + p)) (1) (p) (max_suffix) (mp)) X)

noncomputable def critical_factorization_entail_wit_4_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) (mp : Int) (max_suffix : Int) (p : Int) (k : Int) (j : Int) (max_suffix_rev : Int) ,
forall (PreH1 : ((Znth (j + k) needle0 (0 : Int)) ≠ (Znth (max_suffix_rev + k) needle0 (0 : Int)))) (PreH2 : ((Znth (max_suffix_rev + k) needle0 (0 : Int)) >= (Znth (j + k) needle0 (0 : Int)))) (PreH3 : ((j + k) < needle_len)) (PreH4 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X)) (PreH5 : (needle_len = n0)) (PreH6 : ((0 : Int) < needle_len)) (PreH7 : (needle_len <= INT_MAX)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= needle_len)) (PreH10 : ((0 : Int) < p)) (PreH11 : (p <= needle_len)) (PreH12 : ((0 : Int) < k)) (PreH13 : (k <= p)) (PreH14 : ((0 : Int) < mp)) (PreH15 : (mp <= needle_len)) (PreH16 : ((0 : Int) <= (max_suffix + 1))) (PreH17 : ((max_suffix + 1) < needle_len)) (PreH18 : (((mp + max_suffix) + 1) <= needle_len)) (PreH19 : ((0 : Int) <= (max_suffix_rev + 1))) (PreH20 : ((max_suffix_rev + 1) <= j)) (PreH21 : (((p + max_suffix_rev) + 1) <= needle_len)) (PreH22 : ((j + k) <= needle_len)) (PreH23 : ((0 : Int) <= (max_suffix_rev + k))) (PreH24 : ((max_suffix_rev + k) < needle_len)) ,
  (ucharArray.full needle needle_len needle0)
  ** ((( &( "a" ) )) # UChar |-> ((Znth (j + k) needle0 (0 : Int))))
  ** ((( &( "b" ) )) # UChar |-> ((Znth (max_suffix_rev + k) needle0 (0 : Int))))
  ** ((period) # Int |-> (mp))
|--
  EX mp_2 : Int,
  “ ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) (j) ((j + 1)) (1) (1) (max_suffix) (mp_2)) X) ” &&
  “ (needle_len = n0) ” &&
  “ ((0 : Int) < needle_len) ” &&
  “ (needle_len <= INT_MAX) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= needle_len) ” &&
  “ ((0 : Int) < 1) ” &&
  “ (1 <= needle_len) ” &&
  “ ((0 : Int) < 1) ” &&
  “ (1 <= 1) ” &&
  “ ((0 : Int) < mp_2) ” &&
  “ (mp_2 <= needle_len) ” &&
  “ ((0 : Int) <= (max_suffix + 1)) ” &&
  “ ((max_suffix + 1) < needle_len) ” &&
  “ (((mp_2 + max_suffix) + 1) <= needle_len) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= (j + 1)) ” &&
  “ (((1 + j) + 1) <= needle_len) ” &&
  “ (((j + 1) + 1) <= needle_len) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) < needle_len) ”
  &&  ((( &( "a" ) )) # UChar |->_)
  ** ((( &( "b" ) )) # UChar |->_)
  ** ((period) # Int |-> (mp_2))
  ** (ucharArray.full needle needle_len needle0)
) ∨
(
forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle_len : Int) (mp : Int) (max_suffix : Int) (p : Int) (k : Int) (j : Int) (max_suffix_rev : Int) ,
forall (PreH1 : ((Znth (j + k) needle0 (0 : Int)) ≠ (Znth (max_suffix_rev + k) needle0 (0 : Int)))) (PreH2 : ((Znth (max_suffix_rev + k) needle0 (0 : Int)) >= (Znth (j + k) needle0 (0 : Int)))) (PreH3 : ((j + k) < needle_len)) (PreH4 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X)) (PreH5 : (needle_len = n0)) (PreH6 : ((0 : Int) < needle_len)) (PreH7 : (needle_len <= INT_MAX)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= needle_len)) (PreH10 : ((0 : Int) < p)) (PreH11 : (p <= needle_len)) (PreH12 : ((0 : Int) < k)) (PreH13 : (k <= p)) (PreH14 : ((0 : Int) < mp)) (PreH15 : (mp <= needle_len)) (PreH16 : ((0 : Int) <= (max_suffix + 1))) (PreH17 : ((max_suffix + 1) < needle_len)) (PreH18 : (((mp + max_suffix) + 1) <= needle_len)) (PreH19 : ((0 : Int) <= (max_suffix_rev + 1))) (PreH20 : ((max_suffix_rev + 1) <= j)) (PreH21 : (((p + max_suffix_rev) + 1) <= needle_len)) (PreH22 : ((j + k) <= needle_len)) (PreH23 : ((0 : Int) <= (max_suffix_rev + k))) (PreH24 : ((max_suffix_rev + k) < needle_len)) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) (j) ((j + 1)) (1) (1) (max_suffix) (mp)) X) ”
  &&  emp
)

noncomputable def critical_factorization_entail_wit_4_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle_len : Int) (mp : Int) (max_suffix : Int) (p : Int) (k : Int) (j : Int) (max_suffix_rev : Int) ,
forall (PreH1 : ((Znth (j + k) needle0 (0 : Int)) ≠ (Znth (max_suffix_rev + k) needle0 (0 : Int)))) (PreH2 : ((Znth (max_suffix_rev + k) needle0 (0 : Int)) >= (Znth (j + k) needle0 (0 : Int)))) (PreH3 : ((j + k) < needle_len)) (PreH4 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X)) (PreH5 : (needle_len = n0)) (PreH6 : ((0 : Int) < needle_len)) (PreH7 : (needle_len <= INT_MAX)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= needle_len)) (PreH10 : ((0 : Int) < p)) (PreH11 : (p <= needle_len)) (PreH12 : ((0 : Int) < k)) (PreH13 : (k <= p)) (PreH14 : ((0 : Int) < mp)) (PreH15 : (mp <= needle_len)) (PreH16 : ((0 : Int) <= (max_suffix + 1))) (PreH17 : ((max_suffix + 1) < needle_len)) (PreH18 : (((mp + max_suffix) + 1) <= needle_len)) (PreH19 : ((0 : Int) <= (max_suffix_rev + 1))) (PreH20 : ((max_suffix_rev + 1) <= j)) (PreH21 : (((p + max_suffix_rev) + 1) <= needle_len)) (PreH22 : ((j + k) <= needle_len)) (PreH23 : ((0 : Int) <= (max_suffix_rev + k))) (PreH24 : ((max_suffix_rev + k) < needle_len)) ,
  ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) (j) ((j + 1)) (1) (1) (max_suffix) (mp)) X)

noncomputable def critical_factorization_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) (mp : Int) (max_suffix : Int) (p : Int) (k : Int) (j : Int) (max_suffix_rev : Int) ,
forall (PreH1 : ((max_suffix_rev + 1) >= (max_suffix + 1))) (PreH2 : ((j + k) >= needle_len)) (PreH3 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X)) (PreH4 : (needle_len = n0)) (PreH5 : ((0 : Int) < needle_len)) (PreH6 : (needle_len <= INT_MAX)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= needle_len)) (PreH9 : ((0 : Int) < p)) (PreH10 : (p <= needle_len)) (PreH11 : ((0 : Int) < k)) (PreH12 : (k <= p)) (PreH13 : ((0 : Int) < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : ((0 : Int) <= (max_suffix + 1))) (PreH16 : ((max_suffix + 1) < needle_len)) (PreH17 : (((mp + max_suffix) + 1) <= needle_len)) (PreH18 : ((0 : Int) <= (max_suffix_rev + 1))) (PreH19 : ((max_suffix_rev + 1) <= j)) (PreH20 : (((p + max_suffix_rev) + 1) <= needle_len)) (PreH21 : ((j + k) <= needle_len)) (PreH22 : ((0 : Int) <= (max_suffix_rev + k))) (PreH23 : ((max_suffix_rev + k) < needle_len)) ,
  ((period) # Int |-> (p))
  ** (ucharArray.full needle needle_len needle0)
|--
  EX mp_2 : Int,
  “ ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.MonadErr.ret Unit (Int × Int)) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) ((max_suffix_rev + 1)) (mp_2)))) X) ” &&
  “ ((0 : Int) < mp_2) ” &&
  “ (mp_2 <= needle_len) ” &&
  “ ((0 : Int) <= (max_suffix_rev + 1)) ” &&
  “ ((max_suffix_rev + 1) < needle_len) ” &&
  “ ((mp_2 + (max_suffix_rev + 1)) <= needle_len) ”
  &&  (ucharArray.full needle needle_len needle0)
  ** ((period) # Int |-> (mp_2))
) ∨
(
forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle_len : Int) (mp : Int) (max_suffix : Int) (p : Int) (k : Int) (j : Int) (max_suffix_rev : Int) ,
forall (PreH1 : ((max_suffix_rev + 1) >= (max_suffix + 1))) (PreH2 : ((j + k) >= needle_len)) (PreH3 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X)) (PreH4 : (needle_len = n0)) (PreH5 : ((0 : Int) < needle_len)) (PreH6 : (needle_len <= INT_MAX)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= needle_len)) (PreH9 : ((0 : Int) < p)) (PreH10 : (p <= needle_len)) (PreH11 : ((0 : Int) < k)) (PreH12 : (k <= p)) (PreH13 : ((0 : Int) < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : ((0 : Int) <= (max_suffix + 1))) (PreH16 : ((max_suffix + 1) < needle_len)) (PreH17 : (((mp + max_suffix) + 1) <= needle_len)) (PreH18 : ((0 : Int) <= (max_suffix_rev + 1))) (PreH19 : ((max_suffix_rev + 1) <= j)) (PreH20 : (((p + max_suffix_rev) + 1) <= needle_len)) (PreH21 : ((j + k) <= needle_len)) (PreH22 : ((0 : Int) <= (max_suffix_rev + k))) (PreH23 : ((max_suffix_rev + k) < needle_len)) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.MonadErr.ret Unit (Int × Int)) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) ((max_suffix_rev + 1)) (p)))) X) ”
  &&  emp
)

noncomputable def critical_factorization_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle_len : Int) (mp : Int) (max_suffix : Int) (p : Int) (k : Int) (j : Int) (max_suffix_rev : Int) ,
forall (PreH1 : ((max_suffix_rev + 1) >= (max_suffix + 1))) (PreH2 : ((j + k) >= needle_len)) (PreH3 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X)) (PreH4 : (needle_len = n0)) (PreH5 : ((0 : Int) < needle_len)) (PreH6 : (needle_len <= INT_MAX)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= needle_len)) (PreH9 : ((0 : Int) < p)) (PreH10 : (p <= needle_len)) (PreH11 : ((0 : Int) < k)) (PreH12 : (k <= p)) (PreH13 : ((0 : Int) < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : ((0 : Int) <= (max_suffix + 1))) (PreH16 : ((max_suffix + 1) < needle_len)) (PreH17 : (((mp + max_suffix) + 1) <= needle_len)) (PreH18 : ((0 : Int) <= (max_suffix_rev + 1))) (PreH19 : ((max_suffix_rev + 1) <= j)) (PreH20 : (((p + max_suffix_rev) + 1) <= needle_len)) (PreH21 : ((j + k) <= needle_len)) (PreH22 : ((0 : Int) <= (max_suffix_rev + k))) (PreH23 : ((max_suffix_rev + k) < needle_len)) ,
  ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.MonadErr.ret Unit (Int × Int)) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) ((max_suffix_rev + 1)) (p)))) X)

noncomputable def critical_factorization_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) (mp : Int) (max_suffix : Int) (p : Int) (k : Int) (j : Int) (max_suffix_rev : Int) ,
forall (PreH1 : ((max_suffix_rev + 1) < (max_suffix + 1))) (PreH2 : ((j + k) >= needle_len)) (PreH3 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X)) (PreH4 : (needle_len = n0)) (PreH5 : ((0 : Int) < needle_len)) (PreH6 : (needle_len <= INT_MAX)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= needle_len)) (PreH9 : ((0 : Int) < p)) (PreH10 : (p <= needle_len)) (PreH11 : ((0 : Int) < k)) (PreH12 : (k <= p)) (PreH13 : ((0 : Int) < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : ((0 : Int) <= (max_suffix + 1))) (PreH16 : ((max_suffix + 1) < needle_len)) (PreH17 : (((mp + max_suffix) + 1) <= needle_len)) (PreH18 : ((0 : Int) <= (max_suffix_rev + 1))) (PreH19 : ((max_suffix_rev + 1) <= j)) (PreH20 : (((p + max_suffix_rev) + 1) <= needle_len)) (PreH21 : ((j + k) <= needle_len)) (PreH22 : ((0 : Int) <= (max_suffix_rev + k))) (PreH23 : ((max_suffix_rev + k) < needle_len)) ,
  ((period) # Int |-> (mp))
  ** (ucharArray.full needle needle_len needle0)
|--
  EX mp_2 : Int,
  “ ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.MonadErr.ret Unit (Int × Int)) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) ((max_suffix + 1)) (mp_2)))) X) ” &&
  “ ((0 : Int) < mp_2) ” &&
  “ (mp_2 <= needle_len) ” &&
  “ ((0 : Int) <= (max_suffix + 1)) ” &&
  “ ((max_suffix + 1) < needle_len) ” &&
  “ ((mp_2 + (max_suffix + 1)) <= needle_len) ”
  &&  (ucharArray.full needle needle_len needle0)
  ** ((period) # Int |-> (mp_2))
) ∨
(
forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle_len : Int) (mp : Int) (max_suffix : Int) (p : Int) (k : Int) (j : Int) (max_suffix_rev : Int) ,
forall (PreH1 : ((max_suffix_rev + 1) < (max_suffix + 1))) (PreH2 : ((j + k) >= needle_len)) (PreH3 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X)) (PreH4 : (needle_len = n0)) (PreH5 : ((0 : Int) < needle_len)) (PreH6 : (needle_len <= INT_MAX)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= needle_len)) (PreH9 : ((0 : Int) < p)) (PreH10 : (p <= needle_len)) (PreH11 : ((0 : Int) < k)) (PreH12 : (k <= p)) (PreH13 : ((0 : Int) < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : ((0 : Int) <= (max_suffix + 1))) (PreH16 : ((max_suffix + 1) < needle_len)) (PreH17 : (((mp + max_suffix) + 1) <= needle_len)) (PreH18 : ((0 : Int) <= (max_suffix_rev + 1))) (PreH19 : ((max_suffix_rev + 1) <= j)) (PreH20 : (((p + max_suffix_rev) + 1) <= needle_len)) (PreH21 : ((j + k) <= needle_len)) (PreH22 : ((0 : Int) <= (max_suffix_rev + k))) (PreH23 : ((max_suffix_rev + k) < needle_len)) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.MonadErr.ret Unit (Int × Int)) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) ((max_suffix + 1)) (mp)))) X) ”
  &&  emp
)

noncomputable def critical_factorization_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle_len : Int) (mp : Int) (max_suffix : Int) (p : Int) (k : Int) (j : Int) (max_suffix_rev : Int) ,
forall (PreH1 : ((max_suffix_rev + 1) < (max_suffix + 1))) (PreH2 : ((j + k) >= needle_len)) (PreH3 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X)) (PreH4 : (needle_len = n0)) (PreH5 : ((0 : Int) < needle_len)) (PreH6 : (needle_len <= INT_MAX)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= needle_len)) (PreH9 : ((0 : Int) < p)) (PreH10 : (p <= needle_len)) (PreH11 : ((0 : Int) < k)) (PreH12 : (k <= p)) (PreH13 : ((0 : Int) < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : ((0 : Int) <= (max_suffix + 1))) (PreH16 : ((max_suffix + 1) < needle_len)) (PreH17 : (((mp + max_suffix) + 1) <= needle_len)) (PreH18 : ((0 : Int) <= (max_suffix_rev + 1))) (PreH19 : ((max_suffix_rev + 1) <= j)) (PreH20 : (((p + max_suffix_rev) + 1) <= needle_len)) (PreH21 : ((j + k) <= needle_len)) (PreH22 : ((0 : Int) <= (max_suffix_rev + k))) (PreH23 : ((max_suffix_rev + k) < needle_len)) ,
  ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.MonadErr.ret Unit (Int × Int)) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) ((max_suffix + 1)) (mp)))) X)

noncomputable def critical_factorization_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) (p : Int) (k : Int) (j : Int) (max_suffix : Int) ,
forall (PreH1 : ((j + k) < needle_len)) (PreH2 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.first_loop_bind  (needle0) (max_suffix) (j) (k) (p)) X)) (PreH3 : (needle_len = n0)) (PreH4 : ((0 : Int) < needle_len)) (PreH5 : (needle_len <= INT_MAX)) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= needle_len)) (PreH8 : ((0 : Int) < p)) (PreH9 : (p <= needle_len)) (PreH10 : ((0 : Int) < k)) (PreH11 : (k <= p)) (PreH12 : ((0 : Int) <= (max_suffix + 1))) (PreH13 : ((max_suffix + 1) <= j)) (PreH14 : (((p + max_suffix) + 1) <= needle_len)) (PreH15 : ((j + k) <= needle_len)) (PreH16 : ((0 : Int) <= (max_suffix + k))) (PreH17 : ((max_suffix + k) < needle_len)) ,
  ((period) # Int |->_)
  ** (ucharArray.full needle needle_len needle0)
|--
  “ ((j + k) < needle_len) ” &&
  “ ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.first_loop_bind  (needle0) (max_suffix) (j) (k) (p)) X) ” &&
  “ (needle_len = n0) ” &&
  “ ((0 : Int) < needle_len) ” &&
  “ (needle_len <= INT_MAX) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= needle_len) ” &&
  “ ((0 : Int) < p) ” &&
  “ (p <= needle_len) ” &&
  “ ((0 : Int) < k) ” &&
  “ (k <= p) ” &&
  “ ((0 : Int) <= (max_suffix + 1)) ” &&
  “ ((max_suffix + 1) <= j) ” &&
  “ (((p + max_suffix) + 1) <= needle_len) ” &&
  “ ((j + k) <= needle_len) ” &&
  “ ((0 : Int) <= (max_suffix + k)) ” &&
  “ ((max_suffix + k) < needle_len) ”
  &&  (((needle + ((j + k) * sizeof(UCHAR)))) # UChar |-> ((Znth (j + k) needle0 (0 : Int))))
  ** (ucharArray.missing_i needle (j + k) (0 : Int) needle_len needle0)
  ** ((period) # Int |->_)

noncomputable def critical_factorization_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) (p : Int) (k : Int) (j : Int) (max_suffix : Int) ,
forall (PreH1 : ((j + k) < needle_len)) (PreH2 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.first_loop_bind  (needle0) (max_suffix) (j) (k) (p)) X)) (PreH3 : (needle_len = n0)) (PreH4 : ((0 : Int) < needle_len)) (PreH5 : (needle_len <= INT_MAX)) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= needle_len)) (PreH8 : ((0 : Int) < p)) (PreH9 : (p <= needle_len)) (PreH10 : ((0 : Int) < k)) (PreH11 : (k <= p)) (PreH12 : ((0 : Int) <= (max_suffix + 1))) (PreH13 : ((max_suffix + 1) <= j)) (PreH14 : (((p + max_suffix) + 1) <= needle_len)) (PreH15 : ((j + k) <= needle_len)) (PreH16 : ((0 : Int) <= (max_suffix + k))) (PreH17 : ((max_suffix + k) < needle_len)) ,
  (ucharArray.full needle needle_len needle0)
  ** ((period) # Int |->_)
|--
  “ ((j + k) < needle_len) ” &&
  “ ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.first_loop_bind  (needle0) (max_suffix) (j) (k) (p)) X) ” &&
  “ (needle_len = n0) ” &&
  “ ((0 : Int) < needle_len) ” &&
  “ (needle_len <= INT_MAX) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= needle_len) ” &&
  “ ((0 : Int) < p) ” &&
  “ (p <= needle_len) ” &&
  “ ((0 : Int) < k) ” &&
  “ (k <= p) ” &&
  “ ((0 : Int) <= (max_suffix + 1)) ” &&
  “ ((max_suffix + 1) <= j) ” &&
  “ (((p + max_suffix) + 1) <= needle_len) ” &&
  “ ((j + k) <= needle_len) ” &&
  “ ((0 : Int) <= (max_suffix + k)) ” &&
  “ ((max_suffix + k) < needle_len) ”
  &&  (((needle + ((max_suffix + k) * sizeof(UCHAR)))) # UChar |-> ((Znth (max_suffix + k) needle0 (0 : Int))))
  ** (ucharArray.missing_i needle (max_suffix + k) (0 : Int) needle_len needle0)
  ** ((period) # Int |->_)

noncomputable def critical_factorization_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) (mp : Int) (max_suffix : Int) (p : Int) (k : Int) (j : Int) (max_suffix_rev : Int) ,
forall (PreH1 : ((j + k) < needle_len)) (PreH2 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X)) (PreH3 : (needle_len = n0)) (PreH4 : ((0 : Int) < needle_len)) (PreH5 : (needle_len <= INT_MAX)) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= needle_len)) (PreH8 : ((0 : Int) < p)) (PreH9 : (p <= needle_len)) (PreH10 : ((0 : Int) < k)) (PreH11 : (k <= p)) (PreH12 : ((0 : Int) < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : ((0 : Int) <= (max_suffix + 1))) (PreH15 : ((max_suffix + 1) < needle_len)) (PreH16 : (((mp + max_suffix) + 1) <= needle_len)) (PreH17 : ((0 : Int) <= (max_suffix_rev + 1))) (PreH18 : ((max_suffix_rev + 1) <= j)) (PreH19 : (((p + max_suffix_rev) + 1) <= needle_len)) (PreH20 : ((j + k) <= needle_len)) (PreH21 : ((0 : Int) <= (max_suffix_rev + k))) (PreH22 : ((max_suffix_rev + k) < needle_len)) ,
  ((period) # Int |-> (mp))
  ** (ucharArray.full needle needle_len needle0)
|--
  “ ((j + k) < needle_len) ” &&
  “ ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X) ” &&
  “ (needle_len = n0) ” &&
  “ ((0 : Int) < needle_len) ” &&
  “ (needle_len <= INT_MAX) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= needle_len) ” &&
  “ ((0 : Int) < p) ” &&
  “ (p <= needle_len) ” &&
  “ ((0 : Int) < k) ” &&
  “ (k <= p) ” &&
  “ ((0 : Int) < mp) ” &&
  “ (mp <= needle_len) ” &&
  “ ((0 : Int) <= (max_suffix + 1)) ” &&
  “ ((max_suffix + 1) < needle_len) ” &&
  “ (((mp + max_suffix) + 1) <= needle_len) ” &&
  “ ((0 : Int) <= (max_suffix_rev + 1)) ” &&
  “ ((max_suffix_rev + 1) <= j) ” &&
  “ (((p + max_suffix_rev) + 1) <= needle_len) ” &&
  “ ((j + k) <= needle_len) ” &&
  “ ((0 : Int) <= (max_suffix_rev + k)) ” &&
  “ ((max_suffix_rev + k) < needle_len) ”
  &&  (((needle + ((j + k) * sizeof(UCHAR)))) # UChar |-> ((Znth (j + k) needle0 (0 : Int))))
  ** (ucharArray.missing_i needle (j + k) (0 : Int) needle_len needle0)
  ** ((period) # Int |-> (mp))

noncomputable def critical_factorization_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (needle0 : (List Int)) (n0 : Int) (X : ((Int × Int) -> (Unit -> Prop))) (needle : Int) (needle_len : Int) (period : Int) (mp : Int) (max_suffix : Int) (p : Int) (k : Int) (j : Int) (max_suffix_rev : Int) ,
forall (PreH1 : ((j + k) < needle_len)) (PreH2 : ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X)) (PreH3 : (needle_len = n0)) (PreH4 : ((0 : Int) < needle_len)) (PreH5 : (needle_len <= INT_MAX)) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= needle_len)) (PreH8 : ((0 : Int) < p)) (PreH9 : (p <= needle_len)) (PreH10 : ((0 : Int) < k)) (PreH11 : (k <= p)) (PreH12 : ((0 : Int) < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : ((0 : Int) <= (max_suffix + 1))) (PreH15 : ((max_suffix + 1) < needle_len)) (PreH16 : (((mp + max_suffix) + 1) <= needle_len)) (PreH17 : ((0 : Int) <= (max_suffix_rev + 1))) (PreH18 : ((max_suffix_rev + 1) <= j)) (PreH19 : (((p + max_suffix_rev) + 1) <= needle_len)) (PreH20 : ((j + k) <= needle_len)) (PreH21 : ((0 : Int) <= (max_suffix_rev + k))) (PreH22 : ((max_suffix_rev + k) < needle_len)) ,
  (ucharArray.full needle needle_len needle0)
  ** ((period) # Int |-> (mp))
|--
  “ ((j + k) < needle_len) ” &&
  “ ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.second_loop_bind  (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X) ” &&
  “ (needle_len = n0) ” &&
  “ ((0 : Int) < needle_len) ” &&
  “ (needle_len <= INT_MAX) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= needle_len) ” &&
  “ ((0 : Int) < p) ” &&
  “ (p <= needle_len) ” &&
  “ ((0 : Int) < k) ” &&
  “ (k <= p) ” &&
  “ ((0 : Int) < mp) ” &&
  “ (mp <= needle_len) ” &&
  “ ((0 : Int) <= (max_suffix + 1)) ” &&
  “ ((max_suffix + 1) < needle_len) ” &&
  “ (((mp + max_suffix) + 1) <= needle_len) ” &&
  “ ((0 : Int) <= (max_suffix_rev + 1)) ” &&
  “ ((max_suffix_rev + 1) <= j) ” &&
  “ (((p + max_suffix_rev) + 1) <= needle_len) ” &&
  “ ((j + k) <= needle_len) ” &&
  “ ((0 : Int) <= (max_suffix_rev + k)) ” &&
  “ ((max_suffix_rev + k) < needle_len) ”
  &&  (((needle + ((max_suffix_rev + k) * sizeof(UCHAR)))) # UChar |-> ((Znth (max_suffix_rev + k) needle0 (0 : Int))))
  ** (ucharArray.missing_i needle (max_suffix_rev + k) (0 : Int) needle_len needle0)
  ** ((period) # Int |-> (mp))

noncomputable def two_way_long_needle_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (nn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (haystack_len : Int) (needle : Int) (needle_len : Int) (retval : Int) (mp : Int) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (retval) (mp)))) X)) (PreH2 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (retval) (mp)))) (PreH3 : ((0 : Int) < mp)) (PreH4 : (mp <= needle_len)) (PreH5 : ((0 : Int) <= retval)) (PreH6 : (retval < needle_len)) (PreH7 : ((mp + retval) <= needle_len)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH9 : (needle_len <= haystack_len)) (PreH10 : (haystack_len <= hn)) (PreH11 : (needle_len = nn)) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= hn)) (PreH14 : (hn <= INT_MAX)) (PreH15 : (haystack > (0 : Int))) (PreH16 : (needle > (0 : Int))) (PreH17 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_prog  (hay0) (needle0)) X)) ,
  (ucharArray.full needle needle_len needle0)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** (intArray.undef_full ( &( "shift_table" ) ) 256)
  ** ((( &( "suffix" ) )) # Int |-> (retval))
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def two_way_long_needle_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (haystack_len : Int) (suffix : Int) (i : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH6 : (32 < needle_len)) (PreH7 : (needle_len <= hn)) (PreH8 : (hn <= INT_MAX)) (PreH9 : (haystack > (0 : Int))) (PreH10 : (needle > (0 : Int))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= 256)) (PreH13 : ((0 : Int) < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : ((0 : Int) <= suffix)) (PreH16 : (suffix < needle_len)) (PreH17 : ((mp + suffix) <= needle_len)) ,
  ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** (intArray.seg ( &( "shift_table" ) ) (0 : Int) i ((@repeat_Z Int) (needle_len) (i)))
  ** (intArray.undef_seg ( &( "shift_table" ) ) i 256)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (8 <= 31) ” &&
  “ ((0 : Int) <= 8) ”

noncomputable def two_way_long_needle_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (haystack_len : Int) (suffix : Int) (i : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH6 : (32 < needle_len)) (PreH7 : (needle_len <= hn)) (PreH8 : (hn <= INT_MAX)) (PreH9 : (haystack > (0 : Int))) (PreH10 : (needle > (0 : Int))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= 256)) (PreH13 : ((0 : Int) < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : ((0 : Int) <= suffix)) (PreH16 : (suffix < needle_len)) (PreH17 : ((mp + suffix) <= needle_len)) ,
  ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** (intArray.seg ( &( "shift_table" ) ) (0 : Int) i ((@repeat_Z Int) (needle_len) (i)))
  ** (intArray.undef_seg ( &( "shift_table" ) ) i 256)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (8 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 8) ”

noncomputable def two_way_long_needle_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (haystack_len : Int) (suffix : Int) (i : Int) ,
forall (PreH1 : (i < (Z.shiftl 1 8))) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH3 : (needle_len <= haystack_len)) (PreH4 : (haystack_len <= hn)) (PreH5 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH7 : (32 < needle_len)) (PreH8 : (needle_len <= hn)) (PreH9 : (hn <= INT_MAX)) (PreH10 : (haystack > (0 : Int))) (PreH11 : (needle > (0 : Int))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= 256)) (PreH14 : ((0 : Int) < mp)) (PreH15 : (mp <= needle_len)) (PreH16 : ((0 : Int) <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : ((mp + suffix) <= needle_len)) ,
  (intArray.seg ( &( "shift_table" ) ) (0 : Int) (i + 1) (((@repeat_Z Int) (needle_len) (i)) ++ (needle_len :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "shift_table" ) ) (i + 1) 256)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def two_way_long_needle_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (haystack_len : Int) (suffix : Int) (i : Int) ,
forall (PreH1 : (i < (Z.shiftl 1 8))) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH3 : (needle_len <= haystack_len)) (PreH4 : (haystack_len <= hn)) (PreH5 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH7 : (32 < needle_len)) (PreH8 : (needle_len <= hn)) (PreH9 : (hn <= INT_MAX)) (PreH10 : (haystack > (0 : Int))) (PreH11 : (needle > (0 : Int))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= 256)) (PreH14 : ((0 : Int) < mp)) (PreH15 : (mp <= needle_len)) (PreH16 : ((0 : Int) <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : ((mp + suffix) <= needle_len)) ,
  (intArray.seg ( &( "shift_table" ) ) (0 : Int) (i + 1) (((@repeat_Z Int) (needle_len) (i)) ++ (needle_len :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "shift_table" ) ) (i + 1) 256)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def two_way_long_needle_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (suffix : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_build_prefix  needle0 (0 : Int) table)) (PreH7 : (32 < needle_len)) (PreH8 : (needle_len <= hn)) (PreH9 : (hn <= INT_MAX)) (PreH10 : (haystack > (0 : Int))) (PreH11 : (needle > (0 : Int))) (PreH12 : ((0 : Int) < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : ((0 : Int) <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : ((mp + suffix) <= needle_len)) ,
  ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def two_way_long_needle_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (suffix : Int) (i : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_build_prefix  needle0 i table)) (PreH7 : (32 < needle_len)) (PreH8 : (needle_len <= hn)) (PreH9 : (hn <= INT_MAX)) (PreH10 : (haystack > (0 : Int))) (PreH11 : (needle > (0 : Int))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < needle_len)) (PreH14 : ((0 : Int) <= ((@Znth Int) (i) (needle0) ((0 : Int))))) (PreH15 : (((@Znth Int) (i) (needle0) ((0 : Int))) < 256)) (PreH16 : ((0 : Int) < mp)) (PreH17 : (mp <= needle_len)) (PreH18 : ((0 : Int) <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : ((mp + suffix) <= needle_len)) ,
  ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.missing_i needle i (0 : Int) needle_len needle0)
  ** (((needle + (i * sizeof(UCHAR)))) # UChar |-> (((@Znth Int) (i) (needle0) ((0 : Int)))))
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (((needle_len - i) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((needle_len - i) - 1)) ”

noncomputable def two_way_long_needle_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (suffix : Int) (i : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_build_prefix  needle0 i table)) (PreH7 : (32 < needle_len)) (PreH8 : (needle_len <= hn)) (PreH9 : (hn <= INT_MAX)) (PreH10 : (haystack > (0 : Int))) (PreH11 : (needle > (0 : Int))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < needle_len)) (PreH14 : ((0 : Int) <= ((@Znth Int) (i) (needle0) ((0 : Int))))) (PreH15 : (((@Znth Int) (i) (needle0) ((0 : Int))) < 256)) (PreH16 : ((0 : Int) < mp)) (PreH17 : (mp <= needle_len)) (PreH18 : ((0 : Int) <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : ((mp + suffix) <= needle_len)) ,
  ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.missing_i needle i (0 : Int) needle_len needle0)
  ** (((needle + (i * sizeof(UCHAR)))) # UChar |-> (((@Znth Int) (i) (needle0) ((0 : Int)))))
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ((needle_len - i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (needle_len - i)) ”

noncomputable def two_way_long_needle_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (suffix : Int) (i : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_build_prefix  needle0 i table)) (PreH7 : (32 < needle_len)) (PreH8 : (needle_len <= hn)) (PreH9 : (hn <= INT_MAX)) (PreH10 : (haystack > (0 : Int))) (PreH11 : (needle > (0 : Int))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < needle_len)) (PreH14 : ((0 : Int) <= ((@Znth Int) (i) (needle0) ((0 : Int))))) (PreH15 : (((@Znth Int) (i) (needle0) ((0 : Int))) < 256)) (PreH16 : ((0 : Int) < mp)) (PreH17 : (mp <= needle_len)) (PreH18 : ((0 : Int) <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : ((mp + suffix) <= needle_len)) ,
  ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.missing_i needle i (0 : Int) needle_len needle0)
  ** (((needle + (i * sizeof(UCHAR)))) # UChar |-> (((@Znth Int) (i) (needle0) ((0 : Int)))))
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def two_way_long_needle_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (suffix : Int) (i : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_build_prefix  needle0 i table)) (PreH7 : (32 < needle_len)) (PreH8 : (needle_len <= hn)) (PreH9 : (hn <= INT_MAX)) (PreH10 : (haystack > (0 : Int))) (PreH11 : (needle > (0 : Int))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < needle_len)) (PreH14 : ((0 : Int) <= ((@Znth Int) (i) (needle0) ((0 : Int))))) (PreH15 : (((@Znth Int) (i) (needle0) ((0 : Int))) < 256)) (PreH16 : ((0 : Int) < mp)) (PreH17 : (mp <= needle_len)) (PreH18 : ((0 : Int) <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : ((mp + suffix) <= needle_len)) ,
  (intArray.full ( &( "shift_table" ) ) 256 ((@replace_Znth Int) (((@Znth Int) (i) (needle0) ((0 : Int)))) (((needle_len - i) - 1)) (table)))
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def two_way_long_needle_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (suffix : Int) (i : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_build_prefix  needle0 i table)) (PreH7 : (32 < needle_len)) (PreH8 : (needle_len <= hn)) (PreH9 : (hn <= INT_MAX)) (PreH10 : (haystack > (0 : Int))) (PreH11 : (needle > (0 : Int))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < needle_len)) (PreH14 : ((0 : Int) <= ((@Znth Int) (i) (needle0) ((0 : Int))))) (PreH15 : (((@Znth Int) (i) (needle0) ((0 : Int))) < 256)) (PreH16 : ((0 : Int) < mp)) (PreH17 : (mp <= needle_len)) (PreH18 : ((0 : Int) <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : ((mp + suffix) <= needle_len)) ,
  (intArray.full ( &( "shift_table" ) ) 256 ((@replace_Znth Int) (((@Znth Int) (i) (needle0) ((0 : Int)))) (((needle_len - i) - 1)) (table)))
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def two_way_long_needle_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (suffix : Int) (retval : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_rel_lib.memcmp_result  needle0 (0 : Int) mp suffix retval)) (PreH2 : (INT_MIN <= retval)) (PreH3 : (retval <= INT_MAX)) (PreH4 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= hn)) (PreH7 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH10 : (32 < needle_len)) (PreH11 : (needle_len <= hn)) (PreH12 : (hn <= INT_MAX)) (PreH13 : (haystack > (0 : Int))) (PreH14 : (needle > (0 : Int))) (PreH15 : ((0 : Int) < mp)) (PreH16 : (mp <= needle_len)) (PreH17 : ((0 : Int) <= suffix)) (PreH18 : (suffix < needle_len)) (PreH19 : ((mp + suffix) <= needle_len)) ,
  (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def two_way_long_needle_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (suffix : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ( SimpleC.stdlib.glibc.two_way_rel_lib.memcmp_result  needle0 (0 : Int) mp suffix retval)) (PreH3 : (INT_MIN <= retval)) (PreH4 : (retval <= INT_MAX)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH6 : (needle_len <= haystack_len)) (PreH7 : (haystack_len <= hn)) (PreH8 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= hn)) (PreH13 : (hn <= INT_MAX)) (PreH14 : (haystack > (0 : Int))) (PreH15 : (needle > (0 : Int))) (PreH16 : ((0 : Int) < mp)) (PreH17 : (mp <= needle_len)) (PreH18 : ((0 : Int) <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : ((mp + suffix) <= needle_len)) ,
  ((( &( "memory" ) )) # Int |->_)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def two_way_long_needle_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (suffix : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ( SimpleC.stdlib.glibc.two_way_rel_lib.memcmp_result  needle0 (0 : Int) mp suffix retval)) (PreH3 : (INT_MIN <= retval)) (PreH4 : (retval <= INT_MAX)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH6 : (needle_len <= haystack_len)) (PreH7 : (haystack_len <= hn)) (PreH8 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= hn)) (PreH13 : (hn <= INT_MAX)) (PreH14 : (haystack > (0 : Int))) (PreH15 : (needle > (0 : Int))) (PreH16 : ((0 : Int) < mp)) (PreH17 : (mp <= needle_len)) (PreH18 : ((0 : Int) <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : ((mp + suffix) <= needle_len)) ,
  ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "memory" ) )) # Int |-> ((0 : Int)))
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def two_way_long_needle_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (memory : Int) (j : Int) (suffix : Int) (retval : Int) (next : Int) ,
forall (PreH1 : (haystack_len <= next)) (PreH2 : (next <= hn)) (PreH3 : (retval = 1)) (PreH4 : ((j + needle_len) <= next)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH6 : (needle_len <= haystack_len)) (PreH7 : (haystack_len <= hn)) (PreH8 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH12 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH13 : (haystack > (0 : Int))) (PreH14 : (needle > (0 : Int))) (PreH15 : (32 < needle_len)) (PreH16 : (needle_len <= hn)) (PreH17 : (hn <= INT_MAX)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= hn)) (PreH20 : (j <= haystack_len)) (PreH21 : ((0 : Int) < mp)) (PreH22 : (mp <= needle_len)) (PreH23 : ((0 : Int) <= suffix)) (PreH24 : (suffix < needle_len)) (PreH25 : ((0 : Int) <= memory)) (PreH26 : (memory < needle_len)) (PreH27 : (retval = (0 : Int))) ,
  ((( &( "haystack_len" ) )) # UInt64 |-> (next))
  ** (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "memory" ) )) # Int |-> (memory))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full needle needle_len needle0)
|--
  “ False ”

noncomputable def two_way_long_needle_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (memory : Int) (j : Int) (suffix : Int) (retval : Int) (next : Int) ,
forall (PreH1 : (haystack_len <= next)) (PreH2 : (next <= hn)) (PreH3 : (retval = (0 : Int))) (PreH4 : (next = hn)) (PreH5 : (hn < (j + needle_len))) (PreH6 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= hn)) (PreH9 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH12 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH13 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH14 : (haystack > (0 : Int))) (PreH15 : (needle > (0 : Int))) (PreH16 : (32 < needle_len)) (PreH17 : (needle_len <= hn)) (PreH18 : (hn <= INT_MAX)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= hn)) (PreH21 : (j <= haystack_len)) (PreH22 : ((0 : Int) < mp)) (PreH23 : (mp <= needle_len)) (PreH24 : ((0 : Int) <= suffix)) (PreH25 : (suffix < needle_len)) (PreH26 : ((0 : Int) <= memory)) (PreH27 : (memory < needle_len)) (PreH28 : (retval ≠ (0 : Int))) ,
  ((( &( "haystack_len" ) )) # UInt64 |-> (next))
  ** (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "memory" ) )) # Int |-> (memory))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full needle needle_len needle0)
|--
  “ False ”

noncomputable def two_way_long_needle_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH9 : (haystack > (0 : Int))) (PreH10 : (needle > (0 : Int))) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= hn)) (PreH13 : (hn <= INT_MAX)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= (hn - needle_len))) (PreH16 : ((j + needle_len) <= haystack_len)) (PreH17 : ((0 : Int) <= ((j + needle_len) - 1))) (PreH18 : (((j + needle_len) - 1) < hn)) (PreH19 : ((0 : Int) <= ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))))) (PreH20 : (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) < 256)) (PreH21 : ((0 : Int) < mp)) (PreH22 : (mp <= needle_len)) (PreH23 : ((0 : Int) <= suffix)) (PreH24 : (suffix < needle_len)) (PreH25 : ((0 : Int) <= memory)) (PreH26 : (memory < needle_len)) ,
  ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "memory" ) )) # Int |-> (memory))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "pneedle" ) )) # Ptr |->_)
  ** ((( &( "phaystack" ) )) # Ptr |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.missing_i haystack ((j + needle_len) - 1) (0 : Int) hn hay0)
  ** (((haystack + (((j + needle_len) - 1) * sizeof(UCHAR)))) # UChar |-> (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int)))))
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (((j + needle_len) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((j + needle_len) - 1)) ”

noncomputable def two_way_long_needle_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH9 : (haystack > (0 : Int))) (PreH10 : (needle > (0 : Int))) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= hn)) (PreH13 : (hn <= INT_MAX)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= (hn - needle_len))) (PreH16 : ((j + needle_len) <= haystack_len)) (PreH17 : ((0 : Int) <= ((j + needle_len) - 1))) (PreH18 : (((j + needle_len) - 1) < hn)) (PreH19 : ((0 : Int) <= ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))))) (PreH20 : (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) < 256)) (PreH21 : ((0 : Int) < mp)) (PreH22 : (mp <= needle_len)) (PreH23 : ((0 : Int) <= suffix)) (PreH24 : (suffix < needle_len)) (PreH25 : ((0 : Int) <= memory)) (PreH26 : (memory < needle_len)) ,
  ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "memory" ) )) # Int |-> (memory))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "pneedle" ) )) # Ptr |->_)
  ** ((( &( "phaystack" ) )) # Ptr |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.missing_i haystack ((j + needle_len) - 1) (0 : Int) hn hay0)
  ** (((haystack + (((j + needle_len) - 1) * sizeof(UCHAR)))) # UChar |-> (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int)))))
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ((j + needle_len) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + needle_len)) ”

noncomputable def two_way_long_needle_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH9 : (haystack > (0 : Int))) (PreH10 : (needle > (0 : Int))) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= hn)) (PreH13 : (hn <= INT_MAX)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= (hn - needle_len))) (PreH16 : ((j + needle_len) <= haystack_len)) (PreH17 : ((0 : Int) <= ((j + needle_len) - 1))) (PreH18 : (((j + needle_len) - 1) < hn)) (PreH19 : ((0 : Int) <= ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))))) (PreH20 : (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) < 256)) (PreH21 : ((0 : Int) < mp)) (PreH22 : (mp <= needle_len)) (PreH23 : ((0 : Int) <= suffix)) (PreH24 : (suffix < needle_len)) (PreH25 : ((0 : Int) <= memory)) (PreH26 : (memory < needle_len)) ,
  ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "memory" ) )) # Int |-> (memory))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "pneedle" ) )) # Ptr |->_)
  ** ((( &( "phaystack" ) )) # Ptr |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.missing_i haystack ((j + needle_len) - 1) (0 : Int) hn hay0)
  ** (((haystack + (((j + needle_len) - 1) * sizeof(UCHAR)))) # UChar |-> (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int)))))
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def two_way_long_needle_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH9 : (haystack > (0 : Int))) (PreH10 : (needle > (0 : Int))) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= hn)) (PreH13 : (hn <= INT_MAX)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= (hn - needle_len))) (PreH16 : ((j + needle_len) <= haystack_len)) (PreH17 : ((0 : Int) <= ((j + needle_len) - 1))) (PreH18 : (((j + needle_len) - 1) < hn)) (PreH19 : ((0 : Int) <= ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))))) (PreH20 : (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) < 256)) (PreH21 : ((0 : Int) < mp)) (PreH22 : (mp <= needle_len)) (PreH23 : ((0 : Int) <= suffix)) (PreH24 : (suffix < needle_len)) (PreH25 : ((0 : Int) <= memory)) (PreH26 : (memory < needle_len)) ,
  (ucharArray.full haystack hn hay0)
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "memory" ) )) # Int |-> (memory))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "pneedle" ) )) # Ptr |->_)
  ** ((( &( "phaystack" ) )) # Ptr |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "shift" ) )) # Int |-> ((Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int))))
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def two_way_long_needle_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int)) < mp)) (PreH2 : (memory ≠ (0 : Int))) (PreH3 : ((0 : Int) < (Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int)))) (PreH4 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= hn)) (PreH7 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH12 : (haystack > (0 : Int))) (PreH13 : (needle > (0 : Int))) (PreH14 : (32 < needle_len)) (PreH15 : (needle_len <= hn)) (PreH16 : (hn <= INT_MAX)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= (hn - needle_len))) (PreH19 : ((j + needle_len) <= haystack_len)) (PreH20 : ((0 : Int) <= ((j + needle_len) - 1))) (PreH21 : (((j + needle_len) - 1) < hn)) (PreH22 : ((0 : Int) <= ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))))) (PreH23 : (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) < 256)) (PreH24 : ((0 : Int) < mp)) (PreH25 : (mp <= needle_len)) (PreH26 : ((0 : Int) <= suffix)) (PreH27 : (suffix < needle_len)) (PreH28 : ((0 : Int) <= memory)) (PreH29 : (memory < needle_len)) ,
  (ucharArray.full haystack hn hay0)
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "memory" ) )) # Int |-> (memory))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "pneedle" ) )) # Ptr |->_)
  ** ((( &( "phaystack" ) )) # Ptr |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "shift" ) )) # Int |-> ((Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int))))
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ((needle_len - mp) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (needle_len - mp)) ”

noncomputable def two_way_long_needle_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (memory : Int) (j : Int) (suffix : Int) (shift : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.valid_skip  hay0 needle0 j shift)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH10 : (haystack > (0 : Int))) (PreH11 : (needle > (0 : Int))) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= hn)) (PreH14 : (hn <= INT_MAX)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (hn - needle_len))) (PreH17 : ((j + needle_len) <= haystack_len)) (PreH18 : ((0 : Int) < shift)) (PreH19 : (shift <= needle_len)) (PreH20 : ((0 : Int) < mp)) (PreH21 : (mp <= needle_len)) (PreH22 : ((0 : Int) <= suffix)) (PreH23 : (suffix < needle_len)) ,
  ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "memory" ) )) # Int |-> (memory))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "shift" ) )) # Int |-> (shift))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "pneedle" ) )) # Ptr |->_)
  ** ((( &( "phaystack" ) )) # Ptr |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def two_way_long_needle_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (memory : Int) (j : Int) (suffix : Int) (shift : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.valid_skip  hay0 needle0 j shift)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH10 : (haystack > (0 : Int))) (PreH11 : (needle > (0 : Int))) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= hn)) (PreH14 : (hn <= INT_MAX)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (hn - needle_len))) (PreH17 : ((j + needle_len) <= haystack_len)) (PreH18 : ((0 : Int) < shift)) (PreH19 : (shift <= needle_len)) (PreH20 : ((0 : Int) < mp)) (PreH21 : (mp <= needle_len)) (PreH22 : ((0 : Int) <= suffix)) (PreH23 : (suffix < needle_len)) ,
  ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "memory" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "shift" ) )) # Int |-> (shift))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "pneedle" ) )) # Ptr |->_)
  ** ((( &( "phaystack" ) )) # Ptr |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ((j + shift) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + shift)) ”

noncomputable def two_way_long_needle_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (memory : Int) (j : Int) (suffix : Int) (shift : Int) ,
forall (PreH1 : (suffix > memory)) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH3 : (needle_len <= haystack_len)) (PreH4 : (haystack_len <= hn)) (PreH5 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH9 : (shift = (0 : Int))) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH12 : (haystack > (0 : Int))) (PreH13 : (needle > (0 : Int))) (PreH14 : (32 < needle_len)) (PreH15 : (needle_len <= hn)) (PreH16 : (hn <= INT_MAX)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= (hn - needle_len))) (PreH19 : ((j + needle_len) <= haystack_len)) (PreH20 : ((0 : Int) < mp)) (PreH21 : (mp <= needle_len)) (PreH22 : ((0 : Int) <= suffix)) (PreH23 : (suffix < needle_len)) (PreH24 : ((0 : Int) <= memory)) (PreH25 : (memory < needle_len)) ,
  ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "memory" ) )) # Int |-> (memory))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "shift" ) )) # Int |-> (shift))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (suffix * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |->_)
  ** ((( &( "i" ) )) # Int |-> (suffix))
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ((suffix + j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (suffix + j)) ”

noncomputable def two_way_long_needle_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (memory : Int) (j : Int) (suffix : Int) (shift : Int) ,
forall (PreH1 : (suffix <= memory)) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH3 : (needle_len <= haystack_len)) (PreH4 : (haystack_len <= hn)) (PreH5 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH9 : (shift = (0 : Int))) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH12 : (haystack > (0 : Int))) (PreH13 : (needle > (0 : Int))) (PreH14 : (32 < needle_len)) (PreH15 : (needle_len <= hn)) (PreH16 : (hn <= INT_MAX)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= (hn - needle_len))) (PreH19 : ((j + needle_len) <= haystack_len)) (PreH20 : ((0 : Int) < mp)) (PreH21 : (mp <= needle_len)) (PreH22 : ((0 : Int) <= suffix)) (PreH23 : (suffix < needle_len)) (PreH24 : ((0 : Int) <= memory)) (PreH25 : (memory < needle_len)) ,
  ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "memory" ) )) # Int |-> (memory))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "shift" ) )) # Int |-> (shift))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (memory * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |->_)
  ** ((( &( "i" ) )) # Int |-> (memory))
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ((memory + j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (memory + j)) ”

noncomputable def two_way_long_needle_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_right  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j suffix i)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH11 : (haystack > (0 : Int))) (PreH12 : (needle > (0 : Int))) (PreH13 : (32 < needle_len)) (PreH14 : (needle_len <= hn)) (PreH15 : (hn <= INT_MAX)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= (hn - needle_len))) (PreH18 : ((j + needle_len) <= haystack_len)) (PreH19 : ((0 : Int) < mp)) (PreH20 : (mp <= needle_len)) (PreH21 : ((0 : Int) <= suffix)) (PreH22 : (suffix < needle_len)) (PreH23 : ((0 : Int) <= memory)) (PreH24 : (memory < needle_len)) (PreH25 : (suffix <= i)) (PreH26 : (memory <= i)) (PreH27 : (i <= (needle_len - 1))) ,
  ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "memory" ) )) # Int |-> (memory))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ((needle_len - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (needle_len - 1)) ”

noncomputable def two_way_long_needle_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_right  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j suffix i)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH11 : (haystack > (0 : Int))) (PreH12 : (needle > (0 : Int))) (PreH13 : (32 < needle_len)) (PreH14 : (needle_len <= hn)) (PreH15 : (hn <= INT_MAX)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= (hn - needle_len))) (PreH18 : ((j + needle_len) <= haystack_len)) (PreH19 : ((0 : Int) < mp)) (PreH20 : (mp <= needle_len)) (PreH21 : ((0 : Int) <= suffix)) (PreH22 : (suffix < needle_len)) (PreH23 : ((0 : Int) <= memory)) (PreH24 : (memory < needle_len)) (PreH25 : (suffix <= i)) (PreH26 : (memory <= i)) (PreH27 : (i <= (needle_len - 1))) ,
  ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "memory" ) )) # Int |-> (memory))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def two_way_long_needle_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((Znth i needle0 (0 : Int)) = (Znth (i + j) hay0 (0 : Int)))) (PreH2 : (i < (needle_len - 1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_right  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j suffix i)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH12 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH13 : (haystack > (0 : Int))) (PreH14 : (needle > (0 : Int))) (PreH15 : (32 < needle_len)) (PreH16 : (needle_len <= hn)) (PreH17 : (hn <= INT_MAX)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= (hn - needle_len))) (PreH20 : ((j + needle_len) <= haystack_len)) (PreH21 : ((0 : Int) < mp)) (PreH22 : (mp <= needle_len)) (PreH23 : ((0 : Int) <= suffix)) (PreH24 : (suffix < needle_len)) (PreH25 : ((0 : Int) <= memory)) (PreH26 : (memory < needle_len)) (PreH27 : (suffix <= i)) (PreH28 : (memory <= i)) (PreH29 : (i <= (needle_len - 1))) ,
  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "memory" ) )) # Int |-> (memory))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def two_way_long_needle_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((Znth i needle0 (0 : Int)) = (Znth (i + j) hay0 (0 : Int)))) (PreH2 : (i < (needle_len - 1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_right  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j suffix i)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH12 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH13 : (haystack > (0 : Int))) (PreH14 : (needle > (0 : Int))) (PreH15 : (32 < needle_len)) (PreH16 : (needle_len <= hn)) (PreH17 : (hn <= INT_MAX)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= (hn - needle_len))) (PreH20 : ((j + needle_len) <= haystack_len)) (PreH21 : ((0 : Int) < mp)) (PreH22 : (mp <= needle_len)) (PreH23 : ((0 : Int) <= suffix)) (PreH24 : (suffix < needle_len)) (PreH25 : ((0 : Int) <= memory)) (PreH26 : (memory < needle_len)) (PreH27 : (suffix <= i)) (PreH28 : (memory <= i)) (PreH29 : (i <= (needle_len - 1))) ,
  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "memory" ) )) # Int |-> (memory))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + ((i + 1) * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def two_way_long_needle_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((Znth i needle0 (0 : Int)) = (Znth (i + j) hay0 (0 : Int)))) (PreH2 : (i < (needle_len - 1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_right  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j suffix i)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH12 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH13 : (haystack > (0 : Int))) (PreH14 : (needle > (0 : Int))) (PreH15 : (32 < needle_len)) (PreH16 : (needle_len <= hn)) (PreH17 : (hn <= INT_MAX)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= (hn - needle_len))) (PreH20 : ((j + needle_len) <= haystack_len)) (PreH21 : ((0 : Int) < mp)) (PreH22 : (mp <= needle_len)) (PreH23 : ((0 : Int) <= suffix)) (PreH24 : (suffix < needle_len)) (PreH25 : ((0 : Int) <= memory)) (PreH26 : (memory < needle_len)) (PreH27 : (suffix <= i)) (PreH28 : (memory <= i)) (PreH29 : (i <= (needle_len - 1))) ,
  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "memory" ) )) # Int |-> (memory))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + ((i + 1) * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + (((i + j) + 1) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def two_way_long_needle_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((Znth i needle0 (0 : Int)) = (Znth (i + j) hay0 (0 : Int)))) (PreH2 : (i < (needle_len - 1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_right  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j suffix i)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH12 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH13 : (haystack > (0 : Int))) (PreH14 : (needle > (0 : Int))) (PreH15 : (32 < needle_len)) (PreH16 : (needle_len <= hn)) (PreH17 : (hn <= INT_MAX)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= (hn - needle_len))) (PreH20 : ((j + needle_len) <= haystack_len)) (PreH21 : ((0 : Int) < mp)) (PreH22 : (mp <= needle_len)) (PreH23 : ((0 : Int) <= suffix)) (PreH24 : (suffix < needle_len)) (PreH25 : ((0 : Int) <= memory)) (PreH26 : (memory < needle_len)) (PreH27 : (suffix <= i)) (PreH28 : (memory <= i)) (PreH29 : (i <= (needle_len - 1))) ,
  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "memory" ) )) # Int |-> (memory))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + ((i + 1) * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + (((i + j) + 1) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def two_way_long_needle_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((Znth i needle0 (0 : Int)) ≠ (Znth (i + j) hay0 (0 : Int)))) (PreH2 : (i < (needle_len - 1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_right  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j suffix i)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH12 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH13 : (haystack > (0 : Int))) (PreH14 : (needle > (0 : Int))) (PreH15 : (32 < needle_len)) (PreH16 : (needle_len <= hn)) (PreH17 : (hn <= INT_MAX)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= (hn - needle_len))) (PreH20 : ((j + needle_len) <= haystack_len)) (PreH21 : ((0 : Int) < mp)) (PreH22 : (mp <= needle_len)) (PreH23 : ((0 : Int) <= suffix)) (PreH24 : (suffix < needle_len)) (PreH25 : ((0 : Int) <= memory)) (PreH26 : (memory < needle_len)) (PreH27 : (suffix <= i)) (PreH28 : (memory <= i)) (PreH29 : (i <= (needle_len - 1))) ,
  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "memory" ) )) # Int |-> (memory))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ((needle_len - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (needle_len - 1)) ”

noncomputable def two_way_long_needle_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : (i >= (needle_len - 1))) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH3 : (needle_len <= haystack_len)) (PreH4 : (haystack_len <= hn)) (PreH5 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_right  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j suffix i)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH12 : (haystack > (0 : Int))) (PreH13 : (needle > (0 : Int))) (PreH14 : (32 < needle_len)) (PreH15 : (needle_len <= hn)) (PreH16 : (hn <= INT_MAX)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= (hn - needle_len))) (PreH19 : ((j + needle_len) <= haystack_len)) (PreH20 : ((0 : Int) < mp)) (PreH21 : (mp <= needle_len)) (PreH22 : ((0 : Int) <= suffix)) (PreH23 : (suffix < needle_len)) (PreH24 : ((0 : Int) <= memory)) (PreH25 : (memory < needle_len)) (PreH26 : (suffix <= i)) (PreH27 : (memory <= i)) (PreH28 : (i <= (needle_len - 1))) ,
  ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "memory" ) )) # Int |-> (memory))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ((needle_len - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (needle_len - 1)) ”

noncomputable def two_way_long_needle_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : (i >= (needle_len - 1))) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH3 : (needle_len <= haystack_len)) (PreH4 : (haystack_len <= hn)) (PreH5 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_right  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j suffix i)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH12 : (haystack > (0 : Int))) (PreH13 : (needle > (0 : Int))) (PreH14 : (32 < needle_len)) (PreH15 : (needle_len <= hn)) (PreH16 : (hn <= INT_MAX)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= (hn - needle_len))) (PreH19 : ((j + needle_len) <= haystack_len)) (PreH20 : ((0 : Int) < mp)) (PreH21 : (mp <= needle_len)) (PreH22 : ((0 : Int) <= suffix)) (PreH23 : (suffix < needle_len)) (PreH24 : ((0 : Int) <= memory)) (PreH25 : (memory < needle_len)) (PreH26 : (suffix <= i)) (PreH27 : (memory <= i)) (PreH28 : (i <= (needle_len - 1))) ,
  ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "memory" ) )) # Int |-> (memory))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def two_way_long_needle_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((Znth i needle0 (0 : Int)) ≠ (Znth (i + j) hay0 (0 : Int)))) (PreH2 : (i < (needle_len - 1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_right  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j suffix i)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH12 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH13 : (haystack > (0 : Int))) (PreH14 : (needle > (0 : Int))) (PreH15 : (32 < needle_len)) (PreH16 : (needle_len <= hn)) (PreH17 : (hn <= INT_MAX)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= (hn - needle_len))) (PreH20 : ((j + needle_len) <= haystack_len)) (PreH21 : ((0 : Int) < mp)) (PreH22 : (mp <= needle_len)) (PreH23 : ((0 : Int) <= suffix)) (PreH24 : (suffix < needle_len)) (PreH25 : ((0 : Int) <= memory)) (PreH26 : (memory < needle_len)) (PreH27 : (suffix <= i)) (PreH28 : (memory <= i)) (PreH29 : (i <= (needle_len - 1))) ,
  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "memory" ) )) # Int |-> (memory))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def two_way_long_needle_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((needle_len - 1) > i)) (PreH2 : (i >= (needle_len - 1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_right  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j suffix i)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH12 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH13 : (haystack > (0 : Int))) (PreH14 : (needle > (0 : Int))) (PreH15 : (32 < needle_len)) (PreH16 : (needle_len <= hn)) (PreH17 : (hn <= INT_MAX)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= (hn - needle_len))) (PreH20 : ((j + needle_len) <= haystack_len)) (PreH21 : ((0 : Int) < mp)) (PreH22 : (mp <= needle_len)) (PreH23 : ((0 : Int) <= suffix)) (PreH24 : (suffix < needle_len)) (PreH25 : ((0 : Int) <= memory)) (PreH26 : (memory < needle_len)) (PreH27 : (suffix <= i)) (PreH28 : (memory <= i)) (PreH29 : (i <= (needle_len - 1))) ,
  ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "memory" ) )) # Int |-> (memory))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ False ”

noncomputable def two_way_long_needle_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((needle_len - 1) <= i)) (PreH2 : ((Znth i needle0 (0 : Int)) ≠ (Znth (i + j) hay0 (0 : Int)))) (PreH3 : (i < (needle_len - 1))) (PreH4 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= hn)) (PreH7 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_right  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j suffix i)) (PreH12 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH13 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH14 : (haystack > (0 : Int))) (PreH15 : (needle > (0 : Int))) (PreH16 : (32 < needle_len)) (PreH17 : (needle_len <= hn)) (PreH18 : (hn <= INT_MAX)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= (hn - needle_len))) (PreH21 : ((j + needle_len) <= haystack_len)) (PreH22 : ((0 : Int) < mp)) (PreH23 : (mp <= needle_len)) (PreH24 : ((0 : Int) <= suffix)) (PreH25 : (suffix < needle_len)) (PreH26 : ((0 : Int) <= memory)) (PreH27 : (memory < needle_len)) (PreH28 : (suffix <= i)) (PreH29 : (memory <= i)) (PreH30 : (i <= (needle_len - 1))) ,
  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "memory" ) )) # Int |-> (memory))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ False ”

noncomputable def two_way_long_needle_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((needle_len - 1) <= i)) (PreH2 : (i >= (needle_len - 1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_right  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j suffix i)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH12 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH13 : (haystack > (0 : Int))) (PreH14 : (needle > (0 : Int))) (PreH15 : (32 < needle_len)) (PreH16 : (needle_len <= hn)) (PreH17 : (hn <= INT_MAX)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= (hn - needle_len))) (PreH20 : ((j + needle_len) <= haystack_len)) (PreH21 : ((0 : Int) < mp)) (PreH22 : (mp <= needle_len)) (PreH23 : ((0 : Int) <= suffix)) (PreH24 : (suffix < needle_len)) (PreH25 : ((0 : Int) <= memory)) (PreH26 : (memory < needle_len)) (PreH27 : (suffix <= i)) (PreH28 : (memory <= i)) (PreH29 : (i <= (needle_len - 1))) ,
  ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "memory" ) )) # Int |-> (memory))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ((suffix - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (suffix - 1)) ”

noncomputable def two_way_long_needle_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((needle_len - 1) <= i)) (PreH2 : (i >= (needle_len - 1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_right  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j suffix i)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH12 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH13 : (haystack > (0 : Int))) (PreH14 : (needle > (0 : Int))) (PreH15 : (32 < needle_len)) (PreH16 : (needle_len <= hn)) (PreH17 : (hn <= INT_MAX)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= (hn - needle_len))) (PreH20 : ((j + needle_len) <= haystack_len)) (PreH21 : ((0 : Int) < mp)) (PreH22 : (mp <= needle_len)) (PreH23 : ((0 : Int) <= suffix)) (PreH24 : (suffix < needle_len)) (PreH25 : ((0 : Int) <= memory)) (PreH26 : (memory < needle_len)) (PreH27 : (suffix <= i)) (PreH28 : (memory <= i)) (PreH29 : (i <= (needle_len - 1))) ,
  ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "memory" ) )) # Int |-> (memory))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def two_way_long_needle_safety_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((needle_len - 1) <= i)) (PreH2 : (i >= (needle_len - 1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_right  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j suffix i)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH12 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH13 : (haystack > (0 : Int))) (PreH14 : (needle > (0 : Int))) (PreH15 : (32 < needle_len)) (PreH16 : (needle_len <= hn)) (PreH17 : (hn <= INT_MAX)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= (hn - needle_len))) (PreH20 : ((j + needle_len) <= haystack_len)) (PreH21 : ((0 : Int) < mp)) (PreH22 : (mp <= needle_len)) (PreH23 : ((0 : Int) <= suffix)) (PreH24 : (suffix < needle_len)) (PreH25 : ((0 : Int) <= memory)) (PreH26 : (memory < needle_len)) (PreH27 : (suffix <= i)) (PreH28 : (memory <= i)) (PreH29 : (i <= (needle_len - 1))) ,
  ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> ((suffix - 1)))
  ** ((( &( "memory" ) )) # Int |-> (memory))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + ((suffix - 1) * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (((suffix - 1) + j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((suffix - 1) + j)) ”

noncomputable def two_way_long_needle_safety_wit_41 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_left  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j (i + 1) needle_len)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH10 : (haystack > (0 : Int))) (PreH11 : (needle > (0 : Int))) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= hn)) (PreH14 : (hn <= INT_MAX)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (hn - needle_len))) (PreH17 : ((j + needle_len) <= haystack_len)) (PreH18 : ((0 : Int) < mp)) (PreH19 : (mp <= needle_len)) (PreH20 : ((0 : Int) <= suffix)) (PreH21 : (suffix < needle_len)) (PreH22 : ((0 : Int) <= memory)) (PreH23 : (memory < needle_len)) (PreH24 : ((0 : Int) <= (i + 1))) (PreH25 : ((i + 1) <= suffix)) ,
  ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "memory" ) )) # Int |-> (memory))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def two_way_long_needle_safety_wit_42 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_left  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j (i + 1) needle_len)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH10 : (haystack > (0 : Int))) (PreH11 : (needle > (0 : Int))) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= hn)) (PreH14 : (hn <= INT_MAX)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (hn - needle_len))) (PreH17 : ((j + needle_len) <= haystack_len)) (PreH18 : ((0 : Int) < mp)) (PreH19 : (mp <= needle_len)) (PreH20 : ((0 : Int) <= suffix)) (PreH21 : (suffix < needle_len)) (PreH22 : ((0 : Int) <= memory)) (PreH23 : (memory < needle_len)) (PreH24 : ((0 : Int) <= (i + 1))) (PreH25 : ((i + 1) <= suffix)) ,
  ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "memory" ) )) # Int |-> (memory))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def two_way_long_needle_safety_wit_43 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((Znth i needle0 (0 : Int)) = (Znth (i + j) hay0 (0 : Int)))) (PreH2 : (memory < (i + 1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_left  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j (i + 1) needle_len)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH12 : (haystack > (0 : Int))) (PreH13 : (needle > (0 : Int))) (PreH14 : (32 < needle_len)) (PreH15 : (needle_len <= hn)) (PreH16 : (hn <= INT_MAX)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= (hn - needle_len))) (PreH19 : ((j + needle_len) <= haystack_len)) (PreH20 : ((0 : Int) < mp)) (PreH21 : (mp <= needle_len)) (PreH22 : ((0 : Int) <= suffix)) (PreH23 : (suffix < needle_len)) (PreH24 : ((0 : Int) <= memory)) (PreH25 : (memory < needle_len)) (PreH26 : ((0 : Int) <= (i + 1))) (PreH27 : ((i + 1) <= suffix)) ,
  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "memory" ) )) # Int |-> (memory))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def two_way_long_needle_safety_wit_44 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((Znth i needle0 (0 : Int)) = (Znth (i + j) hay0 (0 : Int)))) (PreH2 : (memory < (i + 1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_left  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j (i + 1) needle_len)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH12 : (haystack > (0 : Int))) (PreH13 : (needle > (0 : Int))) (PreH14 : (32 < needle_len)) (PreH15 : (needle_len <= hn)) (PreH16 : (hn <= INT_MAX)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= (hn - needle_len))) (PreH19 : ((j + needle_len) <= haystack_len)) (PreH20 : ((0 : Int) < mp)) (PreH21 : (mp <= needle_len)) (PreH22 : ((0 : Int) <= suffix)) (PreH23 : (suffix < needle_len)) (PreH24 : ((0 : Int) <= memory)) (PreH25 : (memory < needle_len)) (PreH26 : ((0 : Int) <= (i + 1))) (PreH27 : ((i + 1) <= suffix)) ,
  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "memory" ) )) # Int |-> (memory))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + ((i + (-1)) * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def two_way_long_needle_safety_wit_45 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((Znth i needle0 (0 : Int)) = (Znth (i + j) hay0 (0 : Int)))) (PreH2 : (memory < (i + 1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_left  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j (i + 1) needle_len)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH12 : (haystack > (0 : Int))) (PreH13 : (needle > (0 : Int))) (PreH14 : (32 < needle_len)) (PreH15 : (needle_len <= hn)) (PreH16 : (hn <= INT_MAX)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= (hn - needle_len))) (PreH19 : ((j + needle_len) <= haystack_len)) (PreH20 : ((0 : Int) < mp)) (PreH21 : (mp <= needle_len)) (PreH22 : ((0 : Int) <= suffix)) (PreH23 : (suffix < needle_len)) (PreH24 : ((0 : Int) <= memory)) (PreH25 : (memory < needle_len)) (PreH26 : ((0 : Int) <= (i + 1))) (PreH27 : ((i + 1) <= suffix)) ,
  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "memory" ) )) # Int |-> (memory))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + ((i + (-1)) * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + (((i + j) + (-1)) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def two_way_long_needle_safety_wit_46 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((Znth i needle0 (0 : Int)) = (Znth (i + j) hay0 (0 : Int)))) (PreH2 : (memory < (i + 1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_left  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j (i + 1) needle_len)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH12 : (haystack > (0 : Int))) (PreH13 : (needle > (0 : Int))) (PreH14 : (32 < needle_len)) (PreH15 : (needle_len <= hn)) (PreH16 : (hn <= INT_MAX)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= (hn - needle_len))) (PreH19 : ((j + needle_len) <= haystack_len)) (PreH20 : ((0 : Int) < mp)) (PreH21 : (mp <= needle_len)) (PreH22 : ((0 : Int) <= suffix)) (PreH23 : (suffix < needle_len)) (PreH24 : ((0 : Int) <= memory)) (PreH25 : (memory < needle_len)) (PreH26 : ((0 : Int) <= (i + 1))) (PreH27 : ((i + 1) <= suffix)) ,
  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "memory" ) )) # Int |-> (memory))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + ((i + (-1)) * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + (((i + j) + (-1)) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def two_way_long_needle_safety_wit_47 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((Znth i needle0 (0 : Int)) ≠ (Znth (i + j) hay0 (0 : Int)))) (PreH2 : (memory < (i + 1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_left  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j (i + 1) needle_len)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH12 : (haystack > (0 : Int))) (PreH13 : (needle > (0 : Int))) (PreH14 : (32 < needle_len)) (PreH15 : (needle_len <= hn)) (PreH16 : (hn <= INT_MAX)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= (hn - needle_len))) (PreH19 : ((j + needle_len) <= haystack_len)) (PreH20 : ((0 : Int) < mp)) (PreH21 : (mp <= needle_len)) (PreH22 : ((0 : Int) <= suffix)) (PreH23 : (suffix < needle_len)) (PreH24 : ((0 : Int) <= memory)) (PreH25 : (memory < needle_len)) (PreH26 : ((0 : Int) <= (i + 1))) (PreH27 : ((i + 1) <= suffix)) ,
  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "memory" ) )) # Int |-> (memory))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ((memory + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (memory + 1)) ”

noncomputable def two_way_long_needle_safety_wit_48 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : (memory >= (i + 1))) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH3 : (needle_len <= haystack_len)) (PreH4 : (haystack_len <= hn)) (PreH5 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_left  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j (i + 1) needle_len)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH11 : (haystack > (0 : Int))) (PreH12 : (needle > (0 : Int))) (PreH13 : (32 < needle_len)) (PreH14 : (needle_len <= hn)) (PreH15 : (hn <= INT_MAX)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= (hn - needle_len))) (PreH18 : ((j + needle_len) <= haystack_len)) (PreH19 : ((0 : Int) < mp)) (PreH20 : (mp <= needle_len)) (PreH21 : ((0 : Int) <= suffix)) (PreH22 : (suffix < needle_len)) (PreH23 : ((0 : Int) <= memory)) (PreH24 : (memory < needle_len)) (PreH25 : ((0 : Int) <= (i + 1))) (PreH26 : ((i + 1) <= suffix)) ,
  ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "memory" ) )) # Int |-> (memory))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ((memory + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (memory + 1)) ”

noncomputable def two_way_long_needle_safety_wit_49 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((Znth i needle0 (0 : Int)) ≠ (Znth (i + j) hay0 (0 : Int)))) (PreH2 : (memory < (i + 1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_left  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j (i + 1) needle_len)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH12 : (haystack > (0 : Int))) (PreH13 : (needle > (0 : Int))) (PreH14 : (32 < needle_len)) (PreH15 : (needle_len <= hn)) (PreH16 : (hn <= INT_MAX)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= (hn - needle_len))) (PreH19 : ((j + needle_len) <= haystack_len)) (PreH20 : ((0 : Int) < mp)) (PreH21 : (mp <= needle_len)) (PreH22 : ((0 : Int) <= suffix)) (PreH23 : (suffix < needle_len)) (PreH24 : ((0 : Int) <= memory)) (PreH25 : (memory < needle_len)) (PreH26 : ((0 : Int) <= (i + 1))) (PreH27 : ((i + 1) <= suffix)) ,
  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "memory" ) )) # Int |-> (memory))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def two_way_long_needle_safety_wit_50 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : (memory >= (i + 1))) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH3 : (needle_len <= haystack_len)) (PreH4 : (haystack_len <= hn)) (PreH5 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_left  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j (i + 1) needle_len)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH11 : (haystack > (0 : Int))) (PreH12 : (needle > (0 : Int))) (PreH13 : (32 < needle_len)) (PreH14 : (needle_len <= hn)) (PreH15 : (hn <= INT_MAX)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= (hn - needle_len))) (PreH18 : ((j + needle_len) <= haystack_len)) (PreH19 : ((0 : Int) < mp)) (PreH20 : (mp <= needle_len)) (PreH21 : ((0 : Int) <= suffix)) (PreH22 : (suffix < needle_len)) (PreH23 : ((0 : Int) <= memory)) (PreH24 : (memory < needle_len)) (PreH25 : ((0 : Int) <= (i + 1))) (PreH26 : ((i + 1) <= suffix)) ,
  ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "memory" ) )) # Int |-> (memory))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def two_way_long_needle_safety_wit_51 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : (memory >= (i + 1))) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH3 : (needle_len <= haystack_len)) (PreH4 : (haystack_len <= hn)) (PreH5 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_left  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j (i + 1) needle_len)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH11 : (haystack > (0 : Int))) (PreH12 : (needle > (0 : Int))) (PreH13 : (32 < needle_len)) (PreH14 : (needle_len <= hn)) (PreH15 : (hn <= INT_MAX)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= (hn - needle_len))) (PreH18 : ((j + needle_len) <= haystack_len)) (PreH19 : ((0 : Int) < mp)) (PreH20 : (mp <= needle_len)) (PreH21 : ((0 : Int) <= suffix)) (PreH22 : (suffix < needle_len)) (PreH23 : ((0 : Int) <= memory)) (PreH24 : (memory < needle_len)) (PreH25 : ((0 : Int) <= (i + 1))) (PreH26 : ((i + 1) <= suffix)) ,
  ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "memory" ) )) # Int |-> (memory))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def two_way_long_needle_safety_wit_52 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((Znth i needle0 (0 : Int)) ≠ (Znth (i + j) hay0 (0 : Int)))) (PreH2 : (memory < (i + 1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_left  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j (i + 1) needle_len)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH12 : (haystack > (0 : Int))) (PreH13 : (needle > (0 : Int))) (PreH14 : (32 < needle_len)) (PreH15 : (needle_len <= hn)) (PreH16 : (hn <= INT_MAX)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= (hn - needle_len))) (PreH19 : ((j + needle_len) <= haystack_len)) (PreH20 : ((0 : Int) < mp)) (PreH21 : (mp <= needle_len)) (PreH22 : ((0 : Int) <= suffix)) (PreH23 : (suffix < needle_len)) (PreH24 : ((0 : Int) <= memory)) (PreH25 : (memory < needle_len)) (PreH26 : ((0 : Int) <= (i + 1))) (PreH27 : ((i + 1) <= suffix)) ,
  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "memory" ) )) # Int |-> (memory))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def two_way_long_needle_safety_wit_53 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : (memory >= (i + 1))) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH3 : (needle_len <= haystack_len)) (PreH4 : (haystack_len <= hn)) (PreH5 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_left  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j (i + 1) needle_len)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH11 : (haystack > (0 : Int))) (PreH12 : (needle > (0 : Int))) (PreH13 : (32 < needle_len)) (PreH14 : (needle_len <= hn)) (PreH15 : (hn <= INT_MAX)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= (hn - needle_len))) (PreH18 : ((j + needle_len) <= haystack_len)) (PreH19 : ((0 : Int) < mp)) (PreH20 : (mp <= needle_len)) (PreH21 : ((0 : Int) <= suffix)) (PreH22 : (suffix < needle_len)) (PreH23 : ((0 : Int) <= memory)) (PreH24 : (memory < needle_len)) (PreH25 : ((0 : Int) <= (i + 1))) (PreH26 : ((i + 1) <= suffix)) ,
  ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "memory" ) )) # Int |-> (memory))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def two_way_long_needle_safety_wit_54 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((Znth i needle0 (0 : Int)) ≠ (Znth (i + j) hay0 (0 : Int)))) (PreH2 : (memory < (i + 1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_left  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j (i + 1) needle_len)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH12 : (haystack > (0 : Int))) (PreH13 : (needle > (0 : Int))) (PreH14 : (32 < needle_len)) (PreH15 : (needle_len <= hn)) (PreH16 : (hn <= INT_MAX)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= (hn - needle_len))) (PreH19 : ((j + needle_len) <= haystack_len)) (PreH20 : ((0 : Int) < mp)) (PreH21 : (mp <= needle_len)) (PreH22 : ((0 : Int) <= suffix)) (PreH23 : (suffix < needle_len)) (PreH24 : ((0 : Int) <= memory)) (PreH25 : (memory < needle_len)) (PreH26 : ((0 : Int) <= (i + 1))) (PreH27 : ((i + 1) <= suffix)) ,
  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "memory" ) )) # Int |-> (memory))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def two_way_long_needle_safety_wit_55 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((i + 1) >= (memory + 1))) (PreH2 : (memory >= (i + 1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_left  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j (i + 1) needle_len)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH12 : (haystack > (0 : Int))) (PreH13 : (needle > (0 : Int))) (PreH14 : (32 < needle_len)) (PreH15 : (needle_len <= hn)) (PreH16 : (hn <= INT_MAX)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= (hn - needle_len))) (PreH19 : ((j + needle_len) <= haystack_len)) (PreH20 : ((0 : Int) < mp)) (PreH21 : (mp <= needle_len)) (PreH22 : ((0 : Int) <= suffix)) (PreH23 : (suffix < needle_len)) (PreH24 : ((0 : Int) <= memory)) (PreH25 : (memory < needle_len)) (PreH26 : ((0 : Int) <= (i + 1))) (PreH27 : ((i + 1) <= suffix)) ,
  ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "memory" ) )) # Int |-> (memory))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ False ”

noncomputable def two_way_long_needle_safety_wit_56 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((i + 1) < (memory + 1))) (PreH2 : ((Znth i needle0 (0 : Int)) ≠ (Znth (i + j) hay0 (0 : Int)))) (PreH3 : (memory < (i + 1))) (PreH4 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= hn)) (PreH7 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_left  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j (i + 1) needle_len)) (PreH12 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH13 : (haystack > (0 : Int))) (PreH14 : (needle > (0 : Int))) (PreH15 : (32 < needle_len)) (PreH16 : (needle_len <= hn)) (PreH17 : (hn <= INT_MAX)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= (hn - needle_len))) (PreH20 : ((j + needle_len) <= haystack_len)) (PreH21 : ((0 : Int) < mp)) (PreH22 : (mp <= needle_len)) (PreH23 : ((0 : Int) <= suffix)) (PreH24 : (suffix < needle_len)) (PreH25 : ((0 : Int) <= memory)) (PreH26 : (memory < needle_len)) (PreH27 : ((0 : Int) <= (i + 1))) (PreH28 : ((i + 1) <= suffix)) ,
  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "memory" ) )) # Int |-> (memory))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ False ”

noncomputable def two_way_long_needle_safety_wit_57 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((i + 1) >= (memory + 1))) (PreH2 : ((Znth i needle0 (0 : Int)) ≠ (Znth (i + j) hay0 (0 : Int)))) (PreH3 : (memory < (i + 1))) (PreH4 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= hn)) (PreH7 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_left  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j (i + 1) needle_len)) (PreH12 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH13 : (haystack > (0 : Int))) (PreH14 : (needle > (0 : Int))) (PreH15 : (32 < needle_len)) (PreH16 : (needle_len <= hn)) (PreH17 : (hn <= INT_MAX)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= (hn - needle_len))) (PreH20 : ((j + needle_len) <= haystack_len)) (PreH21 : ((0 : Int) < mp)) (PreH22 : (mp <= needle_len)) (PreH23 : ((0 : Int) <= suffix)) (PreH24 : (suffix < needle_len)) (PreH25 : ((0 : Int) <= memory)) (PreH26 : (memory < needle_len)) (PreH27 : ((0 : Int) <= (i + 1))) (PreH28 : ((i + 1) <= suffix)) ,
  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "memory" ) )) # Int |-> (memory))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ((j + mp) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + mp)) ”

noncomputable def two_way_long_needle_safety_wit_58 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((i + 1) >= (memory + 1))) (PreH2 : ((Znth i needle0 (0 : Int)) ≠ (Znth (i + j) hay0 (0 : Int)))) (PreH3 : (memory < (i + 1))) (PreH4 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= hn)) (PreH7 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_left  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j (i + 1) needle_len)) (PreH12 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH13 : (haystack > (0 : Int))) (PreH14 : (needle > (0 : Int))) (PreH15 : (32 < needle_len)) (PreH16 : (needle_len <= hn)) (PreH17 : (hn <= INT_MAX)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= (hn - needle_len))) (PreH20 : ((j + needle_len) <= haystack_len)) (PreH21 : ((0 : Int) < mp)) (PreH22 : (mp <= needle_len)) (PreH23 : ((0 : Int) <= suffix)) (PreH24 : (suffix < needle_len)) (PreH25 : ((0 : Int) <= memory)) (PreH26 : (memory < needle_len)) (PreH27 : ((0 : Int) <= (i + 1))) (PreH28 : ((i + 1) <= suffix)) ,
  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "memory" ) )) # Int |-> (memory))
  ** ((( &( "j" ) )) # Int |-> ((j + mp)))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ((needle_len - mp) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (needle_len - mp)) ”

noncomputable def two_way_long_needle_safety_wit_59 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((needle_len - 1) > i)) (PreH2 : ((Znth i needle0 (0 : Int)) ≠ (Znth (i + j) hay0 (0 : Int)))) (PreH3 : (i < (needle_len - 1))) (PreH4 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= hn)) (PreH7 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_right  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j suffix i)) (PreH12 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH13 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH14 : (haystack > (0 : Int))) (PreH15 : (needle > (0 : Int))) (PreH16 : (32 < needle_len)) (PreH17 : (needle_len <= hn)) (PreH18 : (hn <= INT_MAX)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= (hn - needle_len))) (PreH21 : ((j + needle_len) <= haystack_len)) (PreH22 : ((0 : Int) < mp)) (PreH23 : (mp <= needle_len)) (PreH24 : ((0 : Int) <= suffix)) (PreH25 : (suffix < needle_len)) (PreH26 : ((0 : Int) <= memory)) (PreH27 : (memory < needle_len)) (PreH28 : (suffix <= i)) (PreH29 : (memory <= i)) (PreH30 : (i <= (needle_len - 1))) ,
  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "memory" ) )) # Int |-> (memory))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ((j + ((i - suffix) + 1)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + ((i - suffix) + 1))) ”

noncomputable def two_way_long_needle_safety_wit_60 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((needle_len - 1) > i)) (PreH2 : ((Znth i needle0 (0 : Int)) ≠ (Znth (i + j) hay0 (0 : Int)))) (PreH3 : (i < (needle_len - 1))) (PreH4 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= hn)) (PreH7 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_right  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j suffix i)) (PreH12 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH13 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH14 : (haystack > (0 : Int))) (PreH15 : (needle > (0 : Int))) (PreH16 : (32 < needle_len)) (PreH17 : (needle_len <= hn)) (PreH18 : (hn <= INT_MAX)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= (hn - needle_len))) (PreH21 : ((j + needle_len) <= haystack_len)) (PreH22 : ((0 : Int) < mp)) (PreH23 : (mp <= needle_len)) (PreH24 : ((0 : Int) <= suffix)) (PreH25 : (suffix < needle_len)) (PreH26 : ((0 : Int) <= memory)) (PreH27 : (memory < needle_len)) (PreH28 : (suffix <= i)) (PreH29 : (memory <= i)) (PreH30 : (i <= (needle_len - 1))) ,
  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "memory" ) )) # Int |-> (memory))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (((i - suffix) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((i - suffix) + 1)) ”

noncomputable def two_way_long_needle_safety_wit_61 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((needle_len - 1) > i)) (PreH2 : ((Znth i needle0 (0 : Int)) ≠ (Znth (i + j) hay0 (0 : Int)))) (PreH3 : (i < (needle_len - 1))) (PreH4 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= hn)) (PreH7 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_right  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j suffix i)) (PreH12 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH13 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH14 : (haystack > (0 : Int))) (PreH15 : (needle > (0 : Int))) (PreH16 : (32 < needle_len)) (PreH17 : (needle_len <= hn)) (PreH18 : (hn <= INT_MAX)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= (hn - needle_len))) (PreH21 : ((j + needle_len) <= haystack_len)) (PreH22 : ((0 : Int) < mp)) (PreH23 : (mp <= needle_len)) (PreH24 : ((0 : Int) <= suffix)) (PreH25 : (suffix < needle_len)) (PreH26 : ((0 : Int) <= memory)) (PreH27 : (memory < needle_len)) (PreH28 : (suffix <= i)) (PreH29 : (memory <= i)) (PreH30 : (i <= (needle_len - 1))) ,
  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "memory" ) )) # Int |-> (memory))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ((i - suffix) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - suffix)) ”

noncomputable def two_way_long_needle_safety_wit_62 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((needle_len - 1) > i)) (PreH2 : ((Znth i needle0 (0 : Int)) ≠ (Znth (i + j) hay0 (0 : Int)))) (PreH3 : (i < (needle_len - 1))) (PreH4 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= hn)) (PreH7 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_right  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j suffix i)) (PreH12 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH13 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH14 : (haystack > (0 : Int))) (PreH15 : (needle > (0 : Int))) (PreH16 : (32 < needle_len)) (PreH17 : (needle_len <= hn)) (PreH18 : (hn <= INT_MAX)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= (hn - needle_len))) (PreH21 : ((j + needle_len) <= haystack_len)) (PreH22 : ((0 : Int) < mp)) (PreH23 : (mp <= needle_len)) (PreH24 : ((0 : Int) <= suffix)) (PreH25 : (suffix < needle_len)) (PreH26 : ((0 : Int) <= memory)) (PreH27 : (memory < needle_len)) (PreH28 : (suffix <= i)) (PreH29 : (memory <= i)) (PreH30 : (i <= (needle_len - 1))) ,
  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "memory" ) )) # Int |-> (memory))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def two_way_long_needle_safety_wit_63 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((needle_len - 1) > i)) (PreH2 : ((Znth i needle0 (0 : Int)) ≠ (Znth (i + j) hay0 (0 : Int)))) (PreH3 : (i < (needle_len - 1))) (PreH4 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= hn)) (PreH7 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_right  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j suffix i)) (PreH12 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH13 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH14 : (haystack > (0 : Int))) (PreH15 : (needle > (0 : Int))) (PreH16 : (32 < needle_len)) (PreH17 : (needle_len <= hn)) (PreH18 : (hn <= INT_MAX)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= (hn - needle_len))) (PreH21 : ((j + needle_len) <= haystack_len)) (PreH22 : ((0 : Int) < mp)) (PreH23 : (mp <= needle_len)) (PreH24 : ((0 : Int) <= suffix)) (PreH25 : (suffix < needle_len)) (PreH26 : ((0 : Int) <= memory)) (PreH27 : (memory < needle_len)) (PreH28 : (suffix <= i)) (PreH29 : (memory <= i)) (PreH30 : (i <= (needle_len - 1))) ,
  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "memory" ) )) # Int |-> (memory))
  ** ((( &( "j" ) )) # Int |-> ((j + ((i - suffix) + 1))))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def two_way_long_needle_safety_wit_64 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (suffix : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : ( SimpleC.stdlib.glibc.two_way_rel_lib.memcmp_result  needle0 (0 : Int) mp suffix retval)) (PreH3 : (INT_MIN <= retval)) (PreH4 : (retval <= INT_MAX)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH6 : (needle_len <= haystack_len)) (PreH7 : (haystack_len <= hn)) (PreH8 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= hn)) (PreH13 : (hn <= INT_MAX)) (PreH14 : (haystack > (0 : Int))) (PreH15 : (needle > (0 : Int))) (PreH16 : ((0 : Int) < mp)) (PreH17 : (mp <= needle_len)) (PreH18 : ((0 : Int) <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : ((mp + suffix) <= needle_len)) ,
  ((( &( "shift" ) )) # Int |->_)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ((needle_len - suffix) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (needle_len - suffix)) ”

noncomputable def two_way_long_needle_safety_wit_65 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (suffix : Int) (retval : Int) ,
forall (PreH1 : (suffix > (needle_len - suffix))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_rel_lib.memcmp_result  needle0 (0 : Int) mp suffix retval)) (PreH4 : (INT_MIN <= retval)) (PreH5 : (retval <= INT_MAX)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= hn)) (PreH9 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= hn)) (PreH14 : (hn <= INT_MAX)) (PreH15 : (haystack > (0 : Int))) (PreH16 : (needle > (0 : Int))) (PreH17 : ((0 : Int) < mp)) (PreH18 : (mp <= needle_len)) (PreH19 : ((0 : Int) <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : ((mp + suffix) <= needle_len)) ,
  ((( &( "shift" ) )) # Int |->_)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ((suffix + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (suffix + 1)) ”

noncomputable def two_way_long_needle_safety_wit_66 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (suffix : Int) (retval : Int) ,
forall (PreH1 : (suffix > (needle_len - suffix))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_rel_lib.memcmp_result  needle0 (0 : Int) mp suffix retval)) (PreH4 : (INT_MIN <= retval)) (PreH5 : (retval <= INT_MAX)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= hn)) (PreH9 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= hn)) (PreH14 : (hn <= INT_MAX)) (PreH15 : (haystack > (0 : Int))) (PreH16 : (needle > (0 : Int))) (PreH17 : ((0 : Int) < mp)) (PreH18 : (mp <= needle_len)) (PreH19 : ((0 : Int) <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : ((mp + suffix) <= needle_len)) ,
  ((( &( "shift" ) )) # Int |->_)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def two_way_long_needle_safety_wit_67 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (suffix : Int) (retval : Int) ,
forall (PreH1 : (suffix <= (needle_len - suffix))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_rel_lib.memcmp_result  needle0 (0 : Int) mp suffix retval)) (PreH4 : (INT_MIN <= retval)) (PreH5 : (retval <= INT_MAX)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= hn)) (PreH9 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= hn)) (PreH14 : (hn <= INT_MAX)) (PreH15 : (haystack > (0 : Int))) (PreH16 : (needle > (0 : Int))) (PreH17 : ((0 : Int) < mp)) (PreH18 : (mp <= needle_len)) (PreH19 : ((0 : Int) <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : ((mp + suffix) <= needle_len)) ,
  ((( &( "shift" ) )) # Int |->_)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (((needle_len - suffix) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((needle_len - suffix) + 1)) ”
) ∨
(
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (suffix : Int) (retval : Int) ,
forall (PreH1 : (suffix <= (needle_len - suffix))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_rel_lib.memcmp_result  needle0 (0 : Int) mp suffix retval)) (PreH4 : (INT_MIN <= retval)) (PreH5 : (retval <= INT_MAX)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= hn)) (PreH9 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= hn)) (PreH14 : (hn <= INT_MAX)) (PreH15 : (haystack > (0 : Int))) (PreH16 : (needle > (0 : Int))) (PreH17 : ((0 : Int) < mp)) (PreH18 : (mp <= needle_len)) (PreH19 : ((0 : Int) <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : ((mp + suffix) <= needle_len)) ,
  ((( &( "shift" ) )) # Int |->_)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (((needle_len - suffix) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((needle_len - suffix) + 1)) ”
)

noncomputable def two_way_long_needle_safety_wit_67_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (suffix : Int) (retval : Int) ,
forall (PreH1 : (suffix <= (needle_len - suffix))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_rel_lib.memcmp_result  needle0 (0 : Int) mp suffix retval)) (PreH4 : (INT_MIN <= retval)) (PreH5 : (retval <= INT_MAX)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= hn)) (PreH9 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= hn)) (PreH14 : (hn <= INT_MAX)) (PreH15 : (haystack > (0 : Int))) (PreH16 : (needle > (0 : Int))) (PreH17 : ((0 : Int) < mp)) (PreH18 : (mp <= needle_len)) (PreH19 : ((0 : Int) <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : ((mp + suffix) <= needle_len)) ,
  ((( &( "shift" ) )) # Int |->_)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (((needle_len - suffix) + 1) <= INT_MAX) ”

noncomputable def two_way_long_needle_safety_wit_67_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (suffix : Int) (retval : Int) ,
forall (PreH1 : (suffix <= (needle_len - suffix))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_rel_lib.memcmp_result  needle0 (0 : Int) mp suffix retval)) (PreH4 : (INT_MIN <= retval)) (PreH5 : (retval <= INT_MAX)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= hn)) (PreH9 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= hn)) (PreH14 : (hn <= INT_MAX)) (PreH15 : (haystack > (0 : Int))) (PreH16 : (needle > (0 : Int))) (PreH17 : ((0 : Int) < mp)) (PreH18 : (mp <= needle_len)) (PreH19 : ((0 : Int) <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : ((mp + suffix) <= needle_len)) ,
  ((( &( "shift" ) )) # Int |->_)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ((INT_MIN) <= ((needle_len - suffix) + 1)) ”

noncomputable def two_way_long_needle_safety_wit_68 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (suffix : Int) (retval : Int) ,
forall (PreH1 : (suffix <= (needle_len - suffix))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_rel_lib.memcmp_result  needle0 (0 : Int) mp suffix retval)) (PreH4 : (INT_MIN <= retval)) (PreH5 : (retval <= INT_MAX)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= hn)) (PreH9 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= hn)) (PreH14 : (hn <= INT_MAX)) (PreH15 : (haystack > (0 : Int))) (PreH16 : (needle > (0 : Int))) (PreH17 : ((0 : Int) < mp)) (PreH18 : (mp <= needle_len)) (PreH19 : ((0 : Int) <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : ((mp + suffix) <= needle_len)) ,
  ((( &( "shift" ) )) # Int |->_)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ((needle_len - suffix) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (needle_len - suffix)) ”

noncomputable def two_way_long_needle_safety_wit_69 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (suffix : Int) (retval : Int) ,
forall (PreH1 : (suffix <= (needle_len - suffix))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_rel_lib.memcmp_result  needle0 (0 : Int) mp suffix retval)) (PreH4 : (INT_MIN <= retval)) (PreH5 : (retval <= INT_MAX)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= hn)) (PreH9 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= hn)) (PreH14 : (hn <= INT_MAX)) (PreH15 : (haystack > (0 : Int))) (PreH16 : (needle > (0 : Int))) (PreH17 : ((0 : Int) < mp)) (PreH18 : (mp <= needle_len)) (PreH19 : ((0 : Int) <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : ((mp + suffix) <= needle_len)) ,
  ((( &( "shift" ) )) # Int |->_)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def two_way_long_needle_safety_wit_70 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (suffix : Int) (retval : Int) ,
forall (PreH1 : (suffix > (needle_len - suffix))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_rel_lib.memcmp_result  needle0 (0 : Int) mp suffix retval)) (PreH4 : (INT_MIN <= retval)) (PreH5 : (retval <= INT_MAX)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= hn)) (PreH9 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= hn)) (PreH14 : (hn <= INT_MAX)) (PreH15 : (haystack > (0 : Int))) (PreH16 : (needle > (0 : Int))) (PreH17 : ((0 : Int) < mp)) (PreH18 : (mp <= needle_len)) (PreH19 : ((0 : Int) <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : ((mp + suffix) <= needle_len)) ,
  ((( &( "shift" ) )) # Int |->_)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> ((suffix + 1)))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def two_way_long_needle_safety_wit_71 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (suffix : Int) (retval : Int) ,
forall (PreH1 : (suffix <= (needle_len - suffix))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_rel_lib.memcmp_result  needle0 (0 : Int) mp suffix retval)) (PreH4 : (INT_MIN <= retval)) (PreH5 : (retval <= INT_MAX)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= hn)) (PreH9 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= hn)) (PreH14 : (hn <= INT_MAX)) (PreH15 : (haystack > (0 : Int))) (PreH16 : (needle > (0 : Int))) (PreH17 : ((0 : Int) < mp)) (PreH18 : (mp <= needle_len)) (PreH19 : ((0 : Int) <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : ((mp + suffix) <= needle_len)) ,
  ((( &( "shift" ) )) # Int |->_)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (((needle_len - suffix) + 1)))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def two_way_long_needle_safety_wit_72 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (j : Int) (period : Int) (suffix : Int) (retval : Int) (next : Int) ,
forall (PreH1 : (haystack_len <= next)) (PreH2 : (next <= hn)) (PreH3 : (retval = 1)) (PreH4 : ((j + needle_len) <= next)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH6 : (needle_len <= haystack_len)) (PreH7 : (haystack_len <= hn)) (PreH8 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (period) (j)) X)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH10 : (haystack > (0 : Int))) (PreH11 : (needle > (0 : Int))) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= hn)) (PreH14 : (hn <= INT_MAX)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= hn)) (PreH17 : (j <= haystack_len)) (PreH18 : ((0 : Int) < suffix)) (PreH19 : ((0 : Int) <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : ((0 : Int) < period)) (PreH22 : (period <= needle_len)) (PreH23 : (retval = (0 : Int))) ,
  ((( &( "haystack_len" ) )) # UInt64 |-> (next))
  ** (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "period" ) )) # Int |-> (period))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "shift" ) )) # Int |->_)
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full needle needle_len needle0)
|--
  “ False ”

noncomputable def two_way_long_needle_safety_wit_73 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (j : Int) (period : Int) (suffix : Int) (retval : Int) (next : Int) ,
forall (PreH1 : (haystack_len <= next)) (PreH2 : (next <= hn)) (PreH3 : (retval = (0 : Int))) (PreH4 : (next = hn)) (PreH5 : (hn < (j + needle_len))) (PreH6 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= hn)) (PreH9 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (period) (j)) X)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH11 : (haystack > (0 : Int))) (PreH12 : (needle > (0 : Int))) (PreH13 : (32 < needle_len)) (PreH14 : (needle_len <= hn)) (PreH15 : (hn <= INT_MAX)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= hn)) (PreH18 : (j <= haystack_len)) (PreH19 : ((0 : Int) < suffix)) (PreH20 : ((0 : Int) <= suffix)) (PreH21 : (suffix < needle_len)) (PreH22 : ((0 : Int) < period)) (PreH23 : (period <= needle_len)) (PreH24 : (retval ≠ (0 : Int))) ,
  ((( &( "haystack_len" ) )) # UInt64 |-> (next))
  ** (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "period" ) )) # Int |-> (period))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "shift" ) )) # Int |->_)
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full needle needle_len needle0)
|--
  “ False ”

noncomputable def two_way_long_needle_safety_wit_74 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (period) (j)) X)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH6 : (haystack > (0 : Int))) (PreH7 : (needle > (0 : Int))) (PreH8 : (32 < needle_len)) (PreH9 : (needle_len <= hn)) (PreH10 : (hn <= INT_MAX)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= (hn - needle_len))) (PreH13 : ((j + needle_len) <= haystack_len)) (PreH14 : ((0 : Int) <= ((j + needle_len) - 1))) (PreH15 : (((j + needle_len) - 1) < hn)) (PreH16 : ((0 : Int) <= ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))))) (PreH17 : (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) < 256)) (PreH18 : ((0 : Int) < suffix)) (PreH19 : ((0 : Int) <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : ((0 : Int) < period)) (PreH22 : (period <= needle_len)) ,
  ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "period" ) )) # Int |-> (period))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "pneedle" ) )) # Ptr |->_)
  ** ((( &( "phaystack" ) )) # Ptr |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "shift" ) )) # Int |->_)
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.missing_i haystack ((j + needle_len) - 1) (0 : Int) hn hay0)
  ** (((haystack + (((j + needle_len) - 1) * sizeof(UCHAR)))) # UChar |-> (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int)))))
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (((j + needle_len) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((j + needle_len) - 1)) ”

noncomputable def two_way_long_needle_safety_wit_75 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (period) (j)) X)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH6 : (haystack > (0 : Int))) (PreH7 : (needle > (0 : Int))) (PreH8 : (32 < needle_len)) (PreH9 : (needle_len <= hn)) (PreH10 : (hn <= INT_MAX)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= (hn - needle_len))) (PreH13 : ((j + needle_len) <= haystack_len)) (PreH14 : ((0 : Int) <= ((j + needle_len) - 1))) (PreH15 : (((j + needle_len) - 1) < hn)) (PreH16 : ((0 : Int) <= ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))))) (PreH17 : (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) < 256)) (PreH18 : ((0 : Int) < suffix)) (PreH19 : ((0 : Int) <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : ((0 : Int) < period)) (PreH22 : (period <= needle_len)) ,
  ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "period" ) )) # Int |-> (period))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "pneedle" ) )) # Ptr |->_)
  ** ((( &( "phaystack" ) )) # Ptr |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "shift" ) )) # Int |->_)
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.missing_i haystack ((j + needle_len) - 1) (0 : Int) hn hay0)
  ** (((haystack + (((j + needle_len) - 1) * sizeof(UCHAR)))) # UChar |-> (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int)))))
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ((j + needle_len) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + needle_len)) ”

noncomputable def two_way_long_needle_safety_wit_76 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (period) (j)) X)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH6 : (haystack > (0 : Int))) (PreH7 : (needle > (0 : Int))) (PreH8 : (32 < needle_len)) (PreH9 : (needle_len <= hn)) (PreH10 : (hn <= INT_MAX)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= (hn - needle_len))) (PreH13 : ((j + needle_len) <= haystack_len)) (PreH14 : ((0 : Int) <= ((j + needle_len) - 1))) (PreH15 : (((j + needle_len) - 1) < hn)) (PreH16 : ((0 : Int) <= ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))))) (PreH17 : (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) < 256)) (PreH18 : ((0 : Int) < suffix)) (PreH19 : ((0 : Int) <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : ((0 : Int) < period)) (PreH22 : (period <= needle_len)) ,
  ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "period" ) )) # Int |-> (period))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "pneedle" ) )) # Ptr |->_)
  ** ((( &( "phaystack" ) )) # Ptr |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "shift" ) )) # Int |->_)
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.missing_i haystack ((j + needle_len) - 1) (0 : Int) hn hay0)
  ** (((haystack + (((j + needle_len) - 1) * sizeof(UCHAR)))) # UChar |-> (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int)))))
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def two_way_long_needle_safety_wit_77 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (period) (j)) X)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH6 : (haystack > (0 : Int))) (PreH7 : (needle > (0 : Int))) (PreH8 : (32 < needle_len)) (PreH9 : (needle_len <= hn)) (PreH10 : (hn <= INT_MAX)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= (hn - needle_len))) (PreH13 : ((j + needle_len) <= haystack_len)) (PreH14 : ((0 : Int) <= ((j + needle_len) - 1))) (PreH15 : (((j + needle_len) - 1) < hn)) (PreH16 : ((0 : Int) <= ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))))) (PreH17 : (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) < 256)) (PreH18 : ((0 : Int) < suffix)) (PreH19 : ((0 : Int) <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : ((0 : Int) < period)) (PreH22 : (period <= needle_len)) ,
  (ucharArray.full haystack hn hay0)
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "period" ) )) # Int |-> (period))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "pneedle" ) )) # Ptr |->_)
  ** ((( &( "phaystack" ) )) # Ptr |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "shift" ) )) # Int |-> ((Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int))))
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def two_way_long_needle_safety_wit_78 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (j : Int) (period : Int) (suffix : Int) (shift : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (period) (j)) X)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_rel_lib.valid_skip  hay0 needle0 j shift)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH7 : (haystack > (0 : Int))) (PreH8 : (needle > (0 : Int))) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= hn)) (PreH11 : (hn <= INT_MAX)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= (hn - needle_len))) (PreH14 : ((j + needle_len) <= haystack_len)) (PreH15 : ((0 : Int) < shift)) (PreH16 : (shift <= needle_len)) (PreH17 : ((0 : Int) < suffix)) (PreH18 : ((0 : Int) <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : ((0 : Int) < period)) (PreH21 : (period <= needle_len)) ,
  ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "period" ) )) # Int |-> (period))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "shift" ) )) # Int |-> (shift))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "pneedle" ) )) # Ptr |->_)
  ** ((( &( "phaystack" ) )) # Ptr |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ((j + shift) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + shift)) ”

noncomputable def two_way_long_needle_safety_wit_79 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (j : Int) (period : Int) (suffix : Int) (shift : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (period) (j)) X)) (PreH5 : (shift = (0 : Int))) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH8 : (haystack > (0 : Int))) (PreH9 : (needle > (0 : Int))) (PreH10 : (32 < needle_len)) (PreH11 : (needle_len <= hn)) (PreH12 : (hn <= INT_MAX)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= (hn - needle_len))) (PreH15 : ((j + needle_len) <= haystack_len)) (PreH16 : ((0 : Int) < suffix)) (PreH17 : ((0 : Int) <= suffix)) (PreH18 : (suffix < needle_len)) (PreH19 : ((0 : Int) < period)) (PreH20 : (period <= needle_len)) ,
  ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "period" ) )) # Int |-> (period))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "shift" ) )) # Int |-> (shift))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (suffix * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |->_)
  ** ((( &( "i" ) )) # Int |-> (suffix))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ((suffix + j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (suffix + j)) ”

noncomputable def two_way_long_needle_safety_wit_80 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_right  (hay0) (needle0) (suffix) (period) (j) (i)) X)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH7 : (haystack > (0 : Int))) (PreH8 : (needle > (0 : Int))) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= hn)) (PreH11 : (hn <= INT_MAX)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= (hn - needle_len))) (PreH14 : ((j + needle_len) <= haystack_len)) (PreH15 : ((0 : Int) < suffix)) (PreH16 : ((0 : Int) <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : (suffix <= i)) (PreH19 : (i <= (needle_len - 1))) (PreH20 : ((0 : Int) <= (i + j))) (PreH21 : ((i + j) < hn)) (PreH22 : ((0 : Int) < period)) (PreH23 : (period <= needle_len)) ,
  ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "period" ) )) # Int |-> (period))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ((needle_len - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (needle_len - 1)) ”

noncomputable def two_way_long_needle_safety_wit_81 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_right  (hay0) (needle0) (suffix) (period) (j) (i)) X)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH7 : (haystack > (0 : Int))) (PreH8 : (needle > (0 : Int))) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= hn)) (PreH11 : (hn <= INT_MAX)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= (hn - needle_len))) (PreH14 : ((j + needle_len) <= haystack_len)) (PreH15 : ((0 : Int) < suffix)) (PreH16 : ((0 : Int) <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : (suffix <= i)) (PreH19 : (i <= (needle_len - 1))) (PreH20 : ((0 : Int) <= (i + j))) (PreH21 : ((i + j) < hn)) (PreH22 : ((0 : Int) < period)) (PreH23 : (period <= needle_len)) ,
  ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "period" ) )) # Int |-> (period))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def two_way_long_needle_safety_wit_82 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : ((Znth i needle0 (0 : Int)) = (Znth (i + j) hay0 (0 : Int)))) (PreH2 : (i < (needle_len - 1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_right  (hay0) (needle0) (suffix) (period) (j) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH9 : (haystack > (0 : Int))) (PreH10 : (needle > (0 : Int))) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= hn)) (PreH13 : (hn <= INT_MAX)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= (hn - needle_len))) (PreH16 : ((j + needle_len) <= haystack_len)) (PreH17 : ((0 : Int) < suffix)) (PreH18 : ((0 : Int) <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : (suffix <= i)) (PreH21 : (i <= (needle_len - 1))) (PreH22 : ((0 : Int) <= (i + j))) (PreH23 : ((i + j) < hn)) (PreH24 : ((0 : Int) < period)) (PreH25 : (period <= needle_len)) ,
  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "period" ) )) # Int |-> (period))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def two_way_long_needle_safety_wit_83 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : ((Znth i needle0 (0 : Int)) = (Znth (i + j) hay0 (0 : Int)))) (PreH2 : (i < (needle_len - 1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_right  (hay0) (needle0) (suffix) (period) (j) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH9 : (haystack > (0 : Int))) (PreH10 : (needle > (0 : Int))) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= hn)) (PreH13 : (hn <= INT_MAX)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= (hn - needle_len))) (PreH16 : ((j + needle_len) <= haystack_len)) (PreH17 : ((0 : Int) < suffix)) (PreH18 : ((0 : Int) <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : (suffix <= i)) (PreH21 : (i <= (needle_len - 1))) (PreH22 : ((0 : Int) <= (i + j))) (PreH23 : ((i + j) < hn)) (PreH24 : ((0 : Int) < period)) (PreH25 : (period <= needle_len)) ,
  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "period" ) )) # Int |-> (period))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + ((i + 1) * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def two_way_long_needle_safety_wit_84 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : ((Znth i needle0 (0 : Int)) = (Znth (i + j) hay0 (0 : Int)))) (PreH2 : (i < (needle_len - 1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_right  (hay0) (needle0) (suffix) (period) (j) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH9 : (haystack > (0 : Int))) (PreH10 : (needle > (0 : Int))) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= hn)) (PreH13 : (hn <= INT_MAX)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= (hn - needle_len))) (PreH16 : ((j + needle_len) <= haystack_len)) (PreH17 : ((0 : Int) < suffix)) (PreH18 : ((0 : Int) <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : (suffix <= i)) (PreH21 : (i <= (needle_len - 1))) (PreH22 : ((0 : Int) <= (i + j))) (PreH23 : ((i + j) < hn)) (PreH24 : ((0 : Int) < period)) (PreH25 : (period <= needle_len)) ,
  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "period" ) )) # Int |-> (period))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + ((i + 1) * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + (((i + j) + 1) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def two_way_long_needle_safety_wit_85 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : ((Znth i needle0 (0 : Int)) = (Znth (i + j) hay0 (0 : Int)))) (PreH2 : (i < (needle_len - 1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_right  (hay0) (needle0) (suffix) (period) (j) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH9 : (haystack > (0 : Int))) (PreH10 : (needle > (0 : Int))) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= hn)) (PreH13 : (hn <= INT_MAX)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= (hn - needle_len))) (PreH16 : ((j + needle_len) <= haystack_len)) (PreH17 : ((0 : Int) < suffix)) (PreH18 : ((0 : Int) <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : (suffix <= i)) (PreH21 : (i <= (needle_len - 1))) (PreH22 : ((0 : Int) <= (i + j))) (PreH23 : ((i + j) < hn)) (PreH24 : ((0 : Int) < period)) (PreH25 : (period <= needle_len)) ,
  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "period" ) )) # Int |-> (period))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + ((i + 1) * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + (((i + j) + 1) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def two_way_long_needle_safety_wit_86 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : ((Znth i needle0 (0 : Int)) ≠ (Znth (i + j) hay0 (0 : Int)))) (PreH2 : (i < (needle_len - 1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_right  (hay0) (needle0) (suffix) (period) (j) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH9 : (haystack > (0 : Int))) (PreH10 : (needle > (0 : Int))) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= hn)) (PreH13 : (hn <= INT_MAX)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= (hn - needle_len))) (PreH16 : ((j + needle_len) <= haystack_len)) (PreH17 : ((0 : Int) < suffix)) (PreH18 : ((0 : Int) <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : (suffix <= i)) (PreH21 : (i <= (needle_len - 1))) (PreH22 : ((0 : Int) <= (i + j))) (PreH23 : ((i + j) < hn)) (PreH24 : ((0 : Int) < period)) (PreH25 : (period <= needle_len)) ,
  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "period" ) )) # Int |-> (period))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ((needle_len - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (needle_len - 1)) ”

noncomputable def two_way_long_needle_safety_wit_87 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : (i >= (needle_len - 1))) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH3 : (needle_len <= haystack_len)) (PreH4 : (haystack_len <= hn)) (PreH5 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_right  (hay0) (needle0) (suffix) (period) (j) (i)) X)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH8 : (haystack > (0 : Int))) (PreH9 : (needle > (0 : Int))) (PreH10 : (32 < needle_len)) (PreH11 : (needle_len <= hn)) (PreH12 : (hn <= INT_MAX)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= (hn - needle_len))) (PreH15 : ((j + needle_len) <= haystack_len)) (PreH16 : ((0 : Int) < suffix)) (PreH17 : ((0 : Int) <= suffix)) (PreH18 : (suffix < needle_len)) (PreH19 : (suffix <= i)) (PreH20 : (i <= (needle_len - 1))) (PreH21 : ((0 : Int) <= (i + j))) (PreH22 : ((i + j) < hn)) (PreH23 : ((0 : Int) < period)) (PreH24 : (period <= needle_len)) ,
  ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "period" ) )) # Int |-> (period))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ((needle_len - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (needle_len - 1)) ”

noncomputable def two_way_long_needle_safety_wit_88 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : (i >= (needle_len - 1))) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH3 : (needle_len <= haystack_len)) (PreH4 : (haystack_len <= hn)) (PreH5 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_right  (hay0) (needle0) (suffix) (period) (j) (i)) X)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH8 : (haystack > (0 : Int))) (PreH9 : (needle > (0 : Int))) (PreH10 : (32 < needle_len)) (PreH11 : (needle_len <= hn)) (PreH12 : (hn <= INT_MAX)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= (hn - needle_len))) (PreH15 : ((j + needle_len) <= haystack_len)) (PreH16 : ((0 : Int) < suffix)) (PreH17 : ((0 : Int) <= suffix)) (PreH18 : (suffix < needle_len)) (PreH19 : (suffix <= i)) (PreH20 : (i <= (needle_len - 1))) (PreH21 : ((0 : Int) <= (i + j))) (PreH22 : ((i + j) < hn)) (PreH23 : ((0 : Int) < period)) (PreH24 : (period <= needle_len)) ,
  ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "period" ) )) # Int |-> (period))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def two_way_long_needle_safety_wit_89 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : ((Znth i needle0 (0 : Int)) ≠ (Znth (i + j) hay0 (0 : Int)))) (PreH2 : (i < (needle_len - 1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_right  (hay0) (needle0) (suffix) (period) (j) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH9 : (haystack > (0 : Int))) (PreH10 : (needle > (0 : Int))) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= hn)) (PreH13 : (hn <= INT_MAX)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= (hn - needle_len))) (PreH16 : ((j + needle_len) <= haystack_len)) (PreH17 : ((0 : Int) < suffix)) (PreH18 : ((0 : Int) <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : (suffix <= i)) (PreH21 : (i <= (needle_len - 1))) (PreH22 : ((0 : Int) <= (i + j))) (PreH23 : ((i + j) < hn)) (PreH24 : ((0 : Int) < period)) (PreH25 : (period <= needle_len)) ,
  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "period" ) )) # Int |-> (period))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def two_way_long_needle_safety_wit_90 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : ((needle_len - 1) > i)) (PreH2 : (i >= (needle_len - 1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_right  (hay0) (needle0) (suffix) (period) (j) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH9 : (haystack > (0 : Int))) (PreH10 : (needle > (0 : Int))) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= hn)) (PreH13 : (hn <= INT_MAX)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= (hn - needle_len))) (PreH16 : ((j + needle_len) <= haystack_len)) (PreH17 : ((0 : Int) < suffix)) (PreH18 : ((0 : Int) <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : (suffix <= i)) (PreH21 : (i <= (needle_len - 1))) (PreH22 : ((0 : Int) <= (i + j))) (PreH23 : ((i + j) < hn)) (PreH24 : ((0 : Int) < period)) (PreH25 : (period <= needle_len)) ,
  ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "period" ) )) # Int |-> (period))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ False ”

noncomputable def two_way_long_needle_safety_wit_91 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : ((needle_len - 1) <= i)) (PreH2 : ((Znth i needle0 (0 : Int)) ≠ (Znth (i + j) hay0 (0 : Int)))) (PreH3 : (i < (needle_len - 1))) (PreH4 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= hn)) (PreH7 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_right  (hay0) (needle0) (suffix) (period) (j) (i)) X)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH10 : (haystack > (0 : Int))) (PreH11 : (needle > (0 : Int))) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= hn)) (PreH14 : (hn <= INT_MAX)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (hn - needle_len))) (PreH17 : ((j + needle_len) <= haystack_len)) (PreH18 : ((0 : Int) < suffix)) (PreH19 : ((0 : Int) <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : (suffix <= i)) (PreH22 : (i <= (needle_len - 1))) (PreH23 : ((0 : Int) <= (i + j))) (PreH24 : ((i + j) < hn)) (PreH25 : ((0 : Int) < period)) (PreH26 : (period <= needle_len)) ,
  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "period" ) )) # Int |-> (period))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ False ”

noncomputable def two_way_long_needle_safety_wit_92 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : ((needle_len - 1) <= i)) (PreH2 : (i >= (needle_len - 1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_right  (hay0) (needle0) (suffix) (period) (j) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH9 : (haystack > (0 : Int))) (PreH10 : (needle > (0 : Int))) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= hn)) (PreH13 : (hn <= INT_MAX)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= (hn - needle_len))) (PreH16 : ((j + needle_len) <= haystack_len)) (PreH17 : ((0 : Int) < suffix)) (PreH18 : ((0 : Int) <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : (suffix <= i)) (PreH21 : (i <= (needle_len - 1))) (PreH22 : ((0 : Int) <= (i + j))) (PreH23 : ((i + j) < hn)) (PreH24 : ((0 : Int) < period)) (PreH25 : (period <= needle_len)) ,
  ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "period" ) )) # Int |-> (period))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ((suffix - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (suffix - 1)) ”

noncomputable def two_way_long_needle_safety_wit_93 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : ((needle_len - 1) <= i)) (PreH2 : (i >= (needle_len - 1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_right  (hay0) (needle0) (suffix) (period) (j) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH9 : (haystack > (0 : Int))) (PreH10 : (needle > (0 : Int))) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= hn)) (PreH13 : (hn <= INT_MAX)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= (hn - needle_len))) (PreH16 : ((j + needle_len) <= haystack_len)) (PreH17 : ((0 : Int) < suffix)) (PreH18 : ((0 : Int) <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : (suffix <= i)) (PreH21 : (i <= (needle_len - 1))) (PreH22 : ((0 : Int) <= (i + j))) (PreH23 : ((i + j) < hn)) (PreH24 : ((0 : Int) < period)) (PreH25 : (period <= needle_len)) ,
  ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "period" ) )) # Int |-> (period))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def two_way_long_needle_safety_wit_94 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : ((needle_len - 1) <= i)) (PreH2 : (i >= (needle_len - 1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_right  (hay0) (needle0) (suffix) (period) (j) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH9 : (haystack > (0 : Int))) (PreH10 : (needle > (0 : Int))) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= hn)) (PreH13 : (hn <= INT_MAX)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= (hn - needle_len))) (PreH16 : ((j + needle_len) <= haystack_len)) (PreH17 : ((0 : Int) < suffix)) (PreH18 : ((0 : Int) <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : (suffix <= i)) (PreH21 : (i <= (needle_len - 1))) (PreH22 : ((0 : Int) <= (i + j))) (PreH23 : ((i + j) < hn)) (PreH24 : ((0 : Int) < period)) (PreH25 : (period <= needle_len)) ,
  ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> ((suffix - 1)))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "period" ) )) # Int |-> (period))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + ((suffix - 1) * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (((suffix - 1) + j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((suffix - 1) + j)) ”

noncomputable def two_way_long_needle_safety_wit_95 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_left  (hay0) (needle0) (suffix) (period) (j) ((0 : Int)) (i)) X)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH6 : (haystack > (0 : Int))) (PreH7 : (needle > (0 : Int))) (PreH8 : (32 < needle_len)) (PreH9 : (needle_len <= hn)) (PreH10 : (hn <= INT_MAX)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= (hn - needle_len))) (PreH13 : ((j + needle_len) <= haystack_len)) (PreH14 : ((0 : Int) < suffix)) (PreH15 : ((0 : Int) <= suffix)) (PreH16 : (suffix < needle_len)) (PreH17 : ((0 : Int) <= (i + 1))) (PreH18 : ((i + 1) <= suffix)) (PreH19 : ((0 : Int) <= ((i + 1) + j))) (PreH20 : (((i + 1) + j) <= hn)) (PreH21 : ((0 : Int) < period)) (PreH22 : (period <= needle_len)) ,
  ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "period" ) )) # Int |-> (period))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def two_way_long_needle_safety_wit_96 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_left  (hay0) (needle0) (suffix) (period) (j) ((0 : Int)) (i)) X)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH6 : (haystack > (0 : Int))) (PreH7 : (needle > (0 : Int))) (PreH8 : (32 < needle_len)) (PreH9 : (needle_len <= hn)) (PreH10 : (hn <= INT_MAX)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= (hn - needle_len))) (PreH13 : ((j + needle_len) <= haystack_len)) (PreH14 : ((0 : Int) < suffix)) (PreH15 : ((0 : Int) <= suffix)) (PreH16 : (suffix < needle_len)) (PreH17 : ((0 : Int) <= (i + 1))) (PreH18 : ((i + 1) <= suffix)) (PreH19 : ((0 : Int) <= ((i + 1) + j))) (PreH20 : (((i + 1) + j) <= hn)) (PreH21 : ((0 : Int) < period)) (PreH22 : (period <= needle_len)) ,
  ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "period" ) )) # Int |-> (period))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def two_way_long_needle_safety_wit_97 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : ((Znth i needle0 (0 : Int)) = (Znth (i + j) hay0 (0 : Int)))) (PreH2 : (i ≠ (-1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_left  (hay0) (needle0) (suffix) (period) (j) ((0 : Int)) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH8 : (haystack > (0 : Int))) (PreH9 : (needle > (0 : Int))) (PreH10 : (32 < needle_len)) (PreH11 : (needle_len <= hn)) (PreH12 : (hn <= INT_MAX)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= (hn - needle_len))) (PreH15 : ((j + needle_len) <= haystack_len)) (PreH16 : ((0 : Int) < suffix)) (PreH17 : ((0 : Int) <= suffix)) (PreH18 : (suffix < needle_len)) (PreH19 : ((0 : Int) <= (i + 1))) (PreH20 : ((i + 1) <= suffix)) (PreH21 : ((0 : Int) <= ((i + 1) + j))) (PreH22 : (((i + 1) + j) <= hn)) (PreH23 : ((0 : Int) < period)) (PreH24 : (period <= needle_len)) ,
  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "period" ) )) # Int |-> (period))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def two_way_long_needle_safety_wit_98 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : ((Znth i needle0 (0 : Int)) = (Znth (i + j) hay0 (0 : Int)))) (PreH2 : (i ≠ (-1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_left  (hay0) (needle0) (suffix) (period) (j) ((0 : Int)) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH8 : (haystack > (0 : Int))) (PreH9 : (needle > (0 : Int))) (PreH10 : (32 < needle_len)) (PreH11 : (needle_len <= hn)) (PreH12 : (hn <= INT_MAX)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= (hn - needle_len))) (PreH15 : ((j + needle_len) <= haystack_len)) (PreH16 : ((0 : Int) < suffix)) (PreH17 : ((0 : Int) <= suffix)) (PreH18 : (suffix < needle_len)) (PreH19 : ((0 : Int) <= (i + 1))) (PreH20 : ((i + 1) <= suffix)) (PreH21 : ((0 : Int) <= ((i + 1) + j))) (PreH22 : (((i + 1) + j) <= hn)) (PreH23 : ((0 : Int) < period)) (PreH24 : (period <= needle_len)) ,
  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "period" ) )) # Int |-> (period))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + ((i + (-1)) * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def two_way_long_needle_safety_wit_99 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : ((Znth i needle0 (0 : Int)) = (Znth (i + j) hay0 (0 : Int)))) (PreH2 : (i ≠ (-1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_left  (hay0) (needle0) (suffix) (period) (j) ((0 : Int)) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH8 : (haystack > (0 : Int))) (PreH9 : (needle > (0 : Int))) (PreH10 : (32 < needle_len)) (PreH11 : (needle_len <= hn)) (PreH12 : (hn <= INT_MAX)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= (hn - needle_len))) (PreH15 : ((j + needle_len) <= haystack_len)) (PreH16 : ((0 : Int) < suffix)) (PreH17 : ((0 : Int) <= suffix)) (PreH18 : (suffix < needle_len)) (PreH19 : ((0 : Int) <= (i + 1))) (PreH20 : ((i + 1) <= suffix)) (PreH21 : ((0 : Int) <= ((i + 1) + j))) (PreH22 : (((i + 1) + j) <= hn)) (PreH23 : ((0 : Int) < period)) (PreH24 : (period <= needle_len)) ,
  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "period" ) )) # Int |-> (period))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + ((i + (-1)) * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + (((i + j) + (-1)) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def two_way_long_needle_safety_wit_100 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : ((Znth i needle0 (0 : Int)) = (Znth (i + j) hay0 (0 : Int)))) (PreH2 : (i ≠ (-1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_left  (hay0) (needle0) (suffix) (period) (j) ((0 : Int)) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH8 : (haystack > (0 : Int))) (PreH9 : (needle > (0 : Int))) (PreH10 : (32 < needle_len)) (PreH11 : (needle_len <= hn)) (PreH12 : (hn <= INT_MAX)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= (hn - needle_len))) (PreH15 : ((j + needle_len) <= haystack_len)) (PreH16 : ((0 : Int) < suffix)) (PreH17 : ((0 : Int) <= suffix)) (PreH18 : (suffix < needle_len)) (PreH19 : ((0 : Int) <= (i + 1))) (PreH20 : ((i + 1) <= suffix)) (PreH21 : ((0 : Int) <= ((i + 1) + j))) (PreH22 : (((i + 1) + j) <= hn)) (PreH23 : ((0 : Int) < period)) (PreH24 : (period <= needle_len)) ,
  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "period" ) )) # Int |-> (period))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + ((i + (-1)) * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + (((i + j) + (-1)) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def two_way_long_needle_safety_wit_101 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : ((Znth i needle0 (0 : Int)) ≠ (Znth (i + j) hay0 (0 : Int)))) (PreH2 : (i ≠ (-1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_left  (hay0) (needle0) (suffix) (period) (j) ((0 : Int)) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH8 : (haystack > (0 : Int))) (PreH9 : (needle > (0 : Int))) (PreH10 : (32 < needle_len)) (PreH11 : (needle_len <= hn)) (PreH12 : (hn <= INT_MAX)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= (hn - needle_len))) (PreH15 : ((j + needle_len) <= haystack_len)) (PreH16 : ((0 : Int) < suffix)) (PreH17 : ((0 : Int) <= suffix)) (PreH18 : (suffix < needle_len)) (PreH19 : ((0 : Int) <= (i + 1))) (PreH20 : ((i + 1) <= suffix)) (PreH21 : ((0 : Int) <= ((i + 1) + j))) (PreH22 : (((i + 1) + j) <= hn)) (PreH23 : ((0 : Int) < period)) (PreH24 : (period <= needle_len)) ,
  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "period" ) )) # Int |-> (period))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def two_way_long_needle_safety_wit_102 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : (i = (-1))) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH3 : (needle_len <= haystack_len)) (PreH4 : (haystack_len <= hn)) (PreH5 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_left  (hay0) (needle0) (suffix) (period) (j) ((0 : Int)) (i)) X)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH7 : (haystack > (0 : Int))) (PreH8 : (needle > (0 : Int))) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= hn)) (PreH11 : (hn <= INT_MAX)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= (hn - needle_len))) (PreH14 : ((j + needle_len) <= haystack_len)) (PreH15 : ((0 : Int) < suffix)) (PreH16 : ((0 : Int) <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : ((0 : Int) <= (i + 1))) (PreH19 : ((i + 1) <= suffix)) (PreH20 : ((0 : Int) <= ((i + 1) + j))) (PreH21 : (((i + 1) + j) <= hn)) (PreH22 : ((0 : Int) < period)) (PreH23 : (period <= needle_len)) ,
  ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "period" ) )) # Int |-> (period))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def two_way_long_needle_safety_wit_103 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : (i = (-1))) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH3 : (needle_len <= haystack_len)) (PreH4 : (haystack_len <= hn)) (PreH5 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_left  (hay0) (needle0) (suffix) (period) (j) ((0 : Int)) (i)) X)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH7 : (haystack > (0 : Int))) (PreH8 : (needle > (0 : Int))) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= hn)) (PreH11 : (hn <= INT_MAX)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= (hn - needle_len))) (PreH14 : ((j + needle_len) <= haystack_len)) (PreH15 : ((0 : Int) < suffix)) (PreH16 : ((0 : Int) <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : ((0 : Int) <= (i + 1))) (PreH19 : ((i + 1) <= suffix)) (PreH20 : ((0 : Int) <= ((i + 1) + j))) (PreH21 : (((i + 1) + j) <= hn)) (PreH22 : ((0 : Int) < period)) (PreH23 : (period <= needle_len)) ,
  ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "period" ) )) # Int |-> (period))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def two_way_long_needle_safety_wit_104 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : ((Znth i needle0 (0 : Int)) ≠ (Znth (i + j) hay0 (0 : Int)))) (PreH2 : (i ≠ (-1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_left  (hay0) (needle0) (suffix) (period) (j) ((0 : Int)) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH8 : (haystack > (0 : Int))) (PreH9 : (needle > (0 : Int))) (PreH10 : (32 < needle_len)) (PreH11 : (needle_len <= hn)) (PreH12 : (hn <= INT_MAX)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= (hn - needle_len))) (PreH15 : ((j + needle_len) <= haystack_len)) (PreH16 : ((0 : Int) < suffix)) (PreH17 : ((0 : Int) <= suffix)) (PreH18 : (suffix < needle_len)) (PreH19 : ((0 : Int) <= (i + 1))) (PreH20 : ((i + 1) <= suffix)) (PreH21 : ((0 : Int) <= ((i + 1) + j))) (PreH22 : (((i + 1) + j) <= hn)) (PreH23 : ((0 : Int) < period)) (PreH24 : (period <= needle_len)) ,
  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "period" ) )) # Int |-> (period))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def two_way_long_needle_safety_wit_105 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : (i ≠ (-1))) (PreH2 : (i = (-1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_left  (hay0) (needle0) (suffix) (period) (j) ((0 : Int)) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH8 : (haystack > (0 : Int))) (PreH9 : (needle > (0 : Int))) (PreH10 : (32 < needle_len)) (PreH11 : (needle_len <= hn)) (PreH12 : (hn <= INT_MAX)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= (hn - needle_len))) (PreH15 : ((j + needle_len) <= haystack_len)) (PreH16 : ((0 : Int) < suffix)) (PreH17 : ((0 : Int) <= suffix)) (PreH18 : (suffix < needle_len)) (PreH19 : ((0 : Int) <= (i + 1))) (PreH20 : ((i + 1) <= suffix)) (PreH21 : ((0 : Int) <= ((i + 1) + j))) (PreH22 : (((i + 1) + j) <= hn)) (PreH23 : ((0 : Int) < period)) (PreH24 : (period <= needle_len)) ,
  ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "period" ) )) # Int |-> (period))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ False ”

noncomputable def two_way_long_needle_safety_wit_106 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : (i = (-1))) (PreH2 : ((Znth i needle0 (0 : Int)) ≠ (Znth (i + j) hay0 (0 : Int)))) (PreH3 : (i ≠ (-1))) (PreH4 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= hn)) (PreH7 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_left  (hay0) (needle0) (suffix) (period) (j) ((0 : Int)) (i)) X)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH9 : (haystack > (0 : Int))) (PreH10 : (needle > (0 : Int))) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= hn)) (PreH13 : (hn <= INT_MAX)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= (hn - needle_len))) (PreH16 : ((j + needle_len) <= haystack_len)) (PreH17 : ((0 : Int) < suffix)) (PreH18 : ((0 : Int) <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : ((0 : Int) <= (i + 1))) (PreH21 : ((i + 1) <= suffix)) (PreH22 : ((0 : Int) <= ((i + 1) + j))) (PreH23 : (((i + 1) + j) <= hn)) (PreH24 : ((0 : Int) < period)) (PreH25 : (period <= needle_len)) ,
  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "period" ) )) # Int |-> (period))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ False ”

noncomputable def two_way_long_needle_safety_wit_107 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : (i ≠ (-1))) (PreH2 : ((Znth i needle0 (0 : Int)) ≠ (Znth (i + j) hay0 (0 : Int)))) (PreH3 : (i ≠ (-1))) (PreH4 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= hn)) (PreH7 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_left  (hay0) (needle0) (suffix) (period) (j) ((0 : Int)) (i)) X)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH9 : (haystack > (0 : Int))) (PreH10 : (needle > (0 : Int))) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= hn)) (PreH13 : (hn <= INT_MAX)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= (hn - needle_len))) (PreH16 : ((j + needle_len) <= haystack_len)) (PreH17 : ((0 : Int) < suffix)) (PreH18 : ((0 : Int) <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : ((0 : Int) <= (i + 1))) (PreH21 : ((i + 1) <= suffix)) (PreH22 : ((0 : Int) <= ((i + 1) + j))) (PreH23 : (((i + 1) + j) <= hn)) (PreH24 : ((0 : Int) < period)) (PreH25 : (period <= needle_len)) ,
  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "period" ) )) # Int |-> (period))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ((j + period) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + period)) ”

noncomputable def two_way_long_needle_safety_wit_108 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : ((needle_len - 1) > i)) (PreH2 : ((Znth i needle0 (0 : Int)) ≠ (Znth (i + j) hay0 (0 : Int)))) (PreH3 : (i < (needle_len - 1))) (PreH4 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= hn)) (PreH7 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_right  (hay0) (needle0) (suffix) (period) (j) (i)) X)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH10 : (haystack > (0 : Int))) (PreH11 : (needle > (0 : Int))) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= hn)) (PreH14 : (hn <= INT_MAX)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (hn - needle_len))) (PreH17 : ((j + needle_len) <= haystack_len)) (PreH18 : ((0 : Int) < suffix)) (PreH19 : ((0 : Int) <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : (suffix <= i)) (PreH22 : (i <= (needle_len - 1))) (PreH23 : ((0 : Int) <= (i + j))) (PreH24 : ((i + j) < hn)) (PreH25 : ((0 : Int) < period)) (PreH26 : (period <= needle_len)) ,
  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "period" ) )) # Int |-> (period))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ((j + ((i - suffix) + 1)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + ((i - suffix) + 1))) ”

noncomputable def two_way_long_needle_safety_wit_109 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : ((needle_len - 1) > i)) (PreH2 : ((Znth i needle0 (0 : Int)) ≠ (Znth (i + j) hay0 (0 : Int)))) (PreH3 : (i < (needle_len - 1))) (PreH4 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= hn)) (PreH7 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_right  (hay0) (needle0) (suffix) (period) (j) (i)) X)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH10 : (haystack > (0 : Int))) (PreH11 : (needle > (0 : Int))) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= hn)) (PreH14 : (hn <= INT_MAX)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (hn - needle_len))) (PreH17 : ((j + needle_len) <= haystack_len)) (PreH18 : ((0 : Int) < suffix)) (PreH19 : ((0 : Int) <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : (suffix <= i)) (PreH22 : (i <= (needle_len - 1))) (PreH23 : ((0 : Int) <= (i + j))) (PreH24 : ((i + j) < hn)) (PreH25 : ((0 : Int) < period)) (PreH26 : (period <= needle_len)) ,
  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "period" ) )) # Int |-> (period))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (((i - suffix) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((i - suffix) + 1)) ”

noncomputable def two_way_long_needle_safety_wit_110 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : ((needle_len - 1) > i)) (PreH2 : ((Znth i needle0 (0 : Int)) ≠ (Znth (i + j) hay0 (0 : Int)))) (PreH3 : (i < (needle_len - 1))) (PreH4 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= hn)) (PreH7 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_right  (hay0) (needle0) (suffix) (period) (j) (i)) X)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH10 : (haystack > (0 : Int))) (PreH11 : (needle > (0 : Int))) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= hn)) (PreH14 : (hn <= INT_MAX)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (hn - needle_len))) (PreH17 : ((j + needle_len) <= haystack_len)) (PreH18 : ((0 : Int) < suffix)) (PreH19 : ((0 : Int) <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : (suffix <= i)) (PreH22 : (i <= (needle_len - 1))) (PreH23 : ((0 : Int) <= (i + j))) (PreH24 : ((i + j) < hn)) (PreH25 : ((0 : Int) < period)) (PreH26 : (period <= needle_len)) ,
  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "period" ) )) # Int |-> (period))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ((i - suffix) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - suffix)) ”

noncomputable def two_way_long_needle_safety_wit_111 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : ((needle_len - 1) > i)) (PreH2 : ((Znth i needle0 (0 : Int)) ≠ (Znth (i + j) hay0 (0 : Int)))) (PreH3 : (i < (needle_len - 1))) (PreH4 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= hn)) (PreH7 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_right  (hay0) (needle0) (suffix) (period) (j) (i)) X)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH10 : (haystack > (0 : Int))) (PreH11 : (needle > (0 : Int))) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= hn)) (PreH14 : (hn <= INT_MAX)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (hn - needle_len))) (PreH17 : ((j + needle_len) <= haystack_len)) (PreH18 : ((0 : Int) < suffix)) (PreH19 : ((0 : Int) <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : (suffix <= i)) (PreH22 : (i <= (needle_len - 1))) (PreH23 : ((0 : Int) <= (i + j))) (PreH24 : ((i + j) < hn)) (PreH25 : ((0 : Int) < period)) (PreH26 : (period <= needle_len)) ,
  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "period" ) )) # Int |-> (period))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def two_way_long_needle_safety_wit_112 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (memory : Int) (j : Int) (suffix : Int) (retval : Int) (next : Int) ,
forall (PreH1 : (haystack_len <= next)) (PreH2 : (next <= hn)) (PreH3 : (retval = (0 : Int))) (PreH4 : (next = hn)) (PreH5 : (hn < (j + needle_len))) (PreH6 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= hn)) (PreH9 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH12 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH13 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH14 : (haystack > (0 : Int))) (PreH15 : (needle > (0 : Int))) (PreH16 : (32 < needle_len)) (PreH17 : (needle_len <= hn)) (PreH18 : (hn <= INT_MAX)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= hn)) (PreH21 : (j <= haystack_len)) (PreH22 : ((0 : Int) < mp)) (PreH23 : (mp <= needle_len)) (PreH24 : ((0 : Int) <= suffix)) (PreH25 : (suffix < needle_len)) (PreH26 : ((0 : Int) <= memory)) (PreH27 : (memory < needle_len)) (PreH28 : (retval = (0 : Int))) ,
  ((( &( "haystack_len" ) )) # UInt64 |-> (next))
  ** (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |-> (mp))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full needle needle_len needle0)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def two_way_long_needle_safety_wit_113 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (j : Int) (period : Int) (suffix : Int) (retval : Int) (next : Int) ,
forall (PreH1 : (haystack_len <= next)) (PreH2 : (next <= hn)) (PreH3 : (retval = (0 : Int))) (PreH4 : (next = hn)) (PreH5 : (hn < (j + needle_len))) (PreH6 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= hn)) (PreH9 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (period) (j)) X)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH11 : (haystack > (0 : Int))) (PreH12 : (needle > (0 : Int))) (PreH13 : (32 < needle_len)) (PreH14 : (needle_len <= hn)) (PreH15 : (hn <= INT_MAX)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= hn)) (PreH18 : (j <= haystack_len)) (PreH19 : ((0 : Int) < suffix)) (PreH20 : ((0 : Int) <= suffix)) (PreH21 : (suffix < needle_len)) (PreH22 : ((0 : Int) < period)) (PreH23 : (period <= needle_len)) (PreH24 : (retval = (0 : Int))) ,
  ((( &( "haystack_len" ) )) # UInt64 |-> (next))
  ** (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "period" ) )) # Int |-> (period))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "i" ) )) # Int |->_)
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full needle needle_len needle0)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def two_way_long_needle_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (nn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (haystack_len : Int) (needle : Int) (needle_len : Int) (retval : Int) (mp : Int) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (retval) (mp)))) X)) (PreH2 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (retval) (mp)))) (PreH3 : ((0 : Int) < mp)) (PreH4 : (mp <= needle_len)) (PreH5 : ((0 : Int) <= retval)) (PreH6 : (retval < needle_len)) (PreH7 : ((mp + retval) <= needle_len)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH9 : (needle_len <= haystack_len)) (PreH10 : (haystack_len <= hn)) (PreH11 : (needle_len = nn)) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= hn)) (PreH14 : (hn <= INT_MAX)) (PreH15 : (haystack > (0 : Int))) (PreH16 : (needle > (0 : Int))) (PreH17 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_prog  (hay0) (needle0)) X)) ,
  (ucharArray.full needle needle_len needle0)
  ** (intArray.undef_full ( &( "shift_table" ) ) 256)
  ** (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (retval) (mp)))) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (retval) (mp))) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 256) ” &&
  “ ((0 : Int) < mp) ” &&
  “ (mp <= needle_len) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < needle_len) ” &&
  “ ((mp + retval) <= needle_len) ”
  &&  (intArray.seg ( &( "shift_table" ) ) (0 : Int) (0 : Int) ((@repeat_Z Int) (needle_len) ((0 : Int))))
  ** (intArray.undef_seg ( &( "shift_table" ) ) (0 : Int) 256)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
) ∨
(
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (nn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (haystack_len : Int) (needle : Int) (needle_len : Int) (retval : Int) (mp : Int) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (retval) (mp)))) X)) (PreH2 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (retval) (mp)))) (PreH3 : ((0 : Int) < mp)) (PreH4 : (mp <= needle_len)) (PreH5 : ((0 : Int) <= retval)) (PreH6 : (retval < needle_len)) (PreH7 : ((mp + retval) <= needle_len)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH9 : (needle_len <= haystack_len)) (PreH10 : (haystack_len <= hn)) (PreH11 : (needle_len = nn)) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= hn)) (PreH14 : (hn <= INT_MAX)) (PreH15 : (haystack > (0 : Int))) (PreH16 : (needle > (0 : Int))) (PreH17 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_prog  (hay0) (needle0)) X)) ,
  TT && emp 
|--
  “ (((@repeat_Z Int) (nn) ((0 : Int))) = (@List.nil Int)) ”
  &&  emp
)

noncomputable def two_way_long_needle_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (nn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (haystack_len : Int) (needle : Int) (needle_len : Int) (retval : Int) (mp : Int) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (retval) (mp)))) X)) (PreH2 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (retval) (mp)))) (PreH3 : ((0 : Int) < mp)) (PreH4 : (mp <= needle_len)) (PreH5 : ((0 : Int) <= retval)) (PreH6 : (retval < needle_len)) (PreH7 : ((mp + retval) <= needle_len)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH9 : (needle_len <= haystack_len)) (PreH10 : (haystack_len <= hn)) (PreH11 : (needle_len = nn)) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= hn)) (PreH14 : (hn <= INT_MAX)) (PreH15 : (haystack > (0 : Int))) (PreH16 : (needle > (0 : Int))) (PreH17 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_prog  (hay0) (needle0)) X)) ,
  (((@repeat_Z Int) (nn) ((0 : Int))) = (@List.nil Int))

noncomputable def two_way_long_needle_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (haystack_len : Int) (suffix : Int) (i : Int) ,
forall (PreH1 : (i < (Z.shiftl 1 8))) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH3 : (needle_len <= haystack_len)) (PreH4 : (haystack_len <= hn)) (PreH5 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH7 : (32 < needle_len)) (PreH8 : (needle_len <= hn)) (PreH9 : (hn <= INT_MAX)) (PreH10 : (haystack > (0 : Int))) (PreH11 : (needle > (0 : Int))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= 256)) (PreH14 : ((0 : Int) < mp)) (PreH15 : (mp <= needle_len)) (PreH16 : ((0 : Int) <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : ((mp + suffix) <= needle_len)) ,
  (intArray.seg ( &( "shift_table" ) ) (0 : Int) (i + 1) (((@repeat_Z Int) (needle_len) (i)) ++ (needle_len :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "shift_table" ) ) (i + 1) 256)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp))) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= 256) ” &&
  “ ((0 : Int) < mp) ” &&
  “ (mp <= needle_len) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (suffix < needle_len) ” &&
  “ ((mp + suffix) <= needle_len) ”
  &&  (intArray.seg ( &( "shift_table" ) ) (0 : Int) (i + 1) ((@repeat_Z Int) (needle_len) ((i + 1))))
  ** (intArray.undef_seg ( &( "shift_table" ) ) (i + 1) 256)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
) ∨
(
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (haystack_len : Int) (suffix : Int) (i : Int) ,
forall (PreH1 : (i < (Z.shiftl 1 8))) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH3 : (needle_len <= haystack_len)) (PreH4 : (haystack_len <= hn)) (PreH5 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH7 : (32 < needle_len)) (PreH8 : (needle_len <= hn)) (PreH9 : (hn <= INT_MAX)) (PreH10 : (haystack > (0 : Int))) (PreH11 : (needle > (0 : Int))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= 256)) (PreH14 : ((0 : Int) < mp)) (PreH15 : (mp <= needle_len)) (PreH16 : ((0 : Int) <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : ((mp + suffix) <= needle_len)) ,
  TT && emp 
|--
  “ ((((@repeat_Z Int) (needle_len) (i)) ++ (needle_len :: (@List.nil Int))) = ((@repeat_Z Int) (needle_len) ((i + 1)))) ”
  &&  emp
)

noncomputable def two_way_long_needle_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (haystack_len : Int) (suffix : Int) (i : Int) ,
forall (PreH1 : (i < (Z.shiftl 1 8))) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH3 : (needle_len <= haystack_len)) (PreH4 : (haystack_len <= hn)) (PreH5 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH7 : (32 < needle_len)) (PreH8 : (needle_len <= hn)) (PreH9 : (hn <= INT_MAX)) (PreH10 : (haystack > (0 : Int))) (PreH11 : (needle > (0 : Int))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= 256)) (PreH14 : ((0 : Int) < mp)) (PreH15 : (mp <= needle_len)) (PreH16 : ((0 : Int) <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : ((mp + suffix) <= needle_len)) ,
  ((((@repeat_Z Int) (needle_len) (i)) ++ (needle_len :: (@List.nil Int))) = ((@repeat_Z Int) (needle_len) ((i + 1))))

noncomputable def two_way_long_needle_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (haystack_len : Int) (suffix : Int) (i : Int) ,
forall (PreH1 : (i >= (Z.shiftl 1 8))) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH3 : (needle_len <= haystack_len)) (PreH4 : (haystack_len <= hn)) (PreH5 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH7 : (32 < needle_len)) (PreH8 : (needle_len <= hn)) (PreH9 : (hn <= INT_MAX)) (PreH10 : (haystack > (0 : Int))) (PreH11 : (needle > (0 : Int))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= 256)) (PreH14 : ((0 : Int) < mp)) (PreH15 : (mp <= needle_len)) (PreH16 : ((0 : Int) <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : ((mp + suffix) <= needle_len)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg ( &( "shift_table" ) ) (0 : Int) i ((@repeat_Z Int) (needle_len) (i)))
  ** (intArray.undef_seg ( &( "shift_table" ) ) i 256)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  EX table : (List Int),
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp))) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_build_prefix  needle0 (0 : Int) table) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ ((0 : Int) < mp) ” &&
  “ (mp <= needle_len) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (suffix < needle_len) ” &&
  “ ((mp + suffix) <= needle_len) ”
  &&  ((( &( "i" ) )) # Int |->_)
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
) ∨
(
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (haystack_len : Int) (suffix : Int) (i : Int) ,
forall (PreH1 : (i >= (Z.shiftl 1 8))) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH3 : (needle_len <= haystack_len)) (PreH4 : (haystack_len <= hn)) (PreH5 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH7 : (32 < needle_len)) (PreH8 : (needle_len <= hn)) (PreH9 : (hn <= INT_MAX)) (PreH10 : (haystack > (0 : Int))) (PreH11 : (needle > (0 : Int))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= 256)) (PreH14 : ((0 : Int) < mp)) (PreH15 : (mp <= needle_len)) (PreH16 : ((0 : Int) <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : ((mp + suffix) <= needle_len)) ,
  TT && emp 
|--
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_build_prefix  needle0 (0 : Int) ((@repeat_Z Int) (needle_len) (i))) ”
  &&  emp
)

noncomputable def two_way_long_needle_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (haystack_len : Int) (suffix : Int) (i : Int) ,
forall (PreH1 : (i >= (Z.shiftl 1 8))) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH3 : (needle_len <= haystack_len)) (PreH4 : (haystack_len <= hn)) (PreH5 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH7 : (32 < needle_len)) (PreH8 : (needle_len <= hn)) (PreH9 : (hn <= INT_MAX)) (PreH10 : (haystack > (0 : Int))) (PreH11 : (needle > (0 : Int))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= 256)) (PreH14 : ((0 : Int) < mp)) (PreH15 : (mp <= needle_len)) (PreH16 : ((0 : Int) <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : ((mp + suffix) <= needle_len)) ,
  ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_build_prefix  needle0 (0 : Int) ((@repeat_Z Int) (needle_len) (i)))

noncomputable def two_way_long_needle_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (suffix : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_build_prefix  needle0 (0 : Int) table)) (PreH7 : (32 < needle_len)) (PreH8 : (needle_len <= hn)) (PreH9 : (hn <= INT_MAX)) (PreH10 : (haystack > (0 : Int))) (PreH11 : (needle > (0 : Int))) (PreH12 : ((0 : Int) < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : ((0 : Int) <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : ((mp + suffix) <= needle_len)) ,
  (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  EX table_2 : (List Int),
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp))) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_build_prefix  needle0 (0 : Int) table_2) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= needle_len) ” &&
  “ ((0 : Int) <= ((@Znth Int) ((0 : Int)) (needle0) ((0 : Int)))) ” &&
  “ (((@Znth Int) ((0 : Int)) (needle0) ((0 : Int))) < 256) ” &&
  “ ((0 : Int) < mp) ” &&
  “ (mp <= needle_len) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (suffix < needle_len) ” &&
  “ ((mp + suffix) <= needle_len) ”
  &&  (intArray.full ( &( "shift_table" ) ) 256 table_2)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
) ∨
(
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (suffix : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_build_prefix  needle0 (0 : Int) table)) (PreH7 : (32 < needle_len)) (PreH8 : (needle_len <= hn)) (PreH9 : (hn <= INT_MAX)) (PreH10 : (haystack > (0 : Int))) (PreH11 : (needle > (0 : Int))) (PreH12 : ((0 : Int) < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : ((0 : Int) <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : ((mp + suffix) <= needle_len)) ,
  TT && emp 
|--
  “ (((@Znth Int) ((0 : Int)) (needle0) ((0 : Int))) < 256) ” &&
  “ ((0 : Int) <= ((@Znth Int) ((0 : Int)) (needle0) ((0 : Int)))) ”
  &&  emp
)

noncomputable def two_way_long_needle_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (suffix : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_build_prefix  needle0 (0 : Int) table)) (PreH7 : (32 < needle_len)) (PreH8 : (needle_len <= hn)) (PreH9 : (hn <= INT_MAX)) (PreH10 : (haystack > (0 : Int))) (PreH11 : (needle > (0 : Int))) (PreH12 : ((0 : Int) < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : ((0 : Int) <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : ((mp + suffix) <= needle_len)) ,
  (((@Znth Int) ((0 : Int)) (needle0) ((0 : Int))) < 256)

noncomputable def two_way_long_needle_entail_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (suffix : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_build_prefix  needle0 (0 : Int) table)) (PreH7 : (32 < needle_len)) (PreH8 : (needle_len <= hn)) (PreH9 : (hn <= INT_MAX)) (PreH10 : (haystack > (0 : Int))) (PreH11 : (needle > (0 : Int))) (PreH12 : ((0 : Int) < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : ((0 : Int) <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : ((mp + suffix) <= needle_len)) ,
  ((0 : Int) <= ((@Znth Int) ((0 : Int)) (needle0) ((0 : Int))))

noncomputable def two_way_long_needle_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (suffix : Int) (i : Int) ,
forall (PreH1 : (i < needle_len)) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH3 : (needle_len <= haystack_len)) (PreH4 : (haystack_len <= hn)) (PreH5 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_build_prefix  needle0 i table)) (PreH8 : (32 < needle_len)) (PreH9 : (needle_len <= hn)) (PreH10 : (hn <= INT_MAX)) (PreH11 : (haystack > (0 : Int))) (PreH12 : (needle > (0 : Int))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= needle_len)) (PreH15 : ((0 : Int) <= ((@Znth Int) (i) (needle0) ((0 : Int))))) (PreH16 : (((@Znth Int) (i) (needle0) ((0 : Int))) < 256)) (PreH17 : ((0 : Int) < mp)) (PreH18 : (mp <= needle_len)) (PreH19 : ((0 : Int) <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : ((mp + suffix) <= needle_len)) ,
  (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  EX table_2 : (List Int),
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp))) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_build_prefix  needle0 i table_2) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < needle_len) ” &&
  “ ((0 : Int) <= ((@Znth Int) (i) (needle0) ((0 : Int)))) ” &&
  “ (((@Znth Int) (i) (needle0) ((0 : Int))) < 256) ” &&
  “ ((0 : Int) < mp) ” &&
  “ (mp <= needle_len) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (suffix < needle_len) ” &&
  “ ((mp + suffix) <= needle_len) ”
  &&  (intArray.full ( &( "shift_table" ) ) 256 table_2)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.missing_i needle i (0 : Int) needle_len needle0)
  ** (((needle + (i * sizeof(UCHAR)))) # UChar |-> (((@Znth Int) (i) (needle0) ((0 : Int)))))
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)

noncomputable def two_way_long_needle_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (suffix : Int) (i : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_build_prefix  needle0 i table)) (PreH7 : (32 < needle_len)) (PreH8 : (needle_len <= hn)) (PreH9 : (hn <= INT_MAX)) (PreH10 : (haystack > (0 : Int))) (PreH11 : (needle > (0 : Int))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < needle_len)) (PreH14 : ((0 : Int) <= ((@Znth Int) (i) (needle0) ((0 : Int))))) (PreH15 : (((@Znth Int) (i) (needle0) ((0 : Int))) < 256)) (PreH16 : ((0 : Int) < mp)) (PreH17 : (mp <= needle_len)) (PreH18 : ((0 : Int) <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : ((mp + suffix) <= needle_len)) ,
  (intArray.full ( &( "shift_table" ) ) 256 ((@replace_Znth Int) (((@Znth Int) (i) (needle0) ((0 : Int)))) (((needle_len - i) - 1)) (table)))
  ** (ucharArray.full needle needle_len needle0)
  ** (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  EX table_2 : (List Int),
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp))) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_build_prefix  needle0 (i + 1) table_2) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= needle_len) ” &&
  “ ((0 : Int) <= ((@Znth Int) ((i + 1)) (needle0) ((0 : Int)))) ” &&
  “ (((@Znth Int) ((i + 1)) (needle0) ((0 : Int))) < 256) ” &&
  “ ((0 : Int) < mp) ” &&
  “ (mp <= needle_len) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (suffix < needle_len) ” &&
  “ ((mp + suffix) <= needle_len) ”
  &&  (intArray.full ( &( "shift_table" ) ) 256 table_2)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
) ∨
(
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (suffix : Int) (i : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_build_prefix  needle0 i table)) (PreH7 : (32 < needle_len)) (PreH8 : (needle_len <= hn)) (PreH9 : (hn <= INT_MAX)) (PreH10 : (haystack > (0 : Int))) (PreH11 : (needle > (0 : Int))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < needle_len)) (PreH14 : ((0 : Int) <= ((@Znth Int) (i) (needle0) ((0 : Int))))) (PreH15 : (((@Znth Int) (i) (needle0) ((0 : Int))) < 256)) (PreH16 : ((0 : Int) < mp)) (PreH17 : (mp <= needle_len)) (PreH18 : ((0 : Int) <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : ((mp + suffix) <= needle_len)) ,
  TT && emp 
|--
  “ (((@Znth Int) ((i + 1)) (needle0) ((0 : Int))) < 256) ” &&
  “ ((0 : Int) <= ((@Znth Int) ((i + 1)) (needle0) ((0 : Int)))) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_build_prefix  needle0 (i + 1) ((@replace_Znth Int) (((@Znth Int) (i) (needle0) ((0 : Int)))) (((needle_len - i) - 1)) (table))) ”
  &&  emp
)

noncomputable def two_way_long_needle_entail_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (suffix : Int) (i : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_build_prefix  needle0 i table)) (PreH7 : (32 < needle_len)) (PreH8 : (needle_len <= hn)) (PreH9 : (hn <= INT_MAX)) (PreH10 : (haystack > (0 : Int))) (PreH11 : (needle > (0 : Int))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < needle_len)) (PreH14 : ((0 : Int) <= ((@Znth Int) (i) (needle0) ((0 : Int))))) (PreH15 : (((@Znth Int) (i) (needle0) ((0 : Int))) < 256)) (PreH16 : ((0 : Int) < mp)) (PreH17 : (mp <= needle_len)) (PreH18 : ((0 : Int) <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : ((mp + suffix) <= needle_len)) ,
  (((@Znth Int) ((i + 1)) (needle0) ((0 : Int))) < 256)

noncomputable def two_way_long_needle_entail_wit_6_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (suffix : Int) (i : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_build_prefix  needle0 i table)) (PreH7 : (32 < needle_len)) (PreH8 : (needle_len <= hn)) (PreH9 : (hn <= INT_MAX)) (PreH10 : (haystack > (0 : Int))) (PreH11 : (needle > (0 : Int))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < needle_len)) (PreH14 : ((0 : Int) <= ((@Znth Int) (i) (needle0) ((0 : Int))))) (PreH15 : (((@Znth Int) (i) (needle0) ((0 : Int))) < 256)) (PreH16 : ((0 : Int) < mp)) (PreH17 : (mp <= needle_len)) (PreH18 : ((0 : Int) <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : ((mp + suffix) <= needle_len)) ,
  ((0 : Int) <= ((@Znth Int) ((i + 1)) (needle0) ((0 : Int))))

noncomputable def two_way_long_needle_entail_wit_6_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (suffix : Int) (i : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_build_prefix  needle0 i table)) (PreH7 : (32 < needle_len)) (PreH8 : (needle_len <= hn)) (PreH9 : (hn <= INT_MAX)) (PreH10 : (haystack > (0 : Int))) (PreH11 : (needle > (0 : Int))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < needle_len)) (PreH14 : ((0 : Int) <= ((@Znth Int) (i) (needle0) ((0 : Int))))) (PreH15 : (((@Znth Int) (i) (needle0) ((0 : Int))) < 256)) (PreH16 : ((0 : Int) < mp)) (PreH17 : (mp <= needle_len)) (PreH18 : ((0 : Int) <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : ((mp + suffix) <= needle_len)) ,
  ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_build_prefix  needle0 (i + 1) ((@replace_Znth Int) (((@Znth Int) (i) (needle0) ((0 : Int)))) (((needle_len - i) - 1)) (table)))

noncomputable def two_way_long_needle_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (suffix : Int) (i : Int) ,
forall (PreH1 : (i >= needle_len)) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH3 : (needle_len <= haystack_len)) (PreH4 : (haystack_len <= hn)) (PreH5 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_build_prefix  needle0 i table)) (PreH8 : (32 < needle_len)) (PreH9 : (needle_len <= hn)) (PreH10 : (hn <= INT_MAX)) (PreH11 : (haystack > (0 : Int))) (PreH12 : (needle > (0 : Int))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= needle_len)) (PreH15 : ((0 : Int) <= ((@Znth Int) (i) (needle0) ((0 : Int))))) (PreH16 : (((@Znth Int) (i) (needle0) ((0 : Int))) < 256)) (PreH17 : ((0 : Int) < mp)) (PreH18 : (mp <= needle_len)) (PreH19 : ((0 : Int) <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : ((mp + suffix) <= needle_len)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  EX table_2 : (List Int),
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp))) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table_2) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ ((0 : Int) < mp) ” &&
  “ (mp <= needle_len) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (suffix < needle_len) ” &&
  “ ((mp + suffix) <= needle_len) ”
  &&  ((( &( "i" ) )) # Int |->_)
  ** (intArray.full ( &( "shift_table" ) ) 256 table_2)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
) ∨
(
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (suffix : Int) (i : Int) ,
forall (PreH1 : (i >= needle_len)) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH3 : (needle_len <= haystack_len)) (PreH4 : (haystack_len <= hn)) (PreH5 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_build_prefix  needle0 i table)) (PreH8 : (32 < needle_len)) (PreH9 : (needle_len <= hn)) (PreH10 : (hn <= INT_MAX)) (PreH11 : (haystack > (0 : Int))) (PreH12 : (needle > (0 : Int))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= needle_len)) (PreH15 : ((0 : Int) <= ((@Znth Int) (i) (needle0) ((0 : Int))))) (PreH16 : (((@Znth Int) (i) (needle0) ((0 : Int))) < 256)) (PreH17 : ((0 : Int) < mp)) (PreH18 : (mp <= needle_len)) (PreH19 : ((0 : Int) <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : ((mp + suffix) <= needle_len)) ,
  TT && emp 
|--
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table) ”
  &&  emp
)

noncomputable def two_way_long_needle_entail_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (suffix : Int) (i : Int) ,
forall (PreH1 : (i >= needle_len)) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH3 : (needle_len <= haystack_len)) (PreH4 : (haystack_len <= hn)) (PreH5 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_build_prefix  needle0 i table)) (PreH8 : (32 < needle_len)) (PreH9 : (needle_len <= hn)) (PreH10 : (hn <= INT_MAX)) (PreH11 : (haystack > (0 : Int))) (PreH12 : (needle > (0 : Int))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= needle_len)) (PreH15 : ((0 : Int) <= ((@Znth Int) (i) (needle0) ((0 : Int))))) (PreH16 : (((@Znth Int) (i) (needle0) ((0 : Int))) < 256)) (PreH17 : ((0 : Int) < mp)) (PreH18 : (mp <= needle_len)) (PreH19 : ((0 : Int) <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : ((mp + suffix) <= needle_len)) ,
  ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)

noncomputable def two_way_long_needle_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (suffix : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ( SimpleC.stdlib.glibc.two_way_rel_lib.memcmp_result  needle0 (0 : Int) mp suffix retval)) (PreH3 : (INT_MIN <= retval)) (PreH4 : (retval <= INT_MAX)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH6 : (needle_len <= haystack_len)) (PreH7 : (haystack_len <= hn)) (PreH8 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= hn)) (PreH13 : (hn <= INT_MAX)) (PreH14 : (haystack > (0 : Int))) (PreH15 : (needle > (0 : Int))) (PreH16 : ((0 : Int) < mp)) (PreH17 : (mp <= needle_len)) (PreH18 : ((0 : Int) <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : ((mp + suffix) <= needle_len)) ,
  (ucharArray.full needle needle_len needle0)
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  EX table_2 : (List Int),
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) ((0 : Int)) ((0 : Int))) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp))) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 (0 : Int) mp (0 : Int)) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table_2) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= hn) ” &&
  “ ((0 : Int) <= haystack_len) ” &&
  “ ((0 : Int) < mp) ” &&
  “ (mp <= needle_len) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (suffix < needle_len) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < needle_len) ”
  &&  (intArray.full ( &( "shift_table" ) ) 256 table_2)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
) ∨
(
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (suffix : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ( SimpleC.stdlib.glibc.two_way_rel_lib.memcmp_result  needle0 (0 : Int) mp suffix retval)) (PreH3 : (INT_MIN <= retval)) (PreH4 : (retval <= INT_MAX)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH6 : (needle_len <= haystack_len)) (PreH7 : (haystack_len <= hn)) (PreH8 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= hn)) (PreH13 : (hn <= INT_MAX)) (PreH14 : (haystack > (0 : Int))) (PreH15 : (needle > (0 : Int))) (PreH16 : ((0 : Int) < mp)) (PreH17 : (mp <= needle_len)) (PreH18 : ((0 : Int) <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : ((mp + suffix) <= needle_len)) ,
  TT && emp 
|--
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 (0 : Int) mp (0 : Int)) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) ((0 : Int)) ((0 : Int))) X) ”
  &&  emp
)

noncomputable def two_way_long_needle_entail_wit_8_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (suffix : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ( SimpleC.stdlib.glibc.two_way_rel_lib.memcmp_result  needle0 (0 : Int) mp suffix retval)) (PreH3 : (INT_MIN <= retval)) (PreH4 : (retval <= INT_MAX)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH6 : (needle_len <= haystack_len)) (PreH7 : (haystack_len <= hn)) (PreH8 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= hn)) (PreH13 : (hn <= INT_MAX)) (PreH14 : (haystack > (0 : Int))) (PreH15 : (needle > (0 : Int))) (PreH16 : ((0 : Int) < mp)) (PreH17 : (mp <= needle_len)) (PreH18 : ((0 : Int) <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : ((mp + suffix) <= needle_len)) ,
  ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 (0 : Int) mp (0 : Int))

noncomputable def two_way_long_needle_entail_wit_8_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (suffix : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ( SimpleC.stdlib.glibc.two_way_rel_lib.memcmp_result  needle0 (0 : Int) mp suffix retval)) (PreH3 : (INT_MIN <= retval)) (PreH4 : (retval <= INT_MAX)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH6 : (needle_len <= haystack_len)) (PreH7 : (haystack_len <= hn)) (PreH8 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= hn)) (PreH13 : (hn <= INT_MAX)) (PreH14 : (haystack > (0 : Int))) (PreH15 : (needle > (0 : Int))) (PreH16 : ((0 : Int) < mp)) (PreH17 : (mp <= needle_len)) (PreH18 : ((0 : Int) <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : ((mp + suffix) <= needle_len)) ,
  ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)

noncomputable def two_way_long_needle_entail_wit_8_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (suffix : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ( SimpleC.stdlib.glibc.two_way_rel_lib.memcmp_result  needle0 (0 : Int) mp suffix retval)) (PreH3 : (INT_MIN <= retval)) (PreH4 : (retval <= INT_MAX)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH6 : (needle_len <= haystack_len)) (PreH7 : (haystack_len <= hn)) (PreH8 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= hn)) (PreH13 : (hn <= INT_MAX)) (PreH14 : (haystack > (0 : Int))) (PreH15 : (needle > (0 : Int))) (PreH16 : ((0 : Int) < mp)) (PreH17 : (mp <= needle_len)) (PreH18 : ((0 : Int) <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : ((mp + suffix) <= needle_len)) ,
  ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) ((0 : Int)) ((0 : Int))) X)

noncomputable def two_way_long_needle_entail_wit_9_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (memory : Int) (j : Int) (suffix : Int) (retval : Int) (next : Int) ,
forall (PreH1 : (haystack_len <= next)) (PreH2 : (next <= hn)) (PreH3 : (retval = 1)) (PreH4 : ((j + needle_len) <= next)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH6 : (needle_len <= haystack_len)) (PreH7 : (haystack_len <= hn)) (PreH8 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH12 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH13 : (haystack > (0 : Int))) (PreH14 : (needle > (0 : Int))) (PreH15 : (32 < needle_len)) (PreH16 : (needle_len <= hn)) (PreH17 : (hn <= INT_MAX)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= hn)) (PreH20 : (j <= haystack_len)) (PreH21 : ((0 : Int) < mp)) (PreH22 : (mp <= needle_len)) (PreH23 : ((0 : Int) <= suffix)) (PreH24 : (suffix < needle_len)) (PreH25 : ((0 : Int) <= memory)) (PreH26 : (memory < needle_len)) (PreH27 : (retval = (0 : Int))) ,
  (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full needle needle_len needle0)
|--
  “ (haystack_len <= next) ” &&
  “ (next <= hn) ” &&
  “ (retval = (0 : Int)) ” &&
  “ (next = hn) ” &&
  “ (hn < (j + needle_len)) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp))) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= hn) ” &&
  “ (j <= haystack_len) ” &&
  “ ((0 : Int) < mp) ” &&
  “ (mp <= needle_len) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (suffix < needle_len) ” &&
  “ ((0 : Int) <= memory) ” &&
  “ (memory < needle_len) ” &&
  “ (retval = (0 : Int)) ”
  &&  (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full needle needle_len needle0)

noncomputable def two_way_long_needle_entail_wit_9_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (memory : Int) (j : Int) (suffix : Int) (retval : Int) (next : Int) ,
forall (PreH1 : (haystack_len <= next)) (PreH2 : (next <= hn)) (PreH3 : (retval = (0 : Int))) (PreH4 : (next = hn)) (PreH5 : (hn < (j + needle_len))) (PreH6 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= hn)) (PreH9 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH12 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH13 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH14 : (haystack > (0 : Int))) (PreH15 : (needle > (0 : Int))) (PreH16 : (32 < needle_len)) (PreH17 : (needle_len <= hn)) (PreH18 : (hn <= INT_MAX)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= hn)) (PreH21 : (j <= haystack_len)) (PreH22 : ((0 : Int) < mp)) (PreH23 : (mp <= needle_len)) (PreH24 : ((0 : Int) <= suffix)) (PreH25 : (suffix < needle_len)) (PreH26 : ((0 : Int) <= memory)) (PreH27 : (memory < needle_len)) (PreH28 : (retval = (0 : Int))) ,
  (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full needle needle_len needle0)
|--
  “ (haystack_len <= next) ” &&
  “ (next <= hn) ” &&
  “ (retval = (0 : Int)) ” &&
  “ (next = hn) ” &&
  “ (hn < (j + needle_len)) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp))) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= hn) ” &&
  “ (j <= haystack_len) ” &&
  “ ((0 : Int) < mp) ” &&
  “ (mp <= needle_len) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (suffix < needle_len) ” &&
  “ ((0 : Int) <= memory) ” &&
  “ (memory < needle_len) ” &&
  “ (retval = (0 : Int)) ”
  &&  (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full needle needle_len needle0)

noncomputable def two_way_long_needle_entail_wit_10_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (memory : Int) (j : Int) (suffix : Int) (retval : Int) (next : Int) ,
forall (PreH1 : (haystack_len <= next)) (PreH2 : (next <= hn)) (PreH3 : (retval = 1)) (PreH4 : ((j + needle_len) <= next)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH6 : (needle_len <= haystack_len)) (PreH7 : (haystack_len <= hn)) (PreH8 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH12 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH13 : (haystack > (0 : Int))) (PreH14 : (needle > (0 : Int))) (PreH15 : (32 < needle_len)) (PreH16 : (needle_len <= hn)) (PreH17 : (hn <= INT_MAX)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= hn)) (PreH20 : (j <= haystack_len)) (PreH21 : ((0 : Int) < mp)) (PreH22 : (mp <= needle_len)) (PreH23 : ((0 : Int) <= suffix)) (PreH24 : (suffix < needle_len)) (PreH25 : ((0 : Int) <= memory)) (PreH26 : (memory < needle_len)) (PreH27 : (retval ≠ (0 : Int))) ,
  (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full needle needle_len needle0)
|--
  “ (haystack_len <= next) ” &&
  “ (next <= hn) ” &&
  “ (retval = 1) ” &&
  “ ((j + needle_len) <= next) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp))) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= hn) ” &&
  “ (j <= haystack_len) ” &&
  “ ((0 : Int) < mp) ” &&
  “ (mp <= needle_len) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (suffix < needle_len) ” &&
  “ ((0 : Int) <= memory) ” &&
  “ (memory < needle_len) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full needle needle_len needle0)

noncomputable def two_way_long_needle_entail_wit_10_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (memory : Int) (j : Int) (suffix : Int) (retval : Int) (next : Int) ,
forall (PreH1 : (haystack_len <= next)) (PreH2 : (next <= hn)) (PreH3 : (retval = (0 : Int))) (PreH4 : (next = hn)) (PreH5 : (hn < (j + needle_len))) (PreH6 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= hn)) (PreH9 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH12 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH13 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH14 : (haystack > (0 : Int))) (PreH15 : (needle > (0 : Int))) (PreH16 : (32 < needle_len)) (PreH17 : (needle_len <= hn)) (PreH18 : (hn <= INT_MAX)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= hn)) (PreH21 : (j <= haystack_len)) (PreH22 : ((0 : Int) < mp)) (PreH23 : (mp <= needle_len)) (PreH24 : ((0 : Int) <= suffix)) (PreH25 : (suffix < needle_len)) (PreH26 : ((0 : Int) <= memory)) (PreH27 : (memory < needle_len)) (PreH28 : (retval ≠ (0 : Int))) ,
  (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full needle needle_len needle0)
|--
  “ (haystack_len <= next) ” &&
  “ (next <= hn) ” &&
  “ (retval = 1) ” &&
  “ ((j + needle_len) <= next) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp))) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= hn) ” &&
  “ (j <= haystack_len) ” &&
  “ ((0 : Int) < mp) ” &&
  “ (mp <= needle_len) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (suffix < needle_len) ” &&
  “ ((0 : Int) <= memory) ” &&
  “ (memory < needle_len) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full needle needle_len needle0)

noncomputable def two_way_long_needle_entail_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (memory : Int) (j : Int) (suffix : Int) (retval : Int) (next : Int) ,
forall (PreH1 : (haystack_len <= next)) (PreH2 : (next <= hn)) (PreH3 : (retval = 1)) (PreH4 : ((j + needle_len) <= next)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH6 : (needle_len <= haystack_len)) (PreH7 : (haystack_len <= hn)) (PreH8 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH12 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH13 : (haystack > (0 : Int))) (PreH14 : (needle > (0 : Int))) (PreH15 : (32 < needle_len)) (PreH16 : (needle_len <= hn)) (PreH17 : (hn <= INT_MAX)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= hn)) (PreH20 : (j <= haystack_len)) (PreH21 : ((0 : Int) < mp)) (PreH22 : (mp <= needle_len)) (PreH23 : ((0 : Int) <= suffix)) (PreH24 : (suffix < needle_len)) (PreH25 : ((0 : Int) <= memory)) (PreH26 : (memory < needle_len)) (PreH27 : (retval ≠ (0 : Int))) ,
  (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full needle needle_len needle0)
|--
  EX table_2 : (List Int),
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= next) ” &&
  “ (next <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp))) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table_2) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (hn - needle_len)) ” &&
  “ ((j + needle_len) <= next) ” &&
  “ ((0 : Int) <= ((j + needle_len) - 1)) ” &&
  “ (((j + needle_len) - 1) < hn) ” &&
  “ ((0 : Int) <= ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int)))) ” &&
  “ (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) < 256) ” &&
  “ ((0 : Int) < mp) ” &&
  “ (mp <= needle_len) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (suffix < needle_len) ” &&
  “ ((0 : Int) <= memory) ” &&
  “ (memory < needle_len) ”
  &&  (intArray.full ( &( "shift_table" ) ) 256 table_2)
  ** (ucharArray.missing_i haystack ((j + needle_len) - 1) (0 : Int) hn hay0)
  ** (((haystack + (((j + needle_len) - 1) * sizeof(UCHAR)))) # UChar |-> (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int)))))
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
) ∨
(
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (memory : Int) (j : Int) (suffix : Int) (retval : Int) (next : Int) ,
forall (PreH1 : (haystack_len <= next)) (PreH2 : (next <= hn)) (PreH3 : (retval = 1)) (PreH4 : ((j + needle_len) <= next)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH6 : (needle_len <= haystack_len)) (PreH7 : (haystack_len <= hn)) (PreH8 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH12 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH13 : (haystack > (0 : Int))) (PreH14 : (needle > (0 : Int))) (PreH15 : (32 < needle_len)) (PreH16 : (needle_len <= hn)) (PreH17 : (hn <= INT_MAX)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= hn)) (PreH20 : (j <= haystack_len)) (PreH21 : ((0 : Int) < mp)) (PreH22 : (mp <= needle_len)) (PreH23 : ((0 : Int) <= suffix)) (PreH24 : (suffix < needle_len)) (PreH25 : ((0 : Int) <= memory)) (PreH26 : (memory < needle_len)) (PreH27 : (retval ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) < 256) ” &&
  “ ((0 : Int) <= ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int)))) ”
  &&  emp
)

noncomputable def two_way_long_needle_entail_wit_11_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (memory : Int) (j : Int) (suffix : Int) (retval : Int) (next : Int) ,
forall (PreH1 : (haystack_len <= next)) (PreH2 : (next <= hn)) (PreH3 : (retval = 1)) (PreH4 : ((j + needle_len) <= next)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH6 : (needle_len <= haystack_len)) (PreH7 : (haystack_len <= hn)) (PreH8 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH12 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH13 : (haystack > (0 : Int))) (PreH14 : (needle > (0 : Int))) (PreH15 : (32 < needle_len)) (PreH16 : (needle_len <= hn)) (PreH17 : (hn <= INT_MAX)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= hn)) (PreH20 : (j <= haystack_len)) (PreH21 : ((0 : Int) < mp)) (PreH22 : (mp <= needle_len)) (PreH23 : ((0 : Int) <= suffix)) (PreH24 : (suffix < needle_len)) (PreH25 : ((0 : Int) <= memory)) (PreH26 : (memory < needle_len)) (PreH27 : (retval ≠ (0 : Int))) ,
  (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) < 256)

noncomputable def two_way_long_needle_entail_wit_11_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (memory : Int) (j : Int) (suffix : Int) (retval : Int) (next : Int) ,
forall (PreH1 : (haystack_len <= next)) (PreH2 : (next <= hn)) (PreH3 : (retval = 1)) (PreH4 : ((j + needle_len) <= next)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH6 : (needle_len <= haystack_len)) (PreH7 : (haystack_len <= hn)) (PreH8 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH12 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH13 : (haystack > (0 : Int))) (PreH14 : (needle > (0 : Int))) (PreH15 : (32 < needle_len)) (PreH16 : (needle_len <= hn)) (PreH17 : (hn <= INT_MAX)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= hn)) (PreH20 : (j <= haystack_len)) (PreH21 : ((0 : Int) < mp)) (PreH22 : (mp <= needle_len)) (PreH23 : ((0 : Int) <= suffix)) (PreH24 : (suffix < needle_len)) (PreH25 : ((0 : Int) <= memory)) (PreH26 : (memory < needle_len)) (PreH27 : (retval ≠ (0 : Int))) ,
  ((0 : Int) <= ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))))

noncomputable def two_way_long_needle_entail_wit_12_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int)) < mp)) (PreH2 : (memory ≠ (0 : Int))) (PreH3 : ((0 : Int) < (Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int)))) (PreH4 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= hn)) (PreH7 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH12 : (haystack > (0 : Int))) (PreH13 : (needle > (0 : Int))) (PreH14 : (32 < needle_len)) (PreH15 : (needle_len <= hn)) (PreH16 : (hn <= INT_MAX)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= (hn - needle_len))) (PreH19 : ((j + needle_len) <= haystack_len)) (PreH20 : ((0 : Int) <= ((j + needle_len) - 1))) (PreH21 : (((j + needle_len) - 1) < hn)) (PreH22 : ((0 : Int) <= ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))))) (PreH23 : (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) < 256)) (PreH24 : ((0 : Int) < mp)) (PreH25 : (mp <= needle_len)) (PreH26 : ((0 : Int) <= suffix)) (PreH27 : (suffix < needle_len)) (PreH28 : ((0 : Int) <= memory)) (PreH29 : (memory < needle_len)) ,
  (ucharArray.full haystack hn hay0)
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  EX table_2 : (List Int),
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp))) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.valid_skip  hay0 needle0 j (needle_len - mp)) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table_2) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (hn - needle_len)) ” &&
  “ ((j + needle_len) <= haystack_len) ” &&
  “ ((0 : Int) < (needle_len - mp)) ” &&
  “ ((needle_len - mp) <= needle_len) ” &&
  “ ((0 : Int) < mp) ” &&
  “ (mp <= needle_len) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (suffix < needle_len) ”
  &&  (intArray.full ( &( "shift_table" ) ) 256 table_2)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
) ∨
(
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int)) < mp)) (PreH2 : (memory ≠ (0 : Int))) (PreH3 : ((0 : Int) < (Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int)))) (PreH4 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= hn)) (PreH7 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH12 : (haystack > (0 : Int))) (PreH13 : (needle > (0 : Int))) (PreH14 : (32 < needle_len)) (PreH15 : (needle_len <= hn)) (PreH16 : (hn <= INT_MAX)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= (hn - needle_len))) (PreH19 : ((j + needle_len) <= haystack_len)) (PreH20 : ((0 : Int) <= ((j + needle_len) - 1))) (PreH21 : (((j + needle_len) - 1) < hn)) (PreH22 : ((0 : Int) <= ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))))) (PreH23 : (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) < 256)) (PreH24 : ((0 : Int) < mp)) (PreH25 : (mp <= needle_len)) (PreH26 : ((0 : Int) <= suffix)) (PreH27 : (suffix < needle_len)) (PreH28 : ((0 : Int) <= memory)) (PreH29 : (memory < needle_len)) ,
  TT && emp 
|--
  “ ((0 : Int) < (needle_len - mp)) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.valid_skip  hay0 needle0 j (needle_len - mp)) ”
  &&  emp
)

noncomputable def two_way_long_needle_entail_wit_12_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int)) < mp)) (PreH2 : (memory ≠ (0 : Int))) (PreH3 : ((0 : Int) < (Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int)))) (PreH4 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= hn)) (PreH7 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH12 : (haystack > (0 : Int))) (PreH13 : (needle > (0 : Int))) (PreH14 : (32 < needle_len)) (PreH15 : (needle_len <= hn)) (PreH16 : (hn <= INT_MAX)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= (hn - needle_len))) (PreH19 : ((j + needle_len) <= haystack_len)) (PreH20 : ((0 : Int) <= ((j + needle_len) - 1))) (PreH21 : (((j + needle_len) - 1) < hn)) (PreH22 : ((0 : Int) <= ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))))) (PreH23 : (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) < 256)) (PreH24 : ((0 : Int) < mp)) (PreH25 : (mp <= needle_len)) (PreH26 : ((0 : Int) <= suffix)) (PreH27 : (suffix < needle_len)) (PreH28 : ((0 : Int) <= memory)) (PreH29 : (memory < needle_len)) ,
  ((0 : Int) < (needle_len - mp))

noncomputable def two_way_long_needle_entail_wit_12_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int)) < mp)) (PreH2 : (memory ≠ (0 : Int))) (PreH3 : ((0 : Int) < (Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int)))) (PreH4 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= hn)) (PreH7 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH12 : (haystack > (0 : Int))) (PreH13 : (needle > (0 : Int))) (PreH14 : (32 < needle_len)) (PreH15 : (needle_len <= hn)) (PreH16 : (hn <= INT_MAX)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= (hn - needle_len))) (PreH19 : ((j + needle_len) <= haystack_len)) (PreH20 : ((0 : Int) <= ((j + needle_len) - 1))) (PreH21 : (((j + needle_len) - 1) < hn)) (PreH22 : ((0 : Int) <= ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))))) (PreH23 : (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) < 256)) (PreH24 : ((0 : Int) < mp)) (PreH25 : (mp <= needle_len)) (PreH26 : ((0 : Int) <= suffix)) (PreH27 : (suffix < needle_len)) (PreH28 : ((0 : Int) <= memory)) (PreH29 : (memory < needle_len)) ,
  ( SimpleC.stdlib.glibc.two_way_rel_lib.valid_skip  hay0 needle0 j (needle_len - mp))

noncomputable def two_way_long_needle_entail_wit_12_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : (memory = (0 : Int))) (PreH2 : ((0 : Int) < (Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int)))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH11 : (haystack > (0 : Int))) (PreH12 : (needle > (0 : Int))) (PreH13 : (32 < needle_len)) (PreH14 : (needle_len <= hn)) (PreH15 : (hn <= INT_MAX)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= (hn - needle_len))) (PreH18 : ((j + needle_len) <= haystack_len)) (PreH19 : ((0 : Int) <= ((j + needle_len) - 1))) (PreH20 : (((j + needle_len) - 1) < hn)) (PreH21 : ((0 : Int) <= ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))))) (PreH22 : (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) < 256)) (PreH23 : ((0 : Int) < mp)) (PreH24 : (mp <= needle_len)) (PreH25 : ((0 : Int) <= suffix)) (PreH26 : (suffix < needle_len)) (PreH27 : ((0 : Int) <= memory)) (PreH28 : (memory < needle_len)) ,
  (ucharArray.full haystack hn hay0)
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  EX table_2 : (List Int),
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp))) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.valid_skip  hay0 needle0 j (Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int))) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table_2) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (hn - needle_len)) ” &&
  “ ((j + needle_len) <= haystack_len) ” &&
  “ ((0 : Int) < (Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int))) ” &&
  “ ((Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int)) <= needle_len) ” &&
  “ ((0 : Int) < mp) ” &&
  “ (mp <= needle_len) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (suffix < needle_len) ”
  &&  (intArray.full ( &( "shift_table" ) ) 256 table_2)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
) ∨
(
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : (memory = (0 : Int))) (PreH2 : ((0 : Int) < (Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int)))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH11 : (haystack > (0 : Int))) (PreH12 : (needle > (0 : Int))) (PreH13 : (32 < needle_len)) (PreH14 : (needle_len <= hn)) (PreH15 : (hn <= INT_MAX)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= (hn - needle_len))) (PreH18 : ((j + needle_len) <= haystack_len)) (PreH19 : ((0 : Int) <= ((j + needle_len) - 1))) (PreH20 : (((j + needle_len) - 1) < hn)) (PreH21 : ((0 : Int) <= ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))))) (PreH22 : (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) < 256)) (PreH23 : ((0 : Int) < mp)) (PreH24 : (mp <= needle_len)) (PreH25 : ((0 : Int) <= suffix)) (PreH26 : (suffix < needle_len)) (PreH27 : ((0 : Int) <= memory)) (PreH28 : (memory < needle_len)) ,
  TT && emp 
|--
  “ ((Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int)) <= needle_len) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.valid_skip  hay0 needle0 j (Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int))) ”
  &&  emp
)

noncomputable def two_way_long_needle_entail_wit_12_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : (memory = (0 : Int))) (PreH2 : ((0 : Int) < (Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int)))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH11 : (haystack > (0 : Int))) (PreH12 : (needle > (0 : Int))) (PreH13 : (32 < needle_len)) (PreH14 : (needle_len <= hn)) (PreH15 : (hn <= INT_MAX)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= (hn - needle_len))) (PreH18 : ((j + needle_len) <= haystack_len)) (PreH19 : ((0 : Int) <= ((j + needle_len) - 1))) (PreH20 : (((j + needle_len) - 1) < hn)) (PreH21 : ((0 : Int) <= ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))))) (PreH22 : (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) < 256)) (PreH23 : ((0 : Int) < mp)) (PreH24 : (mp <= needle_len)) (PreH25 : ((0 : Int) <= suffix)) (PreH26 : (suffix < needle_len)) (PreH27 : ((0 : Int) <= memory)) (PreH28 : (memory < needle_len)) ,
  ((Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int)) <= needle_len)

noncomputable def two_way_long_needle_entail_wit_12_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : (memory = (0 : Int))) (PreH2 : ((0 : Int) < (Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int)))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH11 : (haystack > (0 : Int))) (PreH12 : (needle > (0 : Int))) (PreH13 : (32 < needle_len)) (PreH14 : (needle_len <= hn)) (PreH15 : (hn <= INT_MAX)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= (hn - needle_len))) (PreH18 : ((j + needle_len) <= haystack_len)) (PreH19 : ((0 : Int) <= ((j + needle_len) - 1))) (PreH20 : (((j + needle_len) - 1) < hn)) (PreH21 : ((0 : Int) <= ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))))) (PreH22 : (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) < 256)) (PreH23 : ((0 : Int) < mp)) (PreH24 : (mp <= needle_len)) (PreH25 : ((0 : Int) <= suffix)) (PreH26 : (suffix < needle_len)) (PreH27 : ((0 : Int) <= memory)) (PreH28 : (memory < needle_len)) ,
  ( SimpleC.stdlib.glibc.two_way_rel_lib.valid_skip  hay0 needle0 j (Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int)))

noncomputable def two_way_long_needle_entail_wit_12_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int)) >= mp)) (PreH2 : (memory ≠ (0 : Int))) (PreH3 : ((0 : Int) < (Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int)))) (PreH4 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= hn)) (PreH7 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH12 : (haystack > (0 : Int))) (PreH13 : (needle > (0 : Int))) (PreH14 : (32 < needle_len)) (PreH15 : (needle_len <= hn)) (PreH16 : (hn <= INT_MAX)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= (hn - needle_len))) (PreH19 : ((j + needle_len) <= haystack_len)) (PreH20 : ((0 : Int) <= ((j + needle_len) - 1))) (PreH21 : (((j + needle_len) - 1) < hn)) (PreH22 : ((0 : Int) <= ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))))) (PreH23 : (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) < 256)) (PreH24 : ((0 : Int) < mp)) (PreH25 : (mp <= needle_len)) (PreH26 : ((0 : Int) <= suffix)) (PreH27 : (suffix < needle_len)) (PreH28 : ((0 : Int) <= memory)) (PreH29 : (memory < needle_len)) ,
  (ucharArray.full haystack hn hay0)
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  EX table_2 : (List Int),
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp))) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.valid_skip  hay0 needle0 j (Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int))) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table_2) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (hn - needle_len)) ” &&
  “ ((j + needle_len) <= haystack_len) ” &&
  “ ((0 : Int) < (Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int))) ” &&
  “ ((Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int)) <= needle_len) ” &&
  “ ((0 : Int) < mp) ” &&
  “ (mp <= needle_len) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (suffix < needle_len) ”
  &&  (intArray.full ( &( "shift_table" ) ) 256 table_2)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
) ∨
(
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int)) >= mp)) (PreH2 : (memory ≠ (0 : Int))) (PreH3 : ((0 : Int) < (Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int)))) (PreH4 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= hn)) (PreH7 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH12 : (haystack > (0 : Int))) (PreH13 : (needle > (0 : Int))) (PreH14 : (32 < needle_len)) (PreH15 : (needle_len <= hn)) (PreH16 : (hn <= INT_MAX)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= (hn - needle_len))) (PreH19 : ((j + needle_len) <= haystack_len)) (PreH20 : ((0 : Int) <= ((j + needle_len) - 1))) (PreH21 : (((j + needle_len) - 1) < hn)) (PreH22 : ((0 : Int) <= ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))))) (PreH23 : (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) < 256)) (PreH24 : ((0 : Int) < mp)) (PreH25 : (mp <= needle_len)) (PreH26 : ((0 : Int) <= suffix)) (PreH27 : (suffix < needle_len)) (PreH28 : ((0 : Int) <= memory)) (PreH29 : (memory < needle_len)) ,
  TT && emp 
|--
  “ ((Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int)) <= needle_len) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.valid_skip  hay0 needle0 j (Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int))) ”
  &&  emp
)

noncomputable def two_way_long_needle_entail_wit_12_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int)) >= mp)) (PreH2 : (memory ≠ (0 : Int))) (PreH3 : ((0 : Int) < (Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int)))) (PreH4 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= hn)) (PreH7 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH12 : (haystack > (0 : Int))) (PreH13 : (needle > (0 : Int))) (PreH14 : (32 < needle_len)) (PreH15 : (needle_len <= hn)) (PreH16 : (hn <= INT_MAX)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= (hn - needle_len))) (PreH19 : ((j + needle_len) <= haystack_len)) (PreH20 : ((0 : Int) <= ((j + needle_len) - 1))) (PreH21 : (((j + needle_len) - 1) < hn)) (PreH22 : ((0 : Int) <= ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))))) (PreH23 : (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) < 256)) (PreH24 : ((0 : Int) < mp)) (PreH25 : (mp <= needle_len)) (PreH26 : ((0 : Int) <= suffix)) (PreH27 : (suffix < needle_len)) (PreH28 : ((0 : Int) <= memory)) (PreH29 : (memory < needle_len)) ,
  ((Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int)) <= needle_len)

noncomputable def two_way_long_needle_entail_wit_12_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int)) >= mp)) (PreH2 : (memory ≠ (0 : Int))) (PreH3 : ((0 : Int) < (Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int)))) (PreH4 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= hn)) (PreH7 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH12 : (haystack > (0 : Int))) (PreH13 : (needle > (0 : Int))) (PreH14 : (32 < needle_len)) (PreH15 : (needle_len <= hn)) (PreH16 : (hn <= INT_MAX)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= (hn - needle_len))) (PreH19 : ((j + needle_len) <= haystack_len)) (PreH20 : ((0 : Int) <= ((j + needle_len) - 1))) (PreH21 : (((j + needle_len) - 1) < hn)) (PreH22 : ((0 : Int) <= ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))))) (PreH23 : (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) < 256)) (PreH24 : ((0 : Int) < mp)) (PreH25 : (mp <= needle_len)) (PreH26 : ((0 : Int) <= suffix)) (PreH27 : (suffix < needle_len)) (PreH28 : ((0 : Int) <= memory)) (PreH29 : (memory < needle_len)) ,
  ( SimpleC.stdlib.glibc.two_way_rel_lib.valid_skip  hay0 needle0 j (Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int)))

noncomputable def two_way_long_needle_entail_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((0 : Int) >= (Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int)))) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH3 : (needle_len <= haystack_len)) (PreH4 : (haystack_len <= hn)) (PreH5 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH10 : (haystack > (0 : Int))) (PreH11 : (needle > (0 : Int))) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= hn)) (PreH14 : (hn <= INT_MAX)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (hn - needle_len))) (PreH17 : ((j + needle_len) <= haystack_len)) (PreH18 : ((0 : Int) <= ((j + needle_len) - 1))) (PreH19 : (((j + needle_len) - 1) < hn)) (PreH20 : ((0 : Int) <= ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))))) (PreH21 : (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) < 256)) (PreH22 : ((0 : Int) < mp)) (PreH23 : (mp <= needle_len)) (PreH24 : ((0 : Int) <= suffix)) (PreH25 : (suffix < needle_len)) (PreH26 : ((0 : Int) <= memory)) (PreH27 : (memory < needle_len)) ,
  (ucharArray.full haystack hn hay0)
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  EX table_2 : (List Int),
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp))) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory) ” &&
  “ ((Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int)) = (0 : Int)) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1)) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table_2) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (hn - needle_len)) ” &&
  “ ((j + needle_len) <= haystack_len) ” &&
  “ ((0 : Int) < mp) ” &&
  “ (mp <= needle_len) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (suffix < needle_len) ” &&
  “ ((0 : Int) <= memory) ” &&
  “ (memory < needle_len) ”
  &&  (intArray.full ( &( "shift_table" ) ) 256 table_2)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
) ∨
(
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((0 : Int) >= (Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int)))) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH3 : (needle_len <= haystack_len)) (PreH4 : (haystack_len <= hn)) (PreH5 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH10 : (haystack > (0 : Int))) (PreH11 : (needle > (0 : Int))) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= hn)) (PreH14 : (hn <= INT_MAX)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (hn - needle_len))) (PreH17 : ((j + needle_len) <= haystack_len)) (PreH18 : ((0 : Int) <= ((j + needle_len) - 1))) (PreH19 : (((j + needle_len) - 1) < hn)) (PreH20 : ((0 : Int) <= ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))))) (PreH21 : (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) < 256)) (PreH22 : ((0 : Int) < mp)) (PreH23 : (mp <= needle_len)) (PreH24 : ((0 : Int) <= suffix)) (PreH25 : (suffix < needle_len)) (PreH26 : ((0 : Int) <= memory)) (PreH27 : (memory < needle_len)) ,
  TT && emp 
|--
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1)) ” &&
  “ ((Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int)) = (0 : Int)) ”
  &&  emp
)

noncomputable def two_way_long_needle_entail_wit_13_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((0 : Int) >= (Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int)))) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH3 : (needle_len <= haystack_len)) (PreH4 : (haystack_len <= hn)) (PreH5 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH10 : (haystack > (0 : Int))) (PreH11 : (needle > (0 : Int))) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= hn)) (PreH14 : (hn <= INT_MAX)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (hn - needle_len))) (PreH17 : ((j + needle_len) <= haystack_len)) (PreH18 : ((0 : Int) <= ((j + needle_len) - 1))) (PreH19 : (((j + needle_len) - 1) < hn)) (PreH20 : ((0 : Int) <= ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))))) (PreH21 : (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) < 256)) (PreH22 : ((0 : Int) < mp)) (PreH23 : (mp <= needle_len)) (PreH24 : ((0 : Int) <= suffix)) (PreH25 : (suffix < needle_len)) (PreH26 : ((0 : Int) <= memory)) (PreH27 : (memory < needle_len)) ,
  ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))

noncomputable def two_way_long_needle_entail_wit_13_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((0 : Int) >= (Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int)))) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH3 : (needle_len <= haystack_len)) (PreH4 : (haystack_len <= hn)) (PreH5 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH10 : (haystack > (0 : Int))) (PreH11 : (needle > (0 : Int))) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= hn)) (PreH14 : (hn <= INT_MAX)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (hn - needle_len))) (PreH17 : ((j + needle_len) <= haystack_len)) (PreH18 : ((0 : Int) <= ((j + needle_len) - 1))) (PreH19 : (((j + needle_len) - 1) < hn)) (PreH20 : ((0 : Int) <= ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))))) (PreH21 : (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) < 256)) (PreH22 : ((0 : Int) < mp)) (PreH23 : (mp <= needle_len)) (PreH24 : ((0 : Int) <= suffix)) (PreH25 : (suffix < needle_len)) (PreH26 : ((0 : Int) <= memory)) (PreH27 : (memory < needle_len)) ,
  ((Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int)) = (0 : Int))

noncomputable def two_way_long_needle_entail_wit_14_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (memory : Int) (j : Int) (suffix : Int) (shift : Int) ,
forall (PreH1 : (suffix > memory)) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH3 : (needle_len <= haystack_len)) (PreH4 : (haystack_len <= hn)) (PreH5 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH9 : (shift = (0 : Int))) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH12 : (haystack > (0 : Int))) (PreH13 : (needle > (0 : Int))) (PreH14 : (32 < needle_len)) (PreH15 : (needle_len <= hn)) (PreH16 : (hn <= INT_MAX)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= (hn - needle_len))) (PreH19 : ((j + needle_len) <= haystack_len)) (PreH20 : ((0 : Int) < mp)) (PreH21 : (mp <= needle_len)) (PreH22 : ((0 : Int) <= suffix)) (PreH23 : (suffix < needle_len)) (PreH24 : ((0 : Int) <= memory)) (PreH25 : (memory < needle_len)) ,
  ((( &( "shift" ) )) # Int |-> (shift))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((suffix + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  EX table_2 : (List Int),
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_right  (hay0) (needle0) (suffix) (mp) (j) (memory) (suffix)) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp))) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j suffix suffix) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1)) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table_2) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (hn - needle_len)) ” &&
  “ ((j + needle_len) <= haystack_len) ” &&
  “ ((0 : Int) < mp) ” &&
  “ (mp <= needle_len) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (suffix < needle_len) ” &&
  “ ((0 : Int) <= memory) ” &&
  “ (memory < needle_len) ” &&
  “ (suffix <= suffix) ” &&
  “ (memory <= suffix) ” &&
  “ (suffix <= (needle_len - 1)) ”
  &&  ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((suffix + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table_2)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
) ∨
(
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (memory : Int) (j : Int) (suffix : Int) (shift : Int) ,
forall (PreH1 : (suffix > memory)) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH3 : (needle_len <= haystack_len)) (PreH4 : (haystack_len <= hn)) (PreH5 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH9 : (shift = (0 : Int))) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH12 : (haystack > (0 : Int))) (PreH13 : (needle > (0 : Int))) (PreH14 : (32 < needle_len)) (PreH15 : (needle_len <= hn)) (PreH16 : (hn <= INT_MAX)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= (hn - needle_len))) (PreH19 : ((j + needle_len) <= haystack_len)) (PreH20 : ((0 : Int) < mp)) (PreH21 : (mp <= needle_len)) (PreH22 : ((0 : Int) <= suffix)) (PreH23 : (suffix < needle_len)) (PreH24 : ((0 : Int) <= memory)) (PreH25 : (memory < needle_len)) ,
  TT && emp 
|--
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j suffix suffix) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_right  (hay0) (needle0) (suffix) (mp) (j) (memory) (suffix)) X) ”
  &&  emp
)

noncomputable def two_way_long_needle_entail_wit_14_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (memory : Int) (j : Int) (suffix : Int) (shift : Int) ,
forall (PreH1 : (suffix > memory)) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH3 : (needle_len <= haystack_len)) (PreH4 : (haystack_len <= hn)) (PreH5 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH9 : (shift = (0 : Int))) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH12 : (haystack > (0 : Int))) (PreH13 : (needle > (0 : Int))) (PreH14 : (32 < needle_len)) (PreH15 : (needle_len <= hn)) (PreH16 : (hn <= INT_MAX)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= (hn - needle_len))) (PreH19 : ((j + needle_len) <= haystack_len)) (PreH20 : ((0 : Int) < mp)) (PreH21 : (mp <= needle_len)) (PreH22 : ((0 : Int) <= suffix)) (PreH23 : (suffix < needle_len)) (PreH24 : ((0 : Int) <= memory)) (PreH25 : (memory < needle_len)) ,
  ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j suffix suffix)

noncomputable def two_way_long_needle_entail_wit_14_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (memory : Int) (j : Int) (suffix : Int) (shift : Int) ,
forall (PreH1 : (suffix > memory)) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH3 : (needle_len <= haystack_len)) (PreH4 : (haystack_len <= hn)) (PreH5 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH9 : (shift = (0 : Int))) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH12 : (haystack > (0 : Int))) (PreH13 : (needle > (0 : Int))) (PreH14 : (32 < needle_len)) (PreH15 : (needle_len <= hn)) (PreH16 : (hn <= INT_MAX)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= (hn - needle_len))) (PreH19 : ((j + needle_len) <= haystack_len)) (PreH20 : ((0 : Int) < mp)) (PreH21 : (mp <= needle_len)) (PreH22 : ((0 : Int) <= suffix)) (PreH23 : (suffix < needle_len)) (PreH24 : ((0 : Int) <= memory)) (PreH25 : (memory < needle_len)) ,
  ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_right  (hay0) (needle0) (suffix) (mp) (j) (memory) (suffix)) X)

noncomputable def two_way_long_needle_entail_wit_14_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (memory : Int) (j : Int) (suffix : Int) (shift : Int) ,
forall (PreH1 : (suffix <= memory)) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH3 : (needle_len <= haystack_len)) (PreH4 : (haystack_len <= hn)) (PreH5 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH9 : (shift = (0 : Int))) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH12 : (haystack > (0 : Int))) (PreH13 : (needle > (0 : Int))) (PreH14 : (32 < needle_len)) (PreH15 : (needle_len <= hn)) (PreH16 : (hn <= INT_MAX)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= (hn - needle_len))) (PreH19 : ((j + needle_len) <= haystack_len)) (PreH20 : ((0 : Int) < mp)) (PreH21 : (mp <= needle_len)) (PreH22 : ((0 : Int) <= suffix)) (PreH23 : (suffix < needle_len)) (PreH24 : ((0 : Int) <= memory)) (PreH25 : (memory < needle_len)) ,
  ((( &( "shift" ) )) # Int |-> (shift))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((memory + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  EX table_2 : (List Int),
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_right  (hay0) (needle0) (suffix) (mp) (j) (memory) (memory)) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp))) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j suffix memory) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1)) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table_2) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (hn - needle_len)) ” &&
  “ ((j + needle_len) <= haystack_len) ” &&
  “ ((0 : Int) < mp) ” &&
  “ (mp <= needle_len) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (suffix < needle_len) ” &&
  “ ((0 : Int) <= memory) ” &&
  “ (memory < needle_len) ” &&
  “ (suffix <= memory) ” &&
  “ (memory <= memory) ” &&
  “ (memory <= (needle_len - 1)) ”
  &&  ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((memory + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table_2)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
) ∨
(
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (memory : Int) (j : Int) (suffix : Int) (shift : Int) ,
forall (PreH1 : (suffix <= memory)) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH3 : (needle_len <= haystack_len)) (PreH4 : (haystack_len <= hn)) (PreH5 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH9 : (shift = (0 : Int))) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH12 : (haystack > (0 : Int))) (PreH13 : (needle > (0 : Int))) (PreH14 : (32 < needle_len)) (PreH15 : (needle_len <= hn)) (PreH16 : (hn <= INT_MAX)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= (hn - needle_len))) (PreH19 : ((j + needle_len) <= haystack_len)) (PreH20 : ((0 : Int) < mp)) (PreH21 : (mp <= needle_len)) (PreH22 : ((0 : Int) <= suffix)) (PreH23 : (suffix < needle_len)) (PreH24 : ((0 : Int) <= memory)) (PreH25 : (memory < needle_len)) ,
  TT && emp 
|--
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j suffix memory) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_right  (hay0) (needle0) (suffix) (mp) (j) (memory) (memory)) X) ”
  &&  emp
)

noncomputable def two_way_long_needle_entail_wit_14_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (memory : Int) (j : Int) (suffix : Int) (shift : Int) ,
forall (PreH1 : (suffix <= memory)) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH3 : (needle_len <= haystack_len)) (PreH4 : (haystack_len <= hn)) (PreH5 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH9 : (shift = (0 : Int))) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH12 : (haystack > (0 : Int))) (PreH13 : (needle > (0 : Int))) (PreH14 : (32 < needle_len)) (PreH15 : (needle_len <= hn)) (PreH16 : (hn <= INT_MAX)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= (hn - needle_len))) (PreH19 : ((j + needle_len) <= haystack_len)) (PreH20 : ((0 : Int) < mp)) (PreH21 : (mp <= needle_len)) (PreH22 : ((0 : Int) <= suffix)) (PreH23 : (suffix < needle_len)) (PreH24 : ((0 : Int) <= memory)) (PreH25 : (memory < needle_len)) ,
  ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j suffix memory)

noncomputable def two_way_long_needle_entail_wit_14_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (memory : Int) (j : Int) (suffix : Int) (shift : Int) ,
forall (PreH1 : (suffix <= memory)) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH3 : (needle_len <= haystack_len)) (PreH4 : (haystack_len <= hn)) (PreH5 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH9 : (shift = (0 : Int))) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH12 : (haystack > (0 : Int))) (PreH13 : (needle > (0 : Int))) (PreH14 : (32 < needle_len)) (PreH15 : (needle_len <= hn)) (PreH16 : (hn <= INT_MAX)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= (hn - needle_len))) (PreH19 : ((j + needle_len) <= haystack_len)) (PreH20 : ((0 : Int) < mp)) (PreH21 : (mp <= needle_len)) (PreH22 : ((0 : Int) <= suffix)) (PreH23 : (suffix < needle_len)) (PreH24 : ((0 : Int) <= memory)) (PreH25 : (memory < needle_len)) ,
  ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_right  (hay0) (needle0) (suffix) (mp) (j) (memory) (memory)) X)

noncomputable def two_way_long_needle_entail_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((Znth i needle0 (0 : Int)) = (Znth (i + j) hay0 (0 : Int)))) (PreH2 : (i < (needle_len - 1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_right  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j suffix i)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH12 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH13 : (haystack > (0 : Int))) (PreH14 : (needle > (0 : Int))) (PreH15 : (32 < needle_len)) (PreH16 : (needle_len <= hn)) (PreH17 : (hn <= INT_MAX)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= (hn - needle_len))) (PreH20 : ((j + needle_len) <= haystack_len)) (PreH21 : ((0 : Int) < mp)) (PreH22 : (mp <= needle_len)) (PreH23 : ((0 : Int) <= suffix)) (PreH24 : (suffix < needle_len)) (PreH25 : ((0 : Int) <= memory)) (PreH26 : (memory < needle_len)) (PreH27 : (suffix <= i)) (PreH28 : (memory <= i)) (PreH29 : (i <= (needle_len - 1))) ,
  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + ((i + 1) * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + (((i + j) + 1) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  EX table_2 : (List Int),
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_right  (hay0) (needle0) (suffix) (mp) (j) (memory) ((i + 1))) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp))) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j suffix (i + 1)) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1)) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table_2) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (hn - needle_len)) ” &&
  “ ((j + needle_len) <= haystack_len) ” &&
  “ ((0 : Int) < mp) ” &&
  “ (mp <= needle_len) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (suffix < needle_len) ” &&
  “ ((0 : Int) <= memory) ” &&
  “ (memory < needle_len) ” &&
  “ (suffix <= (i + 1)) ” &&
  “ (memory <= (i + 1)) ” &&
  “ ((i + 1) <= (needle_len - 1)) ”
  &&  ((( &( "pneedle" ) )) # Ptr |-> ((needle + ((i + 1) * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + (((i + 1) + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table_2)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
) ∨
(
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((Znth i needle0 (0 : Int)) = (Znth (i + j) hay0 (0 : Int)))) (PreH2 : (i < (needle_len - 1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_right  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j suffix i)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH12 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH13 : (haystack > (0 : Int))) (PreH14 : (needle > (0 : Int))) (PreH15 : (32 < needle_len)) (PreH16 : (needle_len <= hn)) (PreH17 : (hn <= INT_MAX)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= (hn - needle_len))) (PreH20 : ((j + needle_len) <= haystack_len)) (PreH21 : ((0 : Int) < mp)) (PreH22 : (mp <= needle_len)) (PreH23 : ((0 : Int) <= suffix)) (PreH24 : (suffix < needle_len)) (PreH25 : ((0 : Int) <= memory)) (PreH26 : (memory < needle_len)) (PreH27 : (suffix <= i)) (PreH28 : (memory <= i)) (PreH29 : (i <= (needle_len - 1))) ,
  TT && emp 
|--
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j suffix (i + 1)) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_right  (hay0) (needle0) (suffix) (mp) (j) (memory) ((i + 1))) X) ”
  &&  emp
)

noncomputable def two_way_long_needle_entail_wit_15_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((Znth i needle0 (0 : Int)) = (Znth (i + j) hay0 (0 : Int)))) (PreH2 : (i < (needle_len - 1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_right  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j suffix i)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH12 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH13 : (haystack > (0 : Int))) (PreH14 : (needle > (0 : Int))) (PreH15 : (32 < needle_len)) (PreH16 : (needle_len <= hn)) (PreH17 : (hn <= INT_MAX)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= (hn - needle_len))) (PreH20 : ((j + needle_len) <= haystack_len)) (PreH21 : ((0 : Int) < mp)) (PreH22 : (mp <= needle_len)) (PreH23 : ((0 : Int) <= suffix)) (PreH24 : (suffix < needle_len)) (PreH25 : ((0 : Int) <= memory)) (PreH26 : (memory < needle_len)) (PreH27 : (suffix <= i)) (PreH28 : (memory <= i)) (PreH29 : (i <= (needle_len - 1))) ,
  ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j suffix (i + 1))

noncomputable def two_way_long_needle_entail_wit_15_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((Znth i needle0 (0 : Int)) = (Znth (i + j) hay0 (0 : Int)))) (PreH2 : (i < (needle_len - 1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_right  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j suffix i)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH12 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH13 : (haystack > (0 : Int))) (PreH14 : (needle > (0 : Int))) (PreH15 : (32 < needle_len)) (PreH16 : (needle_len <= hn)) (PreH17 : (hn <= INT_MAX)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= (hn - needle_len))) (PreH20 : ((j + needle_len) <= haystack_len)) (PreH21 : ((0 : Int) < mp)) (PreH22 : (mp <= needle_len)) (PreH23 : ((0 : Int) <= suffix)) (PreH24 : (suffix < needle_len)) (PreH25 : ((0 : Int) <= memory)) (PreH26 : (memory < needle_len)) (PreH27 : (suffix <= i)) (PreH28 : (memory <= i)) (PreH29 : (i <= (needle_len - 1))) ,
  ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_right  (hay0) (needle0) (suffix) (mp) (j) (memory) ((i + 1))) X)

noncomputable def two_way_long_needle_entail_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((needle_len - 1) <= i)) (PreH2 : (i >= (needle_len - 1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_right  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j suffix i)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH12 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH13 : (haystack > (0 : Int))) (PreH14 : (needle > (0 : Int))) (PreH15 : (32 < needle_len)) (PreH16 : (needle_len <= hn)) (PreH17 : (hn <= INT_MAX)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= (hn - needle_len))) (PreH20 : ((j + needle_len) <= haystack_len)) (PreH21 : ((0 : Int) < mp)) (PreH22 : (mp <= needle_len)) (PreH23 : ((0 : Int) <= suffix)) (PreH24 : (suffix < needle_len)) (PreH25 : ((0 : Int) <= memory)) (PreH26 : (memory < needle_len)) (PreH27 : (suffix <= i)) (PreH28 : (memory <= i)) (PreH29 : (i <= (needle_len - 1))) ,
  ((( &( "pneedle" ) )) # Ptr |-> ((needle + ((suffix - 1) * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + (((suffix - 1) + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  EX table_2 : (List Int),
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_left  (hay0) (needle0) (suffix) (mp) (j) (memory) ((suffix - 1))) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp))) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j ((suffix - 1) + 1) needle_len) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table_2) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (hn - needle_len)) ” &&
  “ ((j + needle_len) <= haystack_len) ” &&
  “ ((0 : Int) < mp) ” &&
  “ (mp <= needle_len) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (suffix < needle_len) ” &&
  “ ((0 : Int) <= memory) ” &&
  “ (memory < needle_len) ” &&
  “ ((0 : Int) <= ((suffix - 1) + 1)) ” &&
  “ (((suffix - 1) + 1) <= suffix) ”
  &&  ((( &( "pneedle" ) )) # Ptr |-> ((needle + ((suffix - 1) * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + (((suffix - 1) + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table_2)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
) ∨
(
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((needle_len - 1) <= i)) (PreH2 : (i >= (needle_len - 1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_right  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j suffix i)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH12 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH13 : (haystack > (0 : Int))) (PreH14 : (needle > (0 : Int))) (PreH15 : (32 < needle_len)) (PreH16 : (needle_len <= hn)) (PreH17 : (hn <= INT_MAX)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= (hn - needle_len))) (PreH20 : ((j + needle_len) <= haystack_len)) (PreH21 : ((0 : Int) < mp)) (PreH22 : (mp <= needle_len)) (PreH23 : ((0 : Int) <= suffix)) (PreH24 : (suffix < needle_len)) (PreH25 : ((0 : Int) <= memory)) (PreH26 : (memory < needle_len)) (PreH27 : (suffix <= i)) (PreH28 : (memory <= i)) (PreH29 : (i <= (needle_len - 1))) ,
  TT && emp 
|--
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j ((suffix - 1) + 1) needle_len) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_left  (hay0) (needle0) (suffix) (mp) (j) (memory) ((suffix - 1))) X) ”
  &&  emp
)

noncomputable def two_way_long_needle_entail_wit_16_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((needle_len - 1) <= i)) (PreH2 : (i >= (needle_len - 1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_right  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j suffix i)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH12 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH13 : (haystack > (0 : Int))) (PreH14 : (needle > (0 : Int))) (PreH15 : (32 < needle_len)) (PreH16 : (needle_len <= hn)) (PreH17 : (hn <= INT_MAX)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= (hn - needle_len))) (PreH20 : ((j + needle_len) <= haystack_len)) (PreH21 : ((0 : Int) < mp)) (PreH22 : (mp <= needle_len)) (PreH23 : ((0 : Int) <= suffix)) (PreH24 : (suffix < needle_len)) (PreH25 : ((0 : Int) <= memory)) (PreH26 : (memory < needle_len)) (PreH27 : (suffix <= i)) (PreH28 : (memory <= i)) (PreH29 : (i <= (needle_len - 1))) ,
  ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j ((suffix - 1) + 1) needle_len)

noncomputable def two_way_long_needle_entail_wit_16_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((needle_len - 1) <= i)) (PreH2 : (i >= (needle_len - 1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_right  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j suffix i)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH12 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH13 : (haystack > (0 : Int))) (PreH14 : (needle > (0 : Int))) (PreH15 : (32 < needle_len)) (PreH16 : (needle_len <= hn)) (PreH17 : (hn <= INT_MAX)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= (hn - needle_len))) (PreH20 : ((j + needle_len) <= haystack_len)) (PreH21 : ((0 : Int) < mp)) (PreH22 : (mp <= needle_len)) (PreH23 : ((0 : Int) <= suffix)) (PreH24 : (suffix < needle_len)) (PreH25 : ((0 : Int) <= memory)) (PreH26 : (memory < needle_len)) (PreH27 : (suffix <= i)) (PreH28 : (memory <= i)) (PreH29 : (i <= (needle_len - 1))) ,
  ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_left  (hay0) (needle0) (suffix) (mp) (j) (memory) ((suffix - 1))) X)

noncomputable def two_way_long_needle_entail_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((Znth i needle0 (0 : Int)) = (Znth (i + j) hay0 (0 : Int)))) (PreH2 : (memory < (i + 1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_left  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j (i + 1) needle_len)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH12 : (haystack > (0 : Int))) (PreH13 : (needle > (0 : Int))) (PreH14 : (32 < needle_len)) (PreH15 : (needle_len <= hn)) (PreH16 : (hn <= INT_MAX)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= (hn - needle_len))) (PreH19 : ((j + needle_len) <= haystack_len)) (PreH20 : ((0 : Int) < mp)) (PreH21 : (mp <= needle_len)) (PreH22 : ((0 : Int) <= suffix)) (PreH23 : (suffix < needle_len)) (PreH24 : ((0 : Int) <= memory)) (PreH25 : (memory < needle_len)) (PreH26 : ((0 : Int) <= (i + 1))) (PreH27 : ((i + 1) <= suffix)) ,
  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + ((i + (-1)) * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + (((i + j) + (-1)) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  EX table_2 : (List Int),
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_left  (hay0) (needle0) (suffix) (mp) (j) (memory) ((i - 1))) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp))) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j ((i - 1) + 1) needle_len) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table_2) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (hn - needle_len)) ” &&
  “ ((j + needle_len) <= haystack_len) ” &&
  “ ((0 : Int) < mp) ” &&
  “ (mp <= needle_len) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (suffix < needle_len) ” &&
  “ ((0 : Int) <= memory) ” &&
  “ (memory < needle_len) ” &&
  “ ((0 : Int) <= ((i - 1) + 1)) ” &&
  “ (((i - 1) + 1) <= suffix) ”
  &&  ((( &( "pneedle" ) )) # Ptr |-> ((needle + ((i - 1) * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + (((i - 1) + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table_2)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
) ∨
(
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((Znth i needle0 (0 : Int)) = (Znth (i + j) hay0 (0 : Int)))) (PreH2 : (memory < (i + 1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_left  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j (i + 1) needle_len)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH12 : (haystack > (0 : Int))) (PreH13 : (needle > (0 : Int))) (PreH14 : (32 < needle_len)) (PreH15 : (needle_len <= hn)) (PreH16 : (hn <= INT_MAX)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= (hn - needle_len))) (PreH19 : ((j + needle_len) <= haystack_len)) (PreH20 : ((0 : Int) < mp)) (PreH21 : (mp <= needle_len)) (PreH22 : ((0 : Int) <= suffix)) (PreH23 : (suffix < needle_len)) (PreH24 : ((0 : Int) <= memory)) (PreH25 : (memory < needle_len)) (PreH26 : ((0 : Int) <= (i + 1))) (PreH27 : ((i + 1) <= suffix)) ,
  TT && emp 
|--
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j ((i - 1) + 1) needle_len) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_left  (hay0) (needle0) (suffix) (mp) (j) (memory) ((i - 1))) X) ”
  &&  emp
)

noncomputable def two_way_long_needle_entail_wit_17_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((Znth i needle0 (0 : Int)) = (Znth (i + j) hay0 (0 : Int)))) (PreH2 : (memory < (i + 1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_left  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j (i + 1) needle_len)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH12 : (haystack > (0 : Int))) (PreH13 : (needle > (0 : Int))) (PreH14 : (32 < needle_len)) (PreH15 : (needle_len <= hn)) (PreH16 : (hn <= INT_MAX)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= (hn - needle_len))) (PreH19 : ((j + needle_len) <= haystack_len)) (PreH20 : ((0 : Int) < mp)) (PreH21 : (mp <= needle_len)) (PreH22 : ((0 : Int) <= suffix)) (PreH23 : (suffix < needle_len)) (PreH24 : ((0 : Int) <= memory)) (PreH25 : (memory < needle_len)) (PreH26 : ((0 : Int) <= (i + 1))) (PreH27 : ((i + 1) <= suffix)) ,
  ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j ((i - 1) + 1) needle_len)

noncomputable def two_way_long_needle_entail_wit_17_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((Znth i needle0 (0 : Int)) = (Znth (i + j) hay0 (0 : Int)))) (PreH2 : (memory < (i + 1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_left  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j (i + 1) needle_len)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH12 : (haystack > (0 : Int))) (PreH13 : (needle > (0 : Int))) (PreH14 : (32 < needle_len)) (PreH15 : (needle_len <= hn)) (PreH16 : (hn <= INT_MAX)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= (hn - needle_len))) (PreH19 : ((j + needle_len) <= haystack_len)) (PreH20 : ((0 : Int) < mp)) (PreH21 : (mp <= needle_len)) (PreH22 : ((0 : Int) <= suffix)) (PreH23 : (suffix < needle_len)) (PreH24 : ((0 : Int) <= memory)) (PreH25 : (memory < needle_len)) (PreH26 : ((0 : Int) <= (i + 1))) (PreH27 : ((i + 1) <= suffix)) ,
  ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_left  (hay0) (needle0) (suffix) (mp) (j) (memory) ((i - 1))) X)

noncomputable def two_way_long_needle_entail_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((i + 1) < (memory + 1))) (PreH2 : (memory >= (i + 1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_left  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j (i + 1) needle_len)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH12 : (haystack > (0 : Int))) (PreH13 : (needle > (0 : Int))) (PreH14 : (32 < needle_len)) (PreH15 : (needle_len <= hn)) (PreH16 : (hn <= INT_MAX)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= (hn - needle_len))) (PreH19 : ((j + needle_len) <= haystack_len)) (PreH20 : ((0 : Int) < mp)) (PreH21 : (mp <= needle_len)) (PreH22 : ((0 : Int) <= suffix)) (PreH23 : (suffix < needle_len)) (PreH24 : ((0 : Int) <= memory)) (PreH25 : (memory < needle_len)) (PreH26 : ((0 : Int) <= (i + 1))) (PreH27 : ((i + 1) <= suffix)) ,
  ((( &( "pneedle" ) )) # Ptr |-> ((needle + (i * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((i + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  EX table_2 : (List Int),
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_left  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp))) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j (i + 1) needle_len) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table_2) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (hn - needle_len)) ” &&
  “ ((j + needle_len) <= haystack_len) ” &&
  “ ((0 : Int) < mp) ” &&
  “ (mp <= needle_len) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (suffix < needle_len) ” &&
  “ ((0 : Int) <= memory) ” &&
  “ (memory < needle_len) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= suffix) ” &&
  “ ((i + 1) < (memory + 1)) ”
  &&  ((( &( "pneedle" ) )) # Ptr |->_)
  ** ((( &( "phaystack" ) )) # Ptr |->_)
  ** (intArray.undef_full ( &( "shift_table" ) ) 256)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)

noncomputable def two_way_long_needle_entail_wit_19_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((i + 1) >= (memory + 1))) (PreH2 : ((Znth i needle0 (0 : Int)) ≠ (Znth (i + j) hay0 (0 : Int)))) (PreH3 : (memory < (i + 1))) (PreH4 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= hn)) (PreH7 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_left  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j (i + 1) needle_len)) (PreH12 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH13 : (haystack > (0 : Int))) (PreH14 : (needle > (0 : Int))) (PreH15 : (32 < needle_len)) (PreH16 : (needle_len <= hn)) (PreH17 : (hn <= INT_MAX)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= (hn - needle_len))) (PreH20 : ((j + needle_len) <= haystack_len)) (PreH21 : ((0 : Int) < mp)) (PreH22 : (mp <= needle_len)) (PreH23 : ((0 : Int) <= suffix)) (PreH24 : (suffix < needle_len)) (PreH25 : ((0 : Int) <= memory)) (PreH26 : (memory < needle_len)) (PreH27 : ((0 : Int) <= (i + 1))) (PreH28 : ((i + 1) <= suffix)) ,
  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  EX table_2 : (List Int),
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) ((j + mp)) ((needle_len - mp))) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp))) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 (j + mp) mp (needle_len - mp)) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table_2) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ ((0 : Int) <= (j + mp)) ” &&
  “ ((j + mp) <= hn) ” &&
  “ ((j + mp) <= haystack_len) ” &&
  “ ((0 : Int) < mp) ” &&
  “ (mp <= needle_len) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (suffix < needle_len) ” &&
  “ ((0 : Int) <= (needle_len - mp)) ” &&
  “ ((needle_len - mp) < needle_len) ”
  &&  ((( &( "i" ) )) # Int |->_)
  ** (intArray.full ( &( "shift_table" ) ) 256 table_2)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
) ∨
(
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((i + 1) >= (memory + 1))) (PreH2 : ((Znth i needle0 (0 : Int)) ≠ (Znth (i + j) hay0 (0 : Int)))) (PreH3 : (memory < (i + 1))) (PreH4 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= hn)) (PreH7 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_left  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j (i + 1) needle_len)) (PreH12 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH13 : (haystack > (0 : Int))) (PreH14 : (needle > (0 : Int))) (PreH15 : (32 < needle_len)) (PreH16 : (needle_len <= hn)) (PreH17 : (hn <= INT_MAX)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= (hn - needle_len))) (PreH20 : ((j + needle_len) <= haystack_len)) (PreH21 : ((0 : Int) < mp)) (PreH22 : (mp <= needle_len)) (PreH23 : ((0 : Int) <= suffix)) (PreH24 : (suffix < needle_len)) (PreH25 : ((0 : Int) <= memory)) (PreH26 : (memory < needle_len)) (PreH27 : ((0 : Int) <= (i + 1))) (PreH28 : ((i + 1) <= suffix)) ,
  TT && emp 
|--
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 (j + mp) mp (needle_len - mp)) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) ((j + mp)) ((needle_len - mp))) X) ”
  &&  emp
)

noncomputable def two_way_long_needle_entail_wit_19_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((i + 1) >= (memory + 1))) (PreH2 : ((Znth i needle0 (0 : Int)) ≠ (Znth (i + j) hay0 (0 : Int)))) (PreH3 : (memory < (i + 1))) (PreH4 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= hn)) (PreH7 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_left  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j (i + 1) needle_len)) (PreH12 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH13 : (haystack > (0 : Int))) (PreH14 : (needle > (0 : Int))) (PreH15 : (32 < needle_len)) (PreH16 : (needle_len <= hn)) (PreH17 : (hn <= INT_MAX)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= (hn - needle_len))) (PreH20 : ((j + needle_len) <= haystack_len)) (PreH21 : ((0 : Int) < mp)) (PreH22 : (mp <= needle_len)) (PreH23 : ((0 : Int) <= suffix)) (PreH24 : (suffix < needle_len)) (PreH25 : ((0 : Int) <= memory)) (PreH26 : (memory < needle_len)) (PreH27 : ((0 : Int) <= (i + 1))) (PreH28 : ((i + 1) <= suffix)) ,
  ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 (j + mp) mp (needle_len - mp))

noncomputable def two_way_long_needle_entail_wit_19_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((i + 1) >= (memory + 1))) (PreH2 : ((Znth i needle0 (0 : Int)) ≠ (Znth (i + j) hay0 (0 : Int)))) (PreH3 : (memory < (i + 1))) (PreH4 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= hn)) (PreH7 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_left  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j (i + 1) needle_len)) (PreH12 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH13 : (haystack > (0 : Int))) (PreH14 : (needle > (0 : Int))) (PreH15 : (32 < needle_len)) (PreH16 : (needle_len <= hn)) (PreH17 : (hn <= INT_MAX)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= (hn - needle_len))) (PreH20 : ((j + needle_len) <= haystack_len)) (PreH21 : ((0 : Int) < mp)) (PreH22 : (mp <= needle_len)) (PreH23 : ((0 : Int) <= suffix)) (PreH24 : (suffix < needle_len)) (PreH25 : ((0 : Int) <= memory)) (PreH26 : (memory < needle_len)) (PreH27 : ((0 : Int) <= (i + 1))) (PreH28 : ((i + 1) <= suffix)) ,
  ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) ((j + mp)) ((needle_len - mp))) X)

noncomputable def two_way_long_needle_entail_wit_19_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((needle_len - 1) > i)) (PreH2 : ((Znth i needle0 (0 : Int)) ≠ (Znth (i + j) hay0 (0 : Int)))) (PreH3 : (i < (needle_len - 1))) (PreH4 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= hn)) (PreH7 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_right  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j suffix i)) (PreH12 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH13 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH14 : (haystack > (0 : Int))) (PreH15 : (needle > (0 : Int))) (PreH16 : (32 < needle_len)) (PreH17 : (needle_len <= hn)) (PreH18 : (hn <= INT_MAX)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= (hn - needle_len))) (PreH21 : ((j + needle_len) <= haystack_len)) (PreH22 : ((0 : Int) < mp)) (PreH23 : (mp <= needle_len)) (PreH24 : ((0 : Int) <= suffix)) (PreH25 : (suffix < needle_len)) (PreH26 : ((0 : Int) <= memory)) (PreH27 : (memory < needle_len)) (PreH28 : (suffix <= i)) (PreH29 : (memory <= i)) (PreH30 : (i <= (needle_len - 1))) ,
  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  EX table_2 : (List Int),
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) ((j + ((i - suffix) + 1))) ((0 : Int))) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp))) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 (j + ((i - suffix) + 1)) mp (0 : Int)) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table_2) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ ((0 : Int) <= (j + ((i - suffix) + 1))) ” &&
  “ ((j + ((i - suffix) + 1)) <= hn) ” &&
  “ ((j + ((i - suffix) + 1)) <= haystack_len) ” &&
  “ ((0 : Int) < mp) ” &&
  “ (mp <= needle_len) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (suffix < needle_len) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < needle_len) ”
  &&  ((( &( "i" ) )) # Int |->_)
  ** (intArray.full ( &( "shift_table" ) ) 256 table_2)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
) ∨
(
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((needle_len - 1) > i)) (PreH2 : ((Znth i needle0 (0 : Int)) ≠ (Znth (i + j) hay0 (0 : Int)))) (PreH3 : (i < (needle_len - 1))) (PreH4 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= hn)) (PreH7 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_right  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j suffix i)) (PreH12 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH13 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH14 : (haystack > (0 : Int))) (PreH15 : (needle > (0 : Int))) (PreH16 : (32 < needle_len)) (PreH17 : (needle_len <= hn)) (PreH18 : (hn <= INT_MAX)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= (hn - needle_len))) (PreH21 : ((j + needle_len) <= haystack_len)) (PreH22 : ((0 : Int) < mp)) (PreH23 : (mp <= needle_len)) (PreH24 : ((0 : Int) <= suffix)) (PreH25 : (suffix < needle_len)) (PreH26 : ((0 : Int) <= memory)) (PreH27 : (memory < needle_len)) (PreH28 : (suffix <= i)) (PreH29 : (memory <= i)) (PreH30 : (i <= (needle_len - 1))) ,
  TT && emp 
|--
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 (j + ((i - suffix) + 1)) mp (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) ((j + ((i - suffix) + 1))) ((0 : Int))) X) ”
  &&  emp
)

noncomputable def two_way_long_needle_entail_wit_19_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((needle_len - 1) > i)) (PreH2 : ((Znth i needle0 (0 : Int)) ≠ (Znth (i + j) hay0 (0 : Int)))) (PreH3 : (i < (needle_len - 1))) (PreH4 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= hn)) (PreH7 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_right  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j suffix i)) (PreH12 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH13 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH14 : (haystack > (0 : Int))) (PreH15 : (needle > (0 : Int))) (PreH16 : (32 < needle_len)) (PreH17 : (needle_len <= hn)) (PreH18 : (hn <= INT_MAX)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= (hn - needle_len))) (PreH21 : ((j + needle_len) <= haystack_len)) (PreH22 : ((0 : Int) < mp)) (PreH23 : (mp <= needle_len)) (PreH24 : ((0 : Int) <= suffix)) (PreH25 : (suffix < needle_len)) (PreH26 : ((0 : Int) <= memory)) (PreH27 : (memory < needle_len)) (PreH28 : (suffix <= i)) (PreH29 : (memory <= i)) (PreH30 : (i <= (needle_len - 1))) ,
  ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 (j + ((i - suffix) + 1)) mp (0 : Int))

noncomputable def two_way_long_needle_entail_wit_19_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ((needle_len - 1) > i)) (PreH2 : ((Znth i needle0 (0 : Int)) ≠ (Znth (i + j) hay0 (0 : Int)))) (PreH3 : (i < (needle_len - 1))) (PreH4 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= hn)) (PreH7 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_right  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j suffix i)) (PreH12 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH13 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH14 : (haystack > (0 : Int))) (PreH15 : (needle > (0 : Int))) (PreH16 : (32 < needle_len)) (PreH17 : (needle_len <= hn)) (PreH18 : (hn <= INT_MAX)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= (hn - needle_len))) (PreH21 : ((j + needle_len) <= haystack_len)) (PreH22 : ((0 : Int) < mp)) (PreH23 : (mp <= needle_len)) (PreH24 : ((0 : Int) <= suffix)) (PreH25 : (suffix < needle_len)) (PreH26 : ((0 : Int) <= memory)) (PreH27 : (memory < needle_len)) (PreH28 : (suffix <= i)) (PreH29 : (memory <= i)) (PreH30 : (i <= (needle_len - 1))) ,
  ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) ((j + ((i - suffix) + 1))) ((0 : Int))) X)

noncomputable def two_way_long_needle_entail_wit_19_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (memory : Int) (j : Int) (suffix : Int) (shift : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.valid_skip  hay0 needle0 j shift)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH10 : (haystack > (0 : Int))) (PreH11 : (needle > (0 : Int))) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= hn)) (PreH14 : (hn <= INT_MAX)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (hn - needle_len))) (PreH17 : ((j + needle_len) <= haystack_len)) (PreH18 : ((0 : Int) < shift)) (PreH19 : (shift <= needle_len)) (PreH20 : ((0 : Int) < mp)) (PreH21 : (mp <= needle_len)) (PreH22 : ((0 : Int) <= suffix)) (PreH23 : (suffix < needle_len)) ,
  ((( &( "shift" ) )) # Int |-> (shift))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  EX table_2 : (List Int),
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) ((j + shift)) ((0 : Int))) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp))) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 (j + shift) mp (0 : Int)) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table_2) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ ((0 : Int) <= (j + shift)) ” &&
  “ ((j + shift) <= hn) ” &&
  “ ((j + shift) <= haystack_len) ” &&
  “ ((0 : Int) < mp) ” &&
  “ (mp <= needle_len) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (suffix < needle_len) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < needle_len) ”
  &&  ((( &( "shift" ) )) # Int |->_)
  ** (intArray.full ( &( "shift_table" ) ) 256 table_2)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
) ∨
(
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (memory : Int) (j : Int) (suffix : Int) (shift : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.valid_skip  hay0 needle0 j shift)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH10 : (haystack > (0 : Int))) (PreH11 : (needle > (0 : Int))) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= hn)) (PreH14 : (hn <= INT_MAX)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (hn - needle_len))) (PreH17 : ((j + needle_len) <= haystack_len)) (PreH18 : ((0 : Int) < shift)) (PreH19 : (shift <= needle_len)) (PreH20 : ((0 : Int) < mp)) (PreH21 : (mp <= needle_len)) (PreH22 : ((0 : Int) <= suffix)) (PreH23 : (suffix < needle_len)) ,
  TT && emp 
|--
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 (j + shift) mp (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) ((j + shift)) ((0 : Int))) X) ”
  &&  emp
)

noncomputable def two_way_long_needle_entail_wit_19_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (memory : Int) (j : Int) (suffix : Int) (shift : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.valid_skip  hay0 needle0 j shift)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH10 : (haystack > (0 : Int))) (PreH11 : (needle > (0 : Int))) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= hn)) (PreH14 : (hn <= INT_MAX)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (hn - needle_len))) (PreH17 : ((j + needle_len) <= haystack_len)) (PreH18 : ((0 : Int) < shift)) (PreH19 : (shift <= needle_len)) (PreH20 : ((0 : Int) < mp)) (PreH21 : (mp <= needle_len)) (PreH22 : ((0 : Int) <= suffix)) (PreH23 : (suffix < needle_len)) ,
  ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 (j + shift) mp (0 : Int))

noncomputable def two_way_long_needle_entail_wit_19_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (memory : Int) (j : Int) (suffix : Int) (shift : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.valid_skip  hay0 needle0 j shift)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH10 : (haystack > (0 : Int))) (PreH11 : (needle > (0 : Int))) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= hn)) (PreH14 : (hn <= INT_MAX)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (hn - needle_len))) (PreH17 : ((j + needle_len) <= haystack_len)) (PreH18 : ((0 : Int) < shift)) (PreH19 : (shift <= needle_len)) (PreH20 : ((0 : Int) < mp)) (PreH21 : (mp <= needle_len)) (PreH22 : ((0 : Int) <= suffix)) (PreH23 : (suffix < needle_len)) ,
  ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) ((j + shift)) ((0 : Int))) X)

noncomputable def two_way_long_needle_entail_wit_20_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (suffix : Int) (retval : Int) ,
forall (PreH1 : (suffix > (needle_len - suffix))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_rel_lib.memcmp_result  needle0 (0 : Int) mp suffix retval)) (PreH4 : (INT_MIN <= retval)) (PreH5 : (retval <= INT_MAX)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= hn)) (PreH9 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= hn)) (PreH14 : (hn <= INT_MAX)) (PreH15 : (haystack > (0 : Int))) (PreH16 : (needle > (0 : Int))) (PreH17 : ((0 : Int) < mp)) (PreH18 : (mp <= needle_len)) (PreH19 : ((0 : Int) <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : ((mp + suffix) <= needle_len)) ,
  (ucharArray.full needle needle_len needle0)
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  EX table_2 : (List Int),
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) ((suffix + 1)) ((0 : Int))) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table_2) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= hn) ” &&
  “ ((0 : Int) <= haystack_len) ” &&
  “ ((0 : Int) < suffix) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (suffix < needle_len) ” &&
  “ ((0 : Int) < (suffix + 1)) ” &&
  “ ((suffix + 1) <= needle_len) ”
  &&  (intArray.full ( &( "shift_table" ) ) 256 table_2)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
) ∨
(
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (suffix : Int) (retval : Int) ,
forall (PreH1 : (suffix > (needle_len - suffix))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_rel_lib.memcmp_result  needle0 (0 : Int) mp suffix retval)) (PreH4 : (INT_MIN <= retval)) (PreH5 : (retval <= INT_MAX)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= hn)) (PreH9 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= hn)) (PreH14 : (hn <= INT_MAX)) (PreH15 : (haystack > (0 : Int))) (PreH16 : (needle > (0 : Int))) (PreH17 : ((0 : Int) < mp)) (PreH18 : (mp <= needle_len)) (PreH19 : ((0 : Int) <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : ((mp + suffix) <= needle_len)) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) ((suffix + 1)) ((0 : Int))) X) ”
  &&  emp
)

noncomputable def two_way_long_needle_entail_wit_20_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (suffix : Int) (retval : Int) ,
forall (PreH1 : (suffix > (needle_len - suffix))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_rel_lib.memcmp_result  needle0 (0 : Int) mp suffix retval)) (PreH4 : (INT_MIN <= retval)) (PreH5 : (retval <= INT_MAX)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= hn)) (PreH9 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= hn)) (PreH14 : (hn <= INT_MAX)) (PreH15 : (haystack > (0 : Int))) (PreH16 : (needle > (0 : Int))) (PreH17 : ((0 : Int) < mp)) (PreH18 : (mp <= needle_len)) (PreH19 : ((0 : Int) <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : ((mp + suffix) <= needle_len)) ,
  ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) ((suffix + 1)) ((0 : Int))) X)

noncomputable def two_way_long_needle_entail_wit_20_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (suffix : Int) (retval : Int) ,
forall (PreH1 : (suffix <= (needle_len - suffix))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_rel_lib.memcmp_result  needle0 (0 : Int) mp suffix retval)) (PreH4 : (INT_MIN <= retval)) (PreH5 : (retval <= INT_MAX)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= hn)) (PreH9 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= hn)) (PreH14 : (hn <= INT_MAX)) (PreH15 : (haystack > (0 : Int))) (PreH16 : (needle > (0 : Int))) (PreH17 : ((0 : Int) < mp)) (PreH18 : (mp <= needle_len)) (PreH19 : ((0 : Int) <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : ((mp + suffix) <= needle_len)) ,
  (ucharArray.full needle needle_len needle0)
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  EX table_2 : (List Int),
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (((needle_len - suffix) + 1)) ((0 : Int))) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table_2) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= hn) ” &&
  “ ((0 : Int) <= haystack_len) ” &&
  “ ((0 : Int) < suffix) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (suffix < needle_len) ” &&
  “ ((0 : Int) < ((needle_len - suffix) + 1)) ” &&
  “ (((needle_len - suffix) + 1) <= needle_len) ”
  &&  (intArray.full ( &( "shift_table" ) ) 256 table_2)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
) ∨
(
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (suffix : Int) (retval : Int) ,
forall (PreH1 : (suffix <= (needle_len - suffix))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_rel_lib.memcmp_result  needle0 (0 : Int) mp suffix retval)) (PreH4 : (INT_MIN <= retval)) (PreH5 : (retval <= INT_MAX)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= hn)) (PreH9 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= hn)) (PreH14 : (hn <= INT_MAX)) (PreH15 : (haystack > (0 : Int))) (PreH16 : (needle > (0 : Int))) (PreH17 : ((0 : Int) < mp)) (PreH18 : (mp <= needle_len)) (PreH19 : ((0 : Int) <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : ((mp + suffix) <= needle_len)) ,
  TT && emp 
|--
  “ (((needle_len - suffix) + 1) <= needle_len) ” &&
  “ ((0 : Int) < suffix) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (((needle_len - suffix) + 1)) ((0 : Int))) X) ”
  &&  emp
)

noncomputable def two_way_long_needle_entail_wit_20_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (suffix : Int) (retval : Int) ,
forall (PreH1 : (suffix <= (needle_len - suffix))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_rel_lib.memcmp_result  needle0 (0 : Int) mp suffix retval)) (PreH4 : (INT_MIN <= retval)) (PreH5 : (retval <= INT_MAX)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= hn)) (PreH9 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= hn)) (PreH14 : (hn <= INT_MAX)) (PreH15 : (haystack > (0 : Int))) (PreH16 : (needle > (0 : Int))) (PreH17 : ((0 : Int) < mp)) (PreH18 : (mp <= needle_len)) (PreH19 : ((0 : Int) <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : ((mp + suffix) <= needle_len)) ,
  (((needle_len - suffix) + 1) <= needle_len)

noncomputable def two_way_long_needle_entail_wit_20_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (suffix : Int) (retval : Int) ,
forall (PreH1 : (suffix <= (needle_len - suffix))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_rel_lib.memcmp_result  needle0 (0 : Int) mp suffix retval)) (PreH4 : (INT_MIN <= retval)) (PreH5 : (retval <= INT_MAX)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= hn)) (PreH9 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= hn)) (PreH14 : (hn <= INT_MAX)) (PreH15 : (haystack > (0 : Int))) (PreH16 : (needle > (0 : Int))) (PreH17 : ((0 : Int) < mp)) (PreH18 : (mp <= needle_len)) (PreH19 : ((0 : Int) <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : ((mp + suffix) <= needle_len)) ,
  ((0 : Int) < suffix)

noncomputable def two_way_long_needle_entail_wit_20_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (suffix : Int) (retval : Int) ,
forall (PreH1 : (suffix <= (needle_len - suffix))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_rel_lib.memcmp_result  needle0 (0 : Int) mp suffix retval)) (PreH4 : (INT_MIN <= retval)) (PreH5 : (retval <= INT_MAX)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= hn)) (PreH9 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= hn)) (PreH14 : (hn <= INT_MAX)) (PreH15 : (haystack > (0 : Int))) (PreH16 : (needle > (0 : Int))) (PreH17 : ((0 : Int) < mp)) (PreH18 : (mp <= needle_len)) (PreH19 : ((0 : Int) <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : ((mp + suffix) <= needle_len)) ,
  ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (((needle_len - suffix) + 1)) ((0 : Int))) X)

noncomputable def two_way_long_needle_entail_wit_21_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (j : Int) (period : Int) (suffix : Int) (retval : Int) (next : Int) ,
forall (PreH1 : (haystack_len <= next)) (PreH2 : (next <= hn)) (PreH3 : (retval = 1)) (PreH4 : ((j + needle_len) <= next)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH6 : (needle_len <= haystack_len)) (PreH7 : (haystack_len <= hn)) (PreH8 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (period) (j)) X)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH10 : (haystack > (0 : Int))) (PreH11 : (needle > (0 : Int))) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= hn)) (PreH14 : (hn <= INT_MAX)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= hn)) (PreH17 : (j <= haystack_len)) (PreH18 : ((0 : Int) < suffix)) (PreH19 : ((0 : Int) <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : ((0 : Int) < period)) (PreH22 : (period <= needle_len)) (PreH23 : (retval = (0 : Int))) ,
  (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full needle needle_len needle0)
|--
  “ (haystack_len <= next) ” &&
  “ (next <= hn) ” &&
  “ (retval = (0 : Int)) ” &&
  “ (next = hn) ” &&
  “ (hn < (j + needle_len)) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (period) (j)) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= hn) ” &&
  “ (j <= haystack_len) ” &&
  “ ((0 : Int) < suffix) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (suffix < needle_len) ” &&
  “ ((0 : Int) < period) ” &&
  “ (period <= needle_len) ” &&
  “ (retval = (0 : Int)) ”
  &&  (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full needle needle_len needle0)

noncomputable def two_way_long_needle_entail_wit_21_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (j : Int) (period : Int) (suffix : Int) (retval : Int) (next : Int) ,
forall (PreH1 : (haystack_len <= next)) (PreH2 : (next <= hn)) (PreH3 : (retval = (0 : Int))) (PreH4 : (next = hn)) (PreH5 : (hn < (j + needle_len))) (PreH6 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= hn)) (PreH9 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (period) (j)) X)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH11 : (haystack > (0 : Int))) (PreH12 : (needle > (0 : Int))) (PreH13 : (32 < needle_len)) (PreH14 : (needle_len <= hn)) (PreH15 : (hn <= INT_MAX)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= hn)) (PreH18 : (j <= haystack_len)) (PreH19 : ((0 : Int) < suffix)) (PreH20 : ((0 : Int) <= suffix)) (PreH21 : (suffix < needle_len)) (PreH22 : ((0 : Int) < period)) (PreH23 : (period <= needle_len)) (PreH24 : (retval = (0 : Int))) ,
  (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full needle needle_len needle0)
|--
  “ (haystack_len <= next) ” &&
  “ (next <= hn) ” &&
  “ (retval = (0 : Int)) ” &&
  “ (next = hn) ” &&
  “ (hn < (j + needle_len)) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (period) (j)) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= hn) ” &&
  “ (j <= haystack_len) ” &&
  “ ((0 : Int) < suffix) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (suffix < needle_len) ” &&
  “ ((0 : Int) < period) ” &&
  “ (period <= needle_len) ” &&
  “ (retval = (0 : Int)) ”
  &&  (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full needle needle_len needle0)

noncomputable def two_way_long_needle_entail_wit_22_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (j : Int) (period : Int) (suffix : Int) (retval : Int) (next : Int) ,
forall (PreH1 : (haystack_len <= next)) (PreH2 : (next <= hn)) (PreH3 : (retval = 1)) (PreH4 : ((j + needle_len) <= next)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH6 : (needle_len <= haystack_len)) (PreH7 : (haystack_len <= hn)) (PreH8 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (period) (j)) X)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH10 : (haystack > (0 : Int))) (PreH11 : (needle > (0 : Int))) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= hn)) (PreH14 : (hn <= INT_MAX)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= hn)) (PreH17 : (j <= haystack_len)) (PreH18 : ((0 : Int) < suffix)) (PreH19 : ((0 : Int) <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : ((0 : Int) < period)) (PreH22 : (period <= needle_len)) (PreH23 : (retval ≠ (0 : Int))) ,
  (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full needle needle_len needle0)
|--
  “ (haystack_len <= next) ” &&
  “ (next <= hn) ” &&
  “ (retval = 1) ” &&
  “ ((j + needle_len) <= next) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (period) (j)) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= hn) ” &&
  “ (j <= haystack_len) ” &&
  “ ((0 : Int) < suffix) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (suffix < needle_len) ” &&
  “ ((0 : Int) < period) ” &&
  “ (period <= needle_len) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full needle needle_len needle0)

noncomputable def two_way_long_needle_entail_wit_22_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (j : Int) (period : Int) (suffix : Int) (retval : Int) (next : Int) ,
forall (PreH1 : (haystack_len <= next)) (PreH2 : (next <= hn)) (PreH3 : (retval = (0 : Int))) (PreH4 : (next = hn)) (PreH5 : (hn < (j + needle_len))) (PreH6 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= hn)) (PreH9 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (period) (j)) X)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH11 : (haystack > (0 : Int))) (PreH12 : (needle > (0 : Int))) (PreH13 : (32 < needle_len)) (PreH14 : (needle_len <= hn)) (PreH15 : (hn <= INT_MAX)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= hn)) (PreH18 : (j <= haystack_len)) (PreH19 : ((0 : Int) < suffix)) (PreH20 : ((0 : Int) <= suffix)) (PreH21 : (suffix < needle_len)) (PreH22 : ((0 : Int) < period)) (PreH23 : (period <= needle_len)) (PreH24 : (retval ≠ (0 : Int))) ,
  (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full needle needle_len needle0)
|--
  “ (haystack_len <= next) ” &&
  “ (next <= hn) ” &&
  “ (retval = 1) ” &&
  “ ((j + needle_len) <= next) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (period) (j)) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= hn) ” &&
  “ (j <= haystack_len) ” &&
  “ ((0 : Int) < suffix) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (suffix < needle_len) ” &&
  “ ((0 : Int) < period) ” &&
  “ (period <= needle_len) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full needle needle_len needle0)

noncomputable def two_way_long_needle_entail_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (j : Int) (period : Int) (suffix : Int) (retval : Int) (next : Int) ,
forall (PreH1 : (haystack_len <= next)) (PreH2 : (next <= hn)) (PreH3 : (retval = 1)) (PreH4 : ((j + needle_len) <= next)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH6 : (needle_len <= haystack_len)) (PreH7 : (haystack_len <= hn)) (PreH8 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (period) (j)) X)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH10 : (haystack > (0 : Int))) (PreH11 : (needle > (0 : Int))) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= hn)) (PreH14 : (hn <= INT_MAX)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= hn)) (PreH17 : (j <= haystack_len)) (PreH18 : ((0 : Int) < suffix)) (PreH19 : ((0 : Int) <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : ((0 : Int) < period)) (PreH22 : (period <= needle_len)) (PreH23 : (retval ≠ (0 : Int))) ,
  (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full needle needle_len needle0)
|--
  EX table_2 : (List Int),
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= next) ” &&
  “ (next <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (period) (j)) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table_2) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (hn - needle_len)) ” &&
  “ ((j + needle_len) <= next) ” &&
  “ ((0 : Int) <= ((j + needle_len) - 1)) ” &&
  “ (((j + needle_len) - 1) < hn) ” &&
  “ ((0 : Int) <= ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int)))) ” &&
  “ (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) < 256) ” &&
  “ ((0 : Int) < suffix) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (suffix < needle_len) ” &&
  “ ((0 : Int) < period) ” &&
  “ (period <= needle_len) ”
  &&  (intArray.full ( &( "shift_table" ) ) 256 table_2)
  ** (ucharArray.missing_i haystack ((j + needle_len) - 1) (0 : Int) hn hay0)
  ** (((haystack + (((j + needle_len) - 1) * sizeof(UCHAR)))) # UChar |-> (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int)))))
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
) ∨
(
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (j : Int) (period : Int) (suffix : Int) (retval : Int) (next : Int) ,
forall (PreH1 : (haystack_len <= next)) (PreH2 : (next <= hn)) (PreH3 : (retval = 1)) (PreH4 : ((j + needle_len) <= next)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH6 : (needle_len <= haystack_len)) (PreH7 : (haystack_len <= hn)) (PreH8 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (period) (j)) X)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH10 : (haystack > (0 : Int))) (PreH11 : (needle > (0 : Int))) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= hn)) (PreH14 : (hn <= INT_MAX)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= hn)) (PreH17 : (j <= haystack_len)) (PreH18 : ((0 : Int) < suffix)) (PreH19 : ((0 : Int) <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : ((0 : Int) < period)) (PreH22 : (period <= needle_len)) (PreH23 : (retval ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) < 256) ” &&
  “ ((0 : Int) <= ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int)))) ”
  &&  emp
)

noncomputable def two_way_long_needle_entail_wit_23_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (j : Int) (period : Int) (suffix : Int) (retval : Int) (next : Int) ,
forall (PreH1 : (haystack_len <= next)) (PreH2 : (next <= hn)) (PreH3 : (retval = 1)) (PreH4 : ((j + needle_len) <= next)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH6 : (needle_len <= haystack_len)) (PreH7 : (haystack_len <= hn)) (PreH8 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (period) (j)) X)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH10 : (haystack > (0 : Int))) (PreH11 : (needle > (0 : Int))) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= hn)) (PreH14 : (hn <= INT_MAX)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= hn)) (PreH17 : (j <= haystack_len)) (PreH18 : ((0 : Int) < suffix)) (PreH19 : ((0 : Int) <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : ((0 : Int) < period)) (PreH22 : (period <= needle_len)) (PreH23 : (retval ≠ (0 : Int))) ,
  (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) < 256)

noncomputable def two_way_long_needle_entail_wit_23_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (j : Int) (period : Int) (suffix : Int) (retval : Int) (next : Int) ,
forall (PreH1 : (haystack_len <= next)) (PreH2 : (next <= hn)) (PreH3 : (retval = 1)) (PreH4 : ((j + needle_len) <= next)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH6 : (needle_len <= haystack_len)) (PreH7 : (haystack_len <= hn)) (PreH8 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (period) (j)) X)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH10 : (haystack > (0 : Int))) (PreH11 : (needle > (0 : Int))) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= hn)) (PreH14 : (hn <= INT_MAX)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= hn)) (PreH17 : (j <= haystack_len)) (PreH18 : ((0 : Int) < suffix)) (PreH19 : ((0 : Int) <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : ((0 : Int) < period)) (PreH22 : (period <= needle_len)) (PreH23 : (retval ≠ (0 : Int))) ,
  ((0 : Int) <= ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))))

noncomputable def two_way_long_needle_entail_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : ((0 : Int) < (Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int)))) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH3 : (needle_len <= haystack_len)) (PreH4 : (haystack_len <= hn)) (PreH5 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (period) (j)) X)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH7 : (haystack > (0 : Int))) (PreH8 : (needle > (0 : Int))) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= hn)) (PreH11 : (hn <= INT_MAX)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= (hn - needle_len))) (PreH14 : ((j + needle_len) <= haystack_len)) (PreH15 : ((0 : Int) <= ((j + needle_len) - 1))) (PreH16 : (((j + needle_len) - 1) < hn)) (PreH17 : ((0 : Int) <= ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))))) (PreH18 : (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) < 256)) (PreH19 : ((0 : Int) < suffix)) (PreH20 : ((0 : Int) <= suffix)) (PreH21 : (suffix < needle_len)) (PreH22 : ((0 : Int) < period)) (PreH23 : (period <= needle_len)) ,
  (ucharArray.full haystack hn hay0)
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  EX table_2 : (List Int),
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (period) (j)) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.valid_skip  hay0 needle0 j (Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int))) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table_2) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (hn - needle_len)) ” &&
  “ ((j + needle_len) <= haystack_len) ” &&
  “ ((0 : Int) < (Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int))) ” &&
  “ ((Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int)) <= needle_len) ” &&
  “ ((0 : Int) < suffix) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (suffix < needle_len) ” &&
  “ ((0 : Int) < period) ” &&
  “ (period <= needle_len) ”
  &&  (intArray.full ( &( "shift_table" ) ) 256 table_2)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
) ∨
(
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : ((0 : Int) < (Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int)))) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH3 : (needle_len <= haystack_len)) (PreH4 : (haystack_len <= hn)) (PreH5 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (period) (j)) X)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH7 : (haystack > (0 : Int))) (PreH8 : (needle > (0 : Int))) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= hn)) (PreH11 : (hn <= INT_MAX)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= (hn - needle_len))) (PreH14 : ((j + needle_len) <= haystack_len)) (PreH15 : ((0 : Int) <= ((j + needle_len) - 1))) (PreH16 : (((j + needle_len) - 1) < hn)) (PreH17 : ((0 : Int) <= ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))))) (PreH18 : (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) < 256)) (PreH19 : ((0 : Int) < suffix)) (PreH20 : ((0 : Int) <= suffix)) (PreH21 : (suffix < needle_len)) (PreH22 : ((0 : Int) < period)) (PreH23 : (period <= needle_len)) ,
  TT && emp 
|--
  “ ((Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int)) <= needle_len) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.valid_skip  hay0 needle0 j (Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int))) ”
  &&  emp
)

noncomputable def two_way_long_needle_entail_wit_24_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : ((0 : Int) < (Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int)))) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH3 : (needle_len <= haystack_len)) (PreH4 : (haystack_len <= hn)) (PreH5 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (period) (j)) X)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH7 : (haystack > (0 : Int))) (PreH8 : (needle > (0 : Int))) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= hn)) (PreH11 : (hn <= INT_MAX)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= (hn - needle_len))) (PreH14 : ((j + needle_len) <= haystack_len)) (PreH15 : ((0 : Int) <= ((j + needle_len) - 1))) (PreH16 : (((j + needle_len) - 1) < hn)) (PreH17 : ((0 : Int) <= ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))))) (PreH18 : (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) < 256)) (PreH19 : ((0 : Int) < suffix)) (PreH20 : ((0 : Int) <= suffix)) (PreH21 : (suffix < needle_len)) (PreH22 : ((0 : Int) < period)) (PreH23 : (period <= needle_len)) ,
  ((Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int)) <= needle_len)

noncomputable def two_way_long_needle_entail_wit_24_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : ((0 : Int) < (Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int)))) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH3 : (needle_len <= haystack_len)) (PreH4 : (haystack_len <= hn)) (PreH5 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (period) (j)) X)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH7 : (haystack > (0 : Int))) (PreH8 : (needle > (0 : Int))) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= hn)) (PreH11 : (hn <= INT_MAX)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= (hn - needle_len))) (PreH14 : ((j + needle_len) <= haystack_len)) (PreH15 : ((0 : Int) <= ((j + needle_len) - 1))) (PreH16 : (((j + needle_len) - 1) < hn)) (PreH17 : ((0 : Int) <= ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))))) (PreH18 : (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) < 256)) (PreH19 : ((0 : Int) < suffix)) (PreH20 : ((0 : Int) <= suffix)) (PreH21 : (suffix < needle_len)) (PreH22 : ((0 : Int) < period)) (PreH23 : (period <= needle_len)) ,
  ( SimpleC.stdlib.glibc.two_way_rel_lib.valid_skip  hay0 needle0 j (Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int)))

noncomputable def two_way_long_needle_entail_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : ((0 : Int) >= (Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int)))) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH3 : (needle_len <= haystack_len)) (PreH4 : (haystack_len <= hn)) (PreH5 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (period) (j)) X)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH7 : (haystack > (0 : Int))) (PreH8 : (needle > (0 : Int))) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= hn)) (PreH11 : (hn <= INT_MAX)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= (hn - needle_len))) (PreH14 : ((j + needle_len) <= haystack_len)) (PreH15 : ((0 : Int) <= ((j + needle_len) - 1))) (PreH16 : (((j + needle_len) - 1) < hn)) (PreH17 : ((0 : Int) <= ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))))) (PreH18 : (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) < 256)) (PreH19 : ((0 : Int) < suffix)) (PreH20 : ((0 : Int) <= suffix)) (PreH21 : (suffix < needle_len)) (PreH22 : ((0 : Int) < period)) (PreH23 : (period <= needle_len)) ,
  (ucharArray.full haystack hn hay0)
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  EX table_2 : (List Int),
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (period) (j)) X) ” &&
  “ ((Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int)) = (0 : Int)) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1)) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table_2) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (hn - needle_len)) ” &&
  “ ((j + needle_len) <= haystack_len) ” &&
  “ ((0 : Int) < suffix) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (suffix < needle_len) ” &&
  “ ((0 : Int) < period) ” &&
  “ (period <= needle_len) ”
  &&  (intArray.full ( &( "shift_table" ) ) 256 table_2)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
) ∨
(
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : ((0 : Int) >= (Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int)))) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH3 : (needle_len <= haystack_len)) (PreH4 : (haystack_len <= hn)) (PreH5 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (period) (j)) X)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH7 : (haystack > (0 : Int))) (PreH8 : (needle > (0 : Int))) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= hn)) (PreH11 : (hn <= INT_MAX)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= (hn - needle_len))) (PreH14 : ((j + needle_len) <= haystack_len)) (PreH15 : ((0 : Int) <= ((j + needle_len) - 1))) (PreH16 : (((j + needle_len) - 1) < hn)) (PreH17 : ((0 : Int) <= ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))))) (PreH18 : (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) < 256)) (PreH19 : ((0 : Int) < suffix)) (PreH20 : ((0 : Int) <= suffix)) (PreH21 : (suffix < needle_len)) (PreH22 : ((0 : Int) < period)) (PreH23 : (period <= needle_len)) ,
  TT && emp 
|--
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1)) ” &&
  “ ((Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int)) = (0 : Int)) ”
  &&  emp
)

noncomputable def two_way_long_needle_entail_wit_25_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : ((0 : Int) >= (Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int)))) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH3 : (needle_len <= haystack_len)) (PreH4 : (haystack_len <= hn)) (PreH5 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (period) (j)) X)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH7 : (haystack > (0 : Int))) (PreH8 : (needle > (0 : Int))) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= hn)) (PreH11 : (hn <= INT_MAX)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= (hn - needle_len))) (PreH14 : ((j + needle_len) <= haystack_len)) (PreH15 : ((0 : Int) <= ((j + needle_len) - 1))) (PreH16 : (((j + needle_len) - 1) < hn)) (PreH17 : ((0 : Int) <= ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))))) (PreH18 : (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) < 256)) (PreH19 : ((0 : Int) < suffix)) (PreH20 : ((0 : Int) <= suffix)) (PreH21 : (suffix < needle_len)) (PreH22 : ((0 : Int) < period)) (PreH23 : (period <= needle_len)) ,
  ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))

noncomputable def two_way_long_needle_entail_wit_25_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : ((0 : Int) >= (Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int)))) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH3 : (needle_len <= haystack_len)) (PreH4 : (haystack_len <= hn)) (PreH5 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (period) (j)) X)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH7 : (haystack > (0 : Int))) (PreH8 : (needle > (0 : Int))) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= hn)) (PreH11 : (hn <= INT_MAX)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= (hn - needle_len))) (PreH14 : ((j + needle_len) <= haystack_len)) (PreH15 : ((0 : Int) <= ((j + needle_len) - 1))) (PreH16 : (((j + needle_len) - 1) < hn)) (PreH17 : ((0 : Int) <= ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))))) (PreH18 : (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) < 256)) (PreH19 : ((0 : Int) < suffix)) (PreH20 : ((0 : Int) <= suffix)) (PreH21 : (suffix < needle_len)) (PreH22 : ((0 : Int) < period)) (PreH23 : (period <= needle_len)) ,
  ((Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int)) = (0 : Int))

noncomputable def two_way_long_needle_entail_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (j : Int) (period : Int) (suffix : Int) (shift : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (period) (j)) X)) (PreH5 : (shift = (0 : Int))) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH8 : (haystack > (0 : Int))) (PreH9 : (needle > (0 : Int))) (PreH10 : (32 < needle_len)) (PreH11 : (needle_len <= hn)) (PreH12 : (hn <= INT_MAX)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= (hn - needle_len))) (PreH15 : ((j + needle_len) <= haystack_len)) (PreH16 : ((0 : Int) < suffix)) (PreH17 : ((0 : Int) <= suffix)) (PreH18 : (suffix < needle_len)) (PreH19 : ((0 : Int) < period)) (PreH20 : (period <= needle_len)) ,
  ((( &( "shift" ) )) # Int |-> (shift))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((suffix + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  EX table_2 : (List Int),
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_right  (hay0) (needle0) (suffix) (period) (j) (suffix)) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1)) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table_2) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (hn - needle_len)) ” &&
  “ ((j + needle_len) <= haystack_len) ” &&
  “ ((0 : Int) < suffix) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (suffix < needle_len) ” &&
  “ (suffix <= suffix) ” &&
  “ (suffix <= (needle_len - 1)) ” &&
  “ ((0 : Int) <= (suffix + j)) ” &&
  “ ((suffix + j) < hn) ” &&
  “ ((0 : Int) < period) ” &&
  “ (period <= needle_len) ”
  &&  ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + ((suffix + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table_2)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
) ∨
(
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (j : Int) (period : Int) (suffix : Int) (shift : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (period) (j)) X)) (PreH5 : (shift = (0 : Int))) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH8 : (haystack > (0 : Int))) (PreH9 : (needle > (0 : Int))) (PreH10 : (32 < needle_len)) (PreH11 : (needle_len <= hn)) (PreH12 : (hn <= INT_MAX)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= (hn - needle_len))) (PreH15 : ((j + needle_len) <= haystack_len)) (PreH16 : ((0 : Int) < suffix)) (PreH17 : ((0 : Int) <= suffix)) (PreH18 : (suffix < needle_len)) (PreH19 : ((0 : Int) < period)) (PreH20 : (period <= needle_len)) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_right  (hay0) (needle0) (suffix) (period) (j) (suffix)) X) ”
  &&  emp
)

noncomputable def two_way_long_needle_entail_wit_26_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (j : Int) (period : Int) (suffix : Int) (shift : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (period) (j)) X)) (PreH5 : (shift = (0 : Int))) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH8 : (haystack > (0 : Int))) (PreH9 : (needle > (0 : Int))) (PreH10 : (32 < needle_len)) (PreH11 : (needle_len <= hn)) (PreH12 : (hn <= INT_MAX)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= (hn - needle_len))) (PreH15 : ((j + needle_len) <= haystack_len)) (PreH16 : ((0 : Int) < suffix)) (PreH17 : ((0 : Int) <= suffix)) (PreH18 : (suffix < needle_len)) (PreH19 : ((0 : Int) < period)) (PreH20 : (period <= needle_len)) ,
  ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_right  (hay0) (needle0) (suffix) (period) (j) (suffix)) X)

noncomputable def two_way_long_needle_entail_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : ((Znth i needle0 (0 : Int)) = (Znth (i + j) hay0 (0 : Int)))) (PreH2 : (i < (needle_len - 1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_right  (hay0) (needle0) (suffix) (period) (j) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH9 : (haystack > (0 : Int))) (PreH10 : (needle > (0 : Int))) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= hn)) (PreH13 : (hn <= INT_MAX)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= (hn - needle_len))) (PreH16 : ((j + needle_len) <= haystack_len)) (PreH17 : ((0 : Int) < suffix)) (PreH18 : ((0 : Int) <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : (suffix <= i)) (PreH21 : (i <= (needle_len - 1))) (PreH22 : ((0 : Int) <= (i + j))) (PreH23 : ((i + j) < hn)) (PreH24 : ((0 : Int) < period)) (PreH25 : (period <= needle_len)) ,
  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + ((i + 1) * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + (((i + j) + 1) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  EX table_2 : (List Int),
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_right  (hay0) (needle0) (suffix) (period) (j) ((i + 1))) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1)) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table_2) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (hn - needle_len)) ” &&
  “ ((j + needle_len) <= haystack_len) ” &&
  “ ((0 : Int) < suffix) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (suffix < needle_len) ” &&
  “ (suffix <= (i + 1)) ” &&
  “ ((i + 1) <= (needle_len - 1)) ” &&
  “ ((0 : Int) <= ((i + 1) + j)) ” &&
  “ (((i + 1) + j) < hn) ” &&
  “ ((0 : Int) < period) ” &&
  “ (period <= needle_len) ”
  &&  ((( &( "pneedle" ) )) # Ptr |-> ((needle + ((i + 1) * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + (((i + 1) + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table_2)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
) ∨
(
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : ((Znth i needle0 (0 : Int)) = (Znth (i + j) hay0 (0 : Int)))) (PreH2 : (i < (needle_len - 1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_right  (hay0) (needle0) (suffix) (period) (j) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH9 : (haystack > (0 : Int))) (PreH10 : (needle > (0 : Int))) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= hn)) (PreH13 : (hn <= INT_MAX)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= (hn - needle_len))) (PreH16 : ((j + needle_len) <= haystack_len)) (PreH17 : ((0 : Int) < suffix)) (PreH18 : ((0 : Int) <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : (suffix <= i)) (PreH21 : (i <= (needle_len - 1))) (PreH22 : ((0 : Int) <= (i + j))) (PreH23 : ((i + j) < hn)) (PreH24 : ((0 : Int) < period)) (PreH25 : (period <= needle_len)) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_right  (hay0) (needle0) (suffix) (period) (j) ((i + 1))) X) ”
  &&  emp
)

noncomputable def two_way_long_needle_entail_wit_27_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : ((Znth i needle0 (0 : Int)) = (Znth (i + j) hay0 (0 : Int)))) (PreH2 : (i < (needle_len - 1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_right  (hay0) (needle0) (suffix) (period) (j) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH9 : (haystack > (0 : Int))) (PreH10 : (needle > (0 : Int))) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= hn)) (PreH13 : (hn <= INT_MAX)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= (hn - needle_len))) (PreH16 : ((j + needle_len) <= haystack_len)) (PreH17 : ((0 : Int) < suffix)) (PreH18 : ((0 : Int) <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : (suffix <= i)) (PreH21 : (i <= (needle_len - 1))) (PreH22 : ((0 : Int) <= (i + j))) (PreH23 : ((i + j) < hn)) (PreH24 : ((0 : Int) < period)) (PreH25 : (period <= needle_len)) ,
  ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_right  (hay0) (needle0) (suffix) (period) (j) ((i + 1))) X)

noncomputable def two_way_long_needle_entail_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : ((needle_len - 1) <= i)) (PreH2 : (i >= (needle_len - 1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_right  (hay0) (needle0) (suffix) (period) (j) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH9 : (haystack > (0 : Int))) (PreH10 : (needle > (0 : Int))) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= hn)) (PreH13 : (hn <= INT_MAX)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= (hn - needle_len))) (PreH16 : ((j + needle_len) <= haystack_len)) (PreH17 : ((0 : Int) < suffix)) (PreH18 : ((0 : Int) <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : (suffix <= i)) (PreH21 : (i <= (needle_len - 1))) (PreH22 : ((0 : Int) <= (i + j))) (PreH23 : ((i + j) < hn)) (PreH24 : ((0 : Int) < period)) (PreH25 : (period <= needle_len)) ,
  ((( &( "pneedle" ) )) # Ptr |-> ((needle + ((suffix - 1) * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + (((suffix - 1) + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  EX table_2 : (List Int),
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_left  (hay0) (needle0) (suffix) (period) (j) ((0 : Int)) ((suffix - 1))) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table_2) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (hn - needle_len)) ” &&
  “ ((j + needle_len) <= haystack_len) ” &&
  “ ((0 : Int) < suffix) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (suffix < needle_len) ” &&
  “ ((0 : Int) <= ((suffix - 1) + 1)) ” &&
  “ (((suffix - 1) + 1) <= suffix) ” &&
  “ ((0 : Int) <= (((suffix - 1) + 1) + j)) ” &&
  “ ((((suffix - 1) + 1) + j) <= hn) ” &&
  “ ((0 : Int) < period) ” &&
  “ (period <= needle_len) ”
  &&  ((( &( "pneedle" ) )) # Ptr |-> ((needle + ((suffix - 1) * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + (((suffix - 1) + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table_2)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
) ∨
(
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : ((needle_len - 1) <= i)) (PreH2 : (i >= (needle_len - 1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_right  (hay0) (needle0) (suffix) (period) (j) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH9 : (haystack > (0 : Int))) (PreH10 : (needle > (0 : Int))) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= hn)) (PreH13 : (hn <= INT_MAX)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= (hn - needle_len))) (PreH16 : ((j + needle_len) <= haystack_len)) (PreH17 : ((0 : Int) < suffix)) (PreH18 : ((0 : Int) <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : (suffix <= i)) (PreH21 : (i <= (needle_len - 1))) (PreH22 : ((0 : Int) <= (i + j))) (PreH23 : ((i + j) < hn)) (PreH24 : ((0 : Int) < period)) (PreH25 : (period <= needle_len)) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_left  (hay0) (needle0) (suffix) (period) (j) ((0 : Int)) ((suffix - 1))) X) ”
  &&  emp
)

noncomputable def two_way_long_needle_entail_wit_28_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : ((needle_len - 1) <= i)) (PreH2 : (i >= (needle_len - 1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_right  (hay0) (needle0) (suffix) (period) (j) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH9 : (haystack > (0 : Int))) (PreH10 : (needle > (0 : Int))) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= hn)) (PreH13 : (hn <= INT_MAX)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= (hn - needle_len))) (PreH16 : ((j + needle_len) <= haystack_len)) (PreH17 : ((0 : Int) < suffix)) (PreH18 : ((0 : Int) <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : (suffix <= i)) (PreH21 : (i <= (needle_len - 1))) (PreH22 : ((0 : Int) <= (i + j))) (PreH23 : ((i + j) < hn)) (PreH24 : ((0 : Int) < period)) (PreH25 : (period <= needle_len)) ,
  ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_left  (hay0) (needle0) (suffix) (period) (j) ((0 : Int)) ((suffix - 1))) X)

noncomputable def two_way_long_needle_entail_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : ((Znth i needle0 (0 : Int)) = (Znth (i + j) hay0 (0 : Int)))) (PreH2 : (i ≠ (-1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_left  (hay0) (needle0) (suffix) (period) (j) ((0 : Int)) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH8 : (haystack > (0 : Int))) (PreH9 : (needle > (0 : Int))) (PreH10 : (32 < needle_len)) (PreH11 : (needle_len <= hn)) (PreH12 : (hn <= INT_MAX)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= (hn - needle_len))) (PreH15 : ((j + needle_len) <= haystack_len)) (PreH16 : ((0 : Int) < suffix)) (PreH17 : ((0 : Int) <= suffix)) (PreH18 : (suffix < needle_len)) (PreH19 : ((0 : Int) <= (i + 1))) (PreH20 : ((i + 1) <= suffix)) (PreH21 : ((0 : Int) <= ((i + 1) + j))) (PreH22 : (((i + 1) + j) <= hn)) (PreH23 : ((0 : Int) < period)) (PreH24 : (period <= needle_len)) ,
  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "pneedle" ) )) # Ptr |-> ((needle + ((i + (-1)) * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + (((i + j) + (-1)) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  EX table_2 : (List Int),
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_left  (hay0) (needle0) (suffix) (period) (j) ((0 : Int)) ((i - 1))) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table_2) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (hn - needle_len)) ” &&
  “ ((j + needle_len) <= haystack_len) ” &&
  “ ((0 : Int) < suffix) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (suffix < needle_len) ” &&
  “ ((0 : Int) <= ((i - 1) + 1)) ” &&
  “ (((i - 1) + 1) <= suffix) ” &&
  “ ((0 : Int) <= (((i - 1) + 1) + j)) ” &&
  “ ((((i - 1) + 1) + j) <= hn) ” &&
  “ ((0 : Int) < period) ” &&
  “ (period <= needle_len) ”
  &&  ((( &( "pneedle" ) )) # Ptr |-> ((needle + ((i - 1) * sizeof(UCHAR)))))
  ** ((( &( "phaystack" ) )) # Ptr |-> ((haystack + (((i - 1) + j) * sizeof(UCHAR)))))
  ** (intArray.full ( &( "shift_table" ) ) 256 table_2)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
) ∨
(
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : ((Znth i needle0 (0 : Int)) = (Znth (i + j) hay0 (0 : Int)))) (PreH2 : (i ≠ (-1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_left  (hay0) (needle0) (suffix) (period) (j) ((0 : Int)) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH8 : (haystack > (0 : Int))) (PreH9 : (needle > (0 : Int))) (PreH10 : (32 < needle_len)) (PreH11 : (needle_len <= hn)) (PreH12 : (hn <= INT_MAX)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= (hn - needle_len))) (PreH15 : ((j + needle_len) <= haystack_len)) (PreH16 : ((0 : Int) < suffix)) (PreH17 : ((0 : Int) <= suffix)) (PreH18 : (suffix < needle_len)) (PreH19 : ((0 : Int) <= (i + 1))) (PreH20 : ((i + 1) <= suffix)) (PreH21 : ((0 : Int) <= ((i + 1) + j))) (PreH22 : (((i + 1) + j) <= hn)) (PreH23 : ((0 : Int) < period)) (PreH24 : (period <= needle_len)) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_left  (hay0) (needle0) (suffix) (period) (j) ((0 : Int)) ((i - 1))) X) ”
  &&  emp
)

noncomputable def two_way_long_needle_entail_wit_29_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : ((Znth i needle0 (0 : Int)) = (Znth (i + j) hay0 (0 : Int)))) (PreH2 : (i ≠ (-1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_left  (hay0) (needle0) (suffix) (period) (j) ((0 : Int)) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH8 : (haystack > (0 : Int))) (PreH9 : (needle > (0 : Int))) (PreH10 : (32 < needle_len)) (PreH11 : (needle_len <= hn)) (PreH12 : (hn <= INT_MAX)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= (hn - needle_len))) (PreH15 : ((j + needle_len) <= haystack_len)) (PreH16 : ((0 : Int) < suffix)) (PreH17 : ((0 : Int) <= suffix)) (PreH18 : (suffix < needle_len)) (PreH19 : ((0 : Int) <= (i + 1))) (PreH20 : ((i + 1) <= suffix)) (PreH21 : ((0 : Int) <= ((i + 1) + j))) (PreH22 : (((i + 1) + j) <= hn)) (PreH23 : ((0 : Int) < period)) (PreH24 : (period <= needle_len)) ,
  ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_left  (hay0) (needle0) (suffix) (period) (j) ((0 : Int)) ((i - 1))) X)

noncomputable def two_way_long_needle_entail_wit_30_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : (i ≠ (-1))) (PreH2 : ((Znth i needle0 (0 : Int)) ≠ (Znth (i + j) hay0 (0 : Int)))) (PreH3 : (i ≠ (-1))) (PreH4 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= hn)) (PreH7 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_left  (hay0) (needle0) (suffix) (period) (j) ((0 : Int)) (i)) X)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH9 : (haystack > (0 : Int))) (PreH10 : (needle > (0 : Int))) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= hn)) (PreH13 : (hn <= INT_MAX)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= (hn - needle_len))) (PreH16 : ((j + needle_len) <= haystack_len)) (PreH17 : ((0 : Int) < suffix)) (PreH18 : ((0 : Int) <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : ((0 : Int) <= (i + 1))) (PreH21 : ((i + 1) <= suffix)) (PreH22 : ((0 : Int) <= ((i + 1) + j))) (PreH23 : (((i + 1) + j) <= hn)) (PreH24 : ((0 : Int) < period)) (PreH25 : (period <= needle_len)) ,
  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  EX table_2 : (List Int),
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (period) ((j + period))) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table_2) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ ((0 : Int) <= (j + period)) ” &&
  “ ((j + period) <= hn) ” &&
  “ ((j + period) <= haystack_len) ” &&
  “ ((0 : Int) < suffix) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (suffix < needle_len) ” &&
  “ ((0 : Int) < period) ” &&
  “ (period <= needle_len) ”
  &&  ((( &( "i" ) )) # Int |->_)
  ** (intArray.full ( &( "shift_table" ) ) 256 table_2)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
) ∨
(
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : (i ≠ (-1))) (PreH2 : ((Znth i needle0 (0 : Int)) ≠ (Znth (i + j) hay0 (0 : Int)))) (PreH3 : (i ≠ (-1))) (PreH4 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= hn)) (PreH7 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_left  (hay0) (needle0) (suffix) (period) (j) ((0 : Int)) (i)) X)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH9 : (haystack > (0 : Int))) (PreH10 : (needle > (0 : Int))) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= hn)) (PreH13 : (hn <= INT_MAX)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= (hn - needle_len))) (PreH16 : ((j + needle_len) <= haystack_len)) (PreH17 : ((0 : Int) < suffix)) (PreH18 : ((0 : Int) <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : ((0 : Int) <= (i + 1))) (PreH21 : ((i + 1) <= suffix)) (PreH22 : ((0 : Int) <= ((i + 1) + j))) (PreH23 : (((i + 1) + j) <= hn)) (PreH24 : ((0 : Int) < period)) (PreH25 : (period <= needle_len)) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (period) ((j + period))) X) ”
  &&  emp
)

noncomputable def two_way_long_needle_entail_wit_30_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : (i ≠ (-1))) (PreH2 : ((Znth i needle0 (0 : Int)) ≠ (Znth (i + j) hay0 (0 : Int)))) (PreH3 : (i ≠ (-1))) (PreH4 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= hn)) (PreH7 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_left  (hay0) (needle0) (suffix) (period) (j) ((0 : Int)) (i)) X)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH9 : (haystack > (0 : Int))) (PreH10 : (needle > (0 : Int))) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= hn)) (PreH13 : (hn <= INT_MAX)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= (hn - needle_len))) (PreH16 : ((j + needle_len) <= haystack_len)) (PreH17 : ((0 : Int) < suffix)) (PreH18 : ((0 : Int) <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : ((0 : Int) <= (i + 1))) (PreH21 : ((i + 1) <= suffix)) (PreH22 : ((0 : Int) <= ((i + 1) + j))) (PreH23 : (((i + 1) + j) <= hn)) (PreH24 : ((0 : Int) < period)) (PreH25 : (period <= needle_len)) ,
  ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (period) ((j + period))) X)

noncomputable def two_way_long_needle_entail_wit_30_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : ((needle_len - 1) > i)) (PreH2 : ((Znth i needle0 (0 : Int)) ≠ (Znth (i + j) hay0 (0 : Int)))) (PreH3 : (i < (needle_len - 1))) (PreH4 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= hn)) (PreH7 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_right  (hay0) (needle0) (suffix) (period) (j) (i)) X)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH10 : (haystack > (0 : Int))) (PreH11 : (needle > (0 : Int))) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= hn)) (PreH14 : (hn <= INT_MAX)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (hn - needle_len))) (PreH17 : ((j + needle_len) <= haystack_len)) (PreH18 : ((0 : Int) < suffix)) (PreH19 : ((0 : Int) <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : (suffix <= i)) (PreH22 : (i <= (needle_len - 1))) (PreH23 : ((0 : Int) <= (i + j))) (PreH24 : ((i + j) < hn)) (PreH25 : ((0 : Int) < period)) (PreH26 : (period <= needle_len)) ,
  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  EX table_2 : (List Int),
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (period) ((j + ((i - suffix) + 1)))) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table_2) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ ((0 : Int) <= (j + ((i - suffix) + 1))) ” &&
  “ ((j + ((i - suffix) + 1)) <= hn) ” &&
  “ ((j + ((i - suffix) + 1)) <= haystack_len) ” &&
  “ ((0 : Int) < suffix) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (suffix < needle_len) ” &&
  “ ((0 : Int) < period) ” &&
  “ (period <= needle_len) ”
  &&  ((( &( "i" ) )) # Int |->_)
  ** (intArray.full ( &( "shift_table" ) ) 256 table_2)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
) ∨
(
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : ((needle_len - 1) > i)) (PreH2 : ((Znth i needle0 (0 : Int)) ≠ (Znth (i + j) hay0 (0 : Int)))) (PreH3 : (i < (needle_len - 1))) (PreH4 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= hn)) (PreH7 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_right  (hay0) (needle0) (suffix) (period) (j) (i)) X)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH10 : (haystack > (0 : Int))) (PreH11 : (needle > (0 : Int))) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= hn)) (PreH14 : (hn <= INT_MAX)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (hn - needle_len))) (PreH17 : ((j + needle_len) <= haystack_len)) (PreH18 : ((0 : Int) < suffix)) (PreH19 : ((0 : Int) <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : (suffix <= i)) (PreH22 : (i <= (needle_len - 1))) (PreH23 : ((0 : Int) <= (i + j))) (PreH24 : ((i + j) < hn)) (PreH25 : ((0 : Int) < period)) (PreH26 : (period <= needle_len)) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (period) ((j + ((i - suffix) + 1)))) X) ”
  &&  emp
)

noncomputable def two_way_long_needle_entail_wit_30_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : ((needle_len - 1) > i)) (PreH2 : ((Znth i needle0 (0 : Int)) ≠ (Znth (i + j) hay0 (0 : Int)))) (PreH3 : (i < (needle_len - 1))) (PreH4 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= hn)) (PreH7 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_right  (hay0) (needle0) (suffix) (period) (j) (i)) X)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH10 : (haystack > (0 : Int))) (PreH11 : (needle > (0 : Int))) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= hn)) (PreH14 : (hn <= INT_MAX)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (hn - needle_len))) (PreH17 : ((j + needle_len) <= haystack_len)) (PreH18 : ((0 : Int) < suffix)) (PreH19 : ((0 : Int) <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : (suffix <= i)) (PreH22 : (i <= (needle_len - 1))) (PreH23 : ((0 : Int) <= (i + j))) (PreH24 : ((i + j) < hn)) (PreH25 : ((0 : Int) < period)) (PreH26 : (period <= needle_len)) ,
  ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (period) ((j + ((i - suffix) + 1)))) X)

noncomputable def two_way_long_needle_entail_wit_30_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (j : Int) (period : Int) (suffix : Int) (shift : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (period) (j)) X)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_rel_lib.valid_skip  hay0 needle0 j shift)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH7 : (haystack > (0 : Int))) (PreH8 : (needle > (0 : Int))) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= hn)) (PreH11 : (hn <= INT_MAX)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= (hn - needle_len))) (PreH14 : ((j + needle_len) <= haystack_len)) (PreH15 : ((0 : Int) < shift)) (PreH16 : (shift <= needle_len)) (PreH17 : ((0 : Int) < suffix)) (PreH18 : ((0 : Int) <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : ((0 : Int) < period)) (PreH21 : (period <= needle_len)) ,
  ((( &( "shift" ) )) # Int |-> (shift))
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  EX table_2 : (List Int),
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (period) ((j + shift))) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table_2) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ ((0 : Int) <= (j + shift)) ” &&
  “ ((j + shift) <= hn) ” &&
  “ ((j + shift) <= haystack_len) ” &&
  “ ((0 : Int) < suffix) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (suffix < needle_len) ” &&
  “ ((0 : Int) < period) ” &&
  “ (period <= needle_len) ”
  &&  ((( &( "shift" ) )) # Int |->_)
  ** (intArray.full ( &( "shift_table" ) ) 256 table_2)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
) ∨
(
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (j : Int) (period : Int) (suffix : Int) (shift : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (period) (j)) X)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_rel_lib.valid_skip  hay0 needle0 j shift)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH7 : (haystack > (0 : Int))) (PreH8 : (needle > (0 : Int))) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= hn)) (PreH11 : (hn <= INT_MAX)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= (hn - needle_len))) (PreH14 : ((j + needle_len) <= haystack_len)) (PreH15 : ((0 : Int) < shift)) (PreH16 : (shift <= needle_len)) (PreH17 : ((0 : Int) < suffix)) (PreH18 : ((0 : Int) <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : ((0 : Int) < period)) (PreH21 : (period <= needle_len)) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (period) ((j + shift))) X) ”
  &&  emp
)

noncomputable def two_way_long_needle_entail_wit_30_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (j : Int) (period : Int) (suffix : Int) (shift : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (period) (j)) X)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_rel_lib.valid_skip  hay0 needle0 j shift)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH7 : (haystack > (0 : Int))) (PreH8 : (needle > (0 : Int))) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= hn)) (PreH11 : (hn <= INT_MAX)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= (hn - needle_len))) (PreH14 : ((j + needle_len) <= haystack_len)) (PreH15 : ((0 : Int) < shift)) (PreH16 : (shift <= needle_len)) (PreH17 : ((0 : Int) < suffix)) (PreH18 : ((0 : Int) <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : ((0 : Int) < period)) (PreH21 : (period <= needle_len)) ,
  ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (period) ((j + shift))) X)

noncomputable def two_way_long_needle_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (memory : Int) (j : Int) (suffix : Int) (retval : Int) (next : Int) ,
forall (PreH1 : (haystack_len <= next)) (PreH2 : (next <= hn)) (PreH3 : (retval = (0 : Int))) (PreH4 : (next = hn)) (PreH5 : (hn < (j + needle_len))) (PreH6 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= hn)) (PreH9 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH12 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH13 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH14 : (haystack > (0 : Int))) (PreH15 : (needle > (0 : Int))) (PreH16 : (32 < needle_len)) (PreH17 : (needle_len <= hn)) (PreH18 : (hn <= INT_MAX)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= hn)) (PreH21 : (j <= haystack_len)) (PreH22 : ((0 : Int) < mp)) (PreH23 : (mp <= needle_len)) (PreH24 : ((0 : Int) <= suffix)) (PreH25 : (suffix < needle_len)) (PreH26 : ((0 : Int) <= memory)) (PreH27 : (memory < needle_len)) (PreH28 : (retval = (0 : Int))) ,
  (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
  ** (ucharArray.full needle needle_len needle0)
|--
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@MonadLib.MonadErr.ret Unit (Option Int)) (( SimpleC.stdlib.glibc.two_way_rel_lib.uchar_ptr_option_repr  (haystack) ((0 : Int)) (sizeof(UCHAR))))) X) ”
  &&  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
) ∨
(
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (memory : Int) (j : Int) (suffix : Int) (retval : Int) (next : Int) ,
forall (PreH1 : (haystack_len <= next)) (PreH2 : (next <= hn)) (PreH3 : (retval = (0 : Int))) (PreH4 : (next = hn)) (PreH5 : (hn < (j + needle_len))) (PreH6 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= hn)) (PreH9 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH12 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH13 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH14 : (haystack > (0 : Int))) (PreH15 : (needle > (0 : Int))) (PreH16 : (32 < needle_len)) (PreH17 : (needle_len <= hn)) (PreH18 : (hn <= INT_MAX)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= hn)) (PreH21 : (j <= haystack_len)) (PreH22 : ((0 : Int) < mp)) (PreH23 : (mp <= needle_len)) (PreH24 : ((0 : Int) <= suffix)) (PreH25 : (suffix < needle_len)) (PreH26 : ((0 : Int) <= memory)) (PreH27 : (memory < needle_len)) (PreH28 : (retval = (0 : Int))) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@MonadLib.MonadErr.ret Unit (Option Int)) (( SimpleC.stdlib.glibc.two_way_rel_lib.uchar_ptr_option_repr  (haystack) ((0 : Int)) (sizeof(UCHAR))))) X) ”
  &&  emp
)

noncomputable def two_way_long_needle_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (memory : Int) (j : Int) (suffix : Int) (retval : Int) (next : Int) ,
forall (PreH1 : (haystack_len <= next)) (PreH2 : (next <= hn)) (PreH3 : (retval = (0 : Int))) (PreH4 : (next = hn)) (PreH5 : (hn < (j + needle_len))) (PreH6 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= hn)) (PreH9 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH12 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH13 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH14 : (haystack > (0 : Int))) (PreH15 : (needle > (0 : Int))) (PreH16 : (32 < needle_len)) (PreH17 : (needle_len <= hn)) (PreH18 : (hn <= INT_MAX)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= hn)) (PreH21 : (j <= haystack_len)) (PreH22 : ((0 : Int) < mp)) (PreH23 : (mp <= needle_len)) (PreH24 : ((0 : Int) <= suffix)) (PreH25 : (suffix < needle_len)) (PreH26 : ((0 : Int) <= memory)) (PreH27 : (memory < needle_len)) (PreH28 : (retval = (0 : Int))) ,
  ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@MonadLib.MonadErr.ret Unit (Option Int)) (( SimpleC.stdlib.glibc.two_way_rel_lib.uchar_ptr_option_repr  (haystack) ((0 : Int)) (sizeof(UCHAR))))) X)

noncomputable def two_way_long_needle_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (j : Int) (period : Int) (suffix : Int) (retval : Int) (next : Int) ,
forall (PreH1 : (haystack_len <= next)) (PreH2 : (next <= hn)) (PreH3 : (retval = (0 : Int))) (PreH4 : (next = hn)) (PreH5 : (hn < (j + needle_len))) (PreH6 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= hn)) (PreH9 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (period) (j)) X)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH11 : (haystack > (0 : Int))) (PreH12 : (needle > (0 : Int))) (PreH13 : (32 < needle_len)) (PreH14 : (needle_len <= hn)) (PreH15 : (hn <= INT_MAX)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= hn)) (PreH18 : (j <= haystack_len)) (PreH19 : ((0 : Int) < suffix)) (PreH20 : ((0 : Int) <= suffix)) (PreH21 : (suffix < needle_len)) (PreH22 : ((0 : Int) < period)) (PreH23 : (period <= needle_len)) (PreH24 : (retval = (0 : Int))) ,
  (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
  ** (ucharArray.full needle needle_len needle0)
|--
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@MonadLib.MonadErr.ret Unit (Option Int)) (( SimpleC.stdlib.glibc.two_way_rel_lib.uchar_ptr_option_repr  (haystack) ((0 : Int)) (sizeof(UCHAR))))) X) ”
  &&  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
) ∨
(
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (j : Int) (period : Int) (suffix : Int) (retval : Int) (next : Int) ,
forall (PreH1 : (haystack_len <= next)) (PreH2 : (next <= hn)) (PreH3 : (retval = (0 : Int))) (PreH4 : (next = hn)) (PreH5 : (hn < (j + needle_len))) (PreH6 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= hn)) (PreH9 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (period) (j)) X)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH11 : (haystack > (0 : Int))) (PreH12 : (needle > (0 : Int))) (PreH13 : (32 < needle_len)) (PreH14 : (needle_len <= hn)) (PreH15 : (hn <= INT_MAX)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= hn)) (PreH18 : (j <= haystack_len)) (PreH19 : ((0 : Int) < suffix)) (PreH20 : ((0 : Int) <= suffix)) (PreH21 : (suffix < needle_len)) (PreH22 : ((0 : Int) < period)) (PreH23 : (period <= needle_len)) (PreH24 : (retval = (0 : Int))) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@MonadLib.MonadErr.ret Unit (Option Int)) (( SimpleC.stdlib.glibc.two_way_rel_lib.uchar_ptr_option_repr  (haystack) ((0 : Int)) (sizeof(UCHAR))))) X) ”
  &&  emp
)

noncomputable def two_way_long_needle_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (j : Int) (period : Int) (suffix : Int) (retval : Int) (next : Int) ,
forall (PreH1 : (haystack_len <= next)) (PreH2 : (next <= hn)) (PreH3 : (retval = (0 : Int))) (PreH4 : (next = hn)) (PreH5 : (hn < (j + needle_len))) (PreH6 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= hn)) (PreH9 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (period) (j)) X)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH11 : (haystack > (0 : Int))) (PreH12 : (needle > (0 : Int))) (PreH13 : (32 < needle_len)) (PreH14 : (needle_len <= hn)) (PreH15 : (hn <= INT_MAX)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= hn)) (PreH18 : (j <= haystack_len)) (PreH19 : ((0 : Int) < suffix)) (PreH20 : ((0 : Int) <= suffix)) (PreH21 : (suffix < needle_len)) (PreH22 : ((0 : Int) < period)) (PreH23 : (period <= needle_len)) (PreH24 : (retval = (0 : Int))) ,
  ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@MonadLib.MonadErr.ret Unit (Option Int)) (( SimpleC.stdlib.glibc.two_way_rel_lib.uchar_ptr_option_repr  (haystack) ((0 : Int)) (sizeof(UCHAR))))) X)

noncomputable def two_way_long_needle_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : (i = (-1))) (PreH2 : (i = (-1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_left  (hay0) (needle0) (suffix) (period) (j) ((0 : Int)) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH8 : (haystack > (0 : Int))) (PreH9 : (needle > (0 : Int))) (PreH10 : (32 < needle_len)) (PreH11 : (needle_len <= hn)) (PreH12 : (hn <= INT_MAX)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= (hn - needle_len))) (PreH15 : ((j + needle_len) <= haystack_len)) (PreH16 : ((0 : Int) < suffix)) (PreH17 : ((0 : Int) <= suffix)) (PreH18 : (suffix < needle_len)) (PreH19 : ((0 : Int) <= (i + 1))) (PreH20 : ((i + 1) <= suffix)) (PreH21 : ((0 : Int) <= ((i + 1) + j))) (PreH22 : (((i + 1) + j) <= hn)) (PreH23 : ((0 : Int) < period)) (PreH24 : (period <= needle_len)) ,
  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@MonadLib.MonadErr.ret Unit (Option Int)) (( SimpleC.stdlib.glibc.two_way_rel_lib.uchar_ptr_option_repr  (haystack) ((haystack + (j * sizeof(UCHAR)))) (sizeof(UCHAR))))) X) ”
  &&  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
) ∨
(
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : (i = (-1))) (PreH2 : (i = (-1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_left  (hay0) (needle0) (suffix) (period) (j) ((0 : Int)) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH8 : (haystack > (0 : Int))) (PreH9 : (needle > (0 : Int))) (PreH10 : (32 < needle_len)) (PreH11 : (needle_len <= hn)) (PreH12 : (hn <= INT_MAX)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= (hn - needle_len))) (PreH15 : ((j + needle_len) <= haystack_len)) (PreH16 : ((0 : Int) < suffix)) (PreH17 : ((0 : Int) <= suffix)) (PreH18 : (suffix < needle_len)) (PreH19 : ((0 : Int) <= (i + 1))) (PreH20 : ((i + 1) <= suffix)) (PreH21 : ((0 : Int) <= ((i + 1) + j))) (PreH22 : (((i + 1) + j) <= hn)) (PreH23 : ((0 : Int) < period)) (PreH24 : (period <= needle_len)) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@MonadLib.MonadErr.ret Unit (Option Int)) (( SimpleC.stdlib.glibc.two_way_rel_lib.uchar_ptr_option_repr  (haystack) ((haystack + (j * sizeof(UCHAR)))) (sizeof(UCHAR))))) X) ”
  &&  emp
)

noncomputable def two_way_long_needle_return_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : (i = (-1))) (PreH2 : (i = (-1))) (PreH3 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= hn)) (PreH6 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_left  (hay0) (needle0) (suffix) (period) (j) ((0 : Int)) (i)) X)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH8 : (haystack > (0 : Int))) (PreH9 : (needle > (0 : Int))) (PreH10 : (32 < needle_len)) (PreH11 : (needle_len <= hn)) (PreH12 : (hn <= INT_MAX)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= (hn - needle_len))) (PreH15 : ((j + needle_len) <= haystack_len)) (PreH16 : ((0 : Int) < suffix)) (PreH17 : ((0 : Int) <= suffix)) (PreH18 : (suffix < needle_len)) (PreH19 : ((0 : Int) <= (i + 1))) (PreH20 : ((i + 1) <= suffix)) (PreH21 : ((0 : Int) <= ((i + 1) + j))) (PreH22 : (((i + 1) + j) <= hn)) (PreH23 : ((0 : Int) < period)) (PreH24 : (period <= needle_len)) ,
  ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@MonadLib.MonadErr.ret Unit (Option Int)) (( SimpleC.stdlib.glibc.two_way_rel_lib.uchar_ptr_option_repr  (haystack) ((haystack + (j * sizeof(UCHAR)))) (sizeof(UCHAR))))) X)

noncomputable def two_way_long_needle_return_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_left  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j (i + 1) needle_len)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH10 : (haystack > (0 : Int))) (PreH11 : (needle > (0 : Int))) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= hn)) (PreH14 : (hn <= INT_MAX)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (hn - needle_len))) (PreH17 : ((j + needle_len) <= haystack_len)) (PreH18 : ((0 : Int) < mp)) (PreH19 : (mp <= needle_len)) (PreH20 : ((0 : Int) <= suffix)) (PreH21 : (suffix < needle_len)) (PreH22 : ((0 : Int) <= memory)) (PreH23 : (memory < needle_len)) (PreH24 : ((0 : Int) <= (i + 1))) (PreH25 : ((i + 1) <= suffix)) (PreH26 : ((i + 1) < (memory + 1))) ,
  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@MonadLib.MonadErr.ret Unit (Option Int)) (( SimpleC.stdlib.glibc.two_way_rel_lib.uchar_ptr_option_repr  (haystack) ((haystack + (j * sizeof(UCHAR)))) (sizeof(UCHAR))))) X) ”
  &&  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
) ∨
(
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_left  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j (i + 1) needle_len)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH10 : (haystack > (0 : Int))) (PreH11 : (needle > (0 : Int))) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= hn)) (PreH14 : (hn <= INT_MAX)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (hn - needle_len))) (PreH17 : ((j + needle_len) <= haystack_len)) (PreH18 : ((0 : Int) < mp)) (PreH19 : (mp <= needle_len)) (PreH20 : ((0 : Int) <= suffix)) (PreH21 : (suffix < needle_len)) (PreH22 : ((0 : Int) <= memory)) (PreH23 : (memory < needle_len)) (PreH24 : ((0 : Int) <= (i + 1))) (PreH25 : ((i + 1) <= suffix)) (PreH26 : ((i + 1) < (memory + 1))) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@MonadLib.MonadErr.ret Unit (Option Int)) (( SimpleC.stdlib.glibc.two_way_rel_lib.uchar_ptr_option_repr  (haystack) ((haystack + (j * sizeof(UCHAR)))) (sizeof(UCHAR))))) X) ”
  &&  emp
)

noncomputable def two_way_long_needle_return_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_left  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j (i + 1) needle_len)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH10 : (haystack > (0 : Int))) (PreH11 : (needle > (0 : Int))) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= hn)) (PreH14 : (hn <= INT_MAX)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (hn - needle_len))) (PreH17 : ((j + needle_len) <= haystack_len)) (PreH18 : ((0 : Int) < mp)) (PreH19 : (mp <= needle_len)) (PreH20 : ((0 : Int) <= suffix)) (PreH21 : (suffix < needle_len)) (PreH22 : ((0 : Int) <= memory)) (PreH23 : (memory < needle_len)) (PreH24 : ((0 : Int) <= (i + 1))) (PreH25 : ((i + 1) <= suffix)) (PreH26 : ((i + 1) < (memory + 1))) ,
  ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@MonadLib.MonadErr.ret Unit (Option Int)) (( SimpleC.stdlib.glibc.two_way_rel_lib.uchar_ptr_option_repr  (haystack) ((haystack + (j * sizeof(UCHAR)))) (sizeof(UCHAR))))) X)

noncomputable def two_way_long_needle_partial_solve_wit_1_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (nn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (haystack_len : Int) (needle : Int) (needle_len : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : (needle_len = nn)) (PreH5 : (32 < needle_len)) (PreH6 : (needle_len <= hn)) (PreH7 : (hn <= INT_MAX)) (PreH8 : (haystack > (0 : Int))) (PreH9 : (needle > (0 : Int))) (PreH10 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_prog  (hay0) (needle0)) X)) ,
  (intArray.undef_full ( &( "shift_table" ) ) 256)
  ** ((( &( "suffix" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.program  Unit) _ (Int × Int) (Option Int)) (( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_prog  (needle0))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0)))) X) ”
) ∨
(
forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (nn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (haystack_len : Int) (needle : Int) (needle_len : Int) ,
forall (PreH1 : (haystack_len <= 18446744073709551615)) (PreH2 : (haystack_len >= (0 : Int))) (PreH3 : (needle_len <= INT_MAX)) (PreH4 : (needle_len >= INT_MIN)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH6 : (needle_len <= haystack_len)) (PreH7 : (haystack_len <= hn)) (PreH8 : (needle_len = nn)) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= hn)) (PreH11 : (hn <= INT_MAX)) (PreH12 : (haystack > (0 : Int))) (PreH13 : (needle > (0 : Int))) (PreH14 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_prog  (hay0) (needle0)) X)) ,
  (intArray.undef_full ( &( "shift_table" ) ) 256)
  ** ((( &( "suffix" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.program  Unit) _ (Int × Int) (Option Int)) (( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_prog  (needle0))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0)))) X) ”
)

noncomputable def two_way_long_needle_partial_solve_wit_1_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (nn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (haystack_len : Int) (needle : Int) (needle_len : Int) ,
forall (PreH1 : (haystack_len <= 18446744073709551615)) (PreH2 : (haystack_len >= (0 : Int))) (PreH3 : (needle_len <= INT_MAX)) (PreH4 : (needle_len >= INT_MIN)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH6 : (needle_len <= haystack_len)) (PreH7 : (haystack_len <= hn)) (PreH8 : (needle_len = nn)) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= hn)) (PreH11 : (hn <= INT_MAX)) (PreH12 : (haystack > (0 : Int))) (PreH13 : (needle > (0 : Int))) (PreH14 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_prog  (hay0) (needle0)) X)) ,
  (intArray.undef_full ( &( "shift_table" ) ) 256)
  ** ((( &( "suffix" ) )) # Int |->_)
  ** ((( &( "period" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "haystack" ) )) # Ptr |-> (haystack))
  ** ((( &( "haystack_len" ) )) # UInt64 |-> (haystack_len))
  ** ((( &( "needle" ) )) # Ptr |-> (needle))
  ** ((( &( "needle_len" ) )) # Int |-> (needle_len))
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.program  Unit) _ (Int × Int) (Option Int)) (( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_prog  (needle0))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0)))) X) ”

noncomputable def two_way_long_needle_partial_solve_wit_1_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (nn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (haystack_len : Int) (needle : Int) (needle_len : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : (needle_len = nn)) (PreH5 : (32 < needle_len)) (PreH6 : (needle_len <= hn)) (PreH7 : (hn <= INT_MAX)) (PreH8 : (haystack > (0 : Int))) (PreH9 : (needle > (0 : Int))) (PreH10 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_prog  (hay0) (needle0)) X)) ,
  (intArray.undef_full ( &( "shift_table" ) ) 256)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.program  Unit) _ (Int × Int) (Option Int)) (( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_prog  (needle0))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0)))) X) ” &&
  “ (needle_len = needle_len) ” &&
  “ ((0 : Int) < needle_len) ” &&
  “ (needle_len <= INT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ (needle_len = nn) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_prog  (hay0) (needle0)) X) ”
  &&  (ucharArray.full needle needle_len needle0)
  ** (intArray.undef_full ( &( "shift_table" ) ) 256)
  ** (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)

noncomputable def two_way_long_needle_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  two_way_long_needle_partial_solve_wit_1_pure (programVariables := programVariables) -> two_way_long_needle_partial_solve_wit_1_aux (programVariables := programVariables)

noncomputable def two_way_long_needle_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (haystack_len : Int) (suffix : Int) (i : Int) ,
forall (PreH1 : (i < (Z.shiftl 1 8))) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH3 : (needle_len <= haystack_len)) (PreH4 : (haystack_len <= hn)) (PreH5 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH7 : (32 < needle_len)) (PreH8 : (needle_len <= hn)) (PreH9 : (hn <= INT_MAX)) (PreH10 : (haystack > (0 : Int))) (PreH11 : (needle > (0 : Int))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= 256)) (PreH14 : ((0 : Int) < mp)) (PreH15 : (mp <= needle_len)) (PreH16 : ((0 : Int) <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : ((mp + suffix) <= needle_len)) ,
  (intArray.seg ( &( "shift_table" ) ) (0 : Int) i ((@repeat_Z Int) (needle_len) (i)))
  ** (intArray.undef_seg ( &( "shift_table" ) ) i 256)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (i < (Z.shiftl 1 8)) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp))) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= 256) ” &&
  “ ((0 : Int) < mp) ” &&
  “ (mp <= needle_len) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (suffix < needle_len) ” &&
  “ ((mp + suffix) <= needle_len) ”
  &&  (((( &( "shift_table" ) ) + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "shift_table" ) ) (i + 1) 256)
  ** (intArray.seg ( &( "shift_table" ) ) (0 : Int) i ((@repeat_Z Int) (needle_len) (i)))
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)

noncomputable def two_way_long_needle_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (suffix : Int) (i : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_build_prefix  needle0 i table)) (PreH7 : (32 < needle_len)) (PreH8 : (needle_len <= hn)) (PreH9 : (hn <= INT_MAX)) (PreH10 : (haystack > (0 : Int))) (PreH11 : (needle > (0 : Int))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < needle_len)) (PreH14 : ((0 : Int) <= ((@Znth Int) (i) (needle0) ((0 : Int))))) (PreH15 : (((@Znth Int) (i) (needle0) ((0 : Int))) < 256)) (PreH16 : ((0 : Int) < mp)) (PreH17 : (mp <= needle_len)) (PreH18 : ((0 : Int) <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : ((mp + suffix) <= needle_len)) ,
  (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.missing_i needle i (0 : Int) needle_len needle0)
  ** (((needle + (i * sizeof(UCHAR)))) # UChar |-> (((@Znth Int) (i) (needle0) ((0 : Int)))))
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp))) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_build_prefix  needle0 i table) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < needle_len) ” &&
  “ ((0 : Int) <= ((@Znth Int) (i) (needle0) ((0 : Int)))) ” &&
  “ (((@Znth Int) (i) (needle0) ((0 : Int))) < 256) ” &&
  “ ((0 : Int) < mp) ” &&
  “ (mp <= needle_len) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (suffix < needle_len) ” &&
  “ ((mp + suffix) <= needle_len) ”
  &&  (((( &( "shift_table" ) ) + (((@Znth Int) (i) (needle0) ((0 : Int))) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "shift_table" ) ) ((@Znth Int) (i) (needle0) ((0 : Int))) (0 : Int) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.missing_i needle i (0 : Int) needle_len needle0)
  ** (((needle + (i * sizeof(UCHAR)))) # UChar |-> (((@Znth Int) (i) (needle0) ((0 : Int)))))
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)

noncomputable def two_way_long_needle_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (suffix : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH7 : (32 < needle_len)) (PreH8 : (needle_len <= hn)) (PreH9 : (hn <= INT_MAX)) (PreH10 : (haystack > (0 : Int))) (PreH11 : (needle > (0 : Int))) (PreH12 : ((0 : Int) < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : ((0 : Int) <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : ((mp + suffix) <= needle_len)) ,
  (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (needle = (needle + ((0 : Int) * sizeof(UCHAR)))) ” &&
  “ ((needle + (mp * sizeof(UCHAR))) = (needle + (mp * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= mp) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (((0 : Int) + suffix) <= needle_len) ” &&
  “ ((mp + suffix) <= needle_len) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (Option Int))) (( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_after_factorization  (hay0) (needle0))) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp))) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ ((0 : Int) < mp) ” &&
  “ (mp <= needle_len) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (suffix < needle_len) ” &&
  “ ((mp + suffix) <= needle_len) ”
  &&  (ucharArray.full needle needle_len needle0)
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)

noncomputable def two_way_long_needle_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH9 : (haystack > (0 : Int))) (PreH10 : (needle > (0 : Int))) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= hn)) (PreH13 : (hn <= INT_MAX)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= hn)) (PreH16 : (j <= haystack_len)) (PreH17 : ((0 : Int) < mp)) (PreH18 : (mp <= needle_len)) (PreH19 : ((0 : Int) <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : ((0 : Int) <= memory)) (PreH22 : (memory < needle_len)) ,
  (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ((0 : Int) <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= haystack_len) ” &&
  “ ((0 : Int) < needle_len) ” &&
  “ (needle_len <= INT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp))) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= hn) ” &&
  “ (j <= haystack_len) ” &&
  “ ((0 : Int) < mp) ” &&
  “ (mp <= needle_len) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (suffix < needle_len) ” &&
  “ ((0 : Int) <= memory) ” &&
  “ (memory < needle_len) ”
  &&  (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full needle needle_len needle0)

noncomputable def two_way_long_needle_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH9 : (haystack > (0 : Int))) (PreH10 : (needle > (0 : Int))) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= hn)) (PreH13 : (hn <= INT_MAX)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= (hn - needle_len))) (PreH16 : ((j + needle_len) <= haystack_len)) (PreH17 : ((0 : Int) <= ((j + needle_len) - 1))) (PreH18 : (((j + needle_len) - 1) < hn)) (PreH19 : ((0 : Int) <= ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))))) (PreH20 : (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) < 256)) (PreH21 : ((0 : Int) < mp)) (PreH22 : (mp <= needle_len)) (PreH23 : ((0 : Int) <= suffix)) (PreH24 : (suffix < needle_len)) (PreH25 : ((0 : Int) <= memory)) (PreH26 : (memory < needle_len)) ,
  (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.missing_i haystack ((j + needle_len) - 1) (0 : Int) hn hay0)
  ** (((haystack + (((j + needle_len) - 1) * sizeof(UCHAR)))) # UChar |-> (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int)))))
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from  (hay0) (needle0) (suffix) (mp) (j) (memory)) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp))) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (hn - needle_len)) ” &&
  “ ((j + needle_len) <= haystack_len) ” &&
  “ ((0 : Int) <= ((j + needle_len) - 1)) ” &&
  “ (((j + needle_len) - 1) < hn) ” &&
  “ ((0 : Int) <= ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int)))) ” &&
  “ (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) < 256) ” &&
  “ ((0 : Int) < mp) ” &&
  “ (mp <= needle_len) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (suffix < needle_len) ” &&
  “ ((0 : Int) <= memory) ” &&
  “ (memory < needle_len) ”
  &&  (((( &( "shift_table" ) ) + (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) * sizeof(INT)))) # Int |-> ((Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int))))
  ** (intArray.missing_i ( &( "shift_table" ) ) ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) (0 : Int) 256 table)
  ** (ucharArray.missing_i haystack ((j + needle_len) - 1) (0 : Int) hn hay0)
  ** (((haystack + (((j + needle_len) - 1) * sizeof(UCHAR)))) # UChar |-> (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int)))))
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)

noncomputable def two_way_long_needle_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : (i < (needle_len - 1))) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH3 : (needle_len <= haystack_len)) (PreH4 : (haystack_len <= hn)) (PreH5 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_right  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j suffix i)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH12 : (haystack > (0 : Int))) (PreH13 : (needle > (0 : Int))) (PreH14 : (32 < needle_len)) (PreH15 : (needle_len <= hn)) (PreH16 : (hn <= INT_MAX)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= (hn - needle_len))) (PreH19 : ((j + needle_len) <= haystack_len)) (PreH20 : ((0 : Int) < mp)) (PreH21 : (mp <= needle_len)) (PreH22 : ((0 : Int) <= suffix)) (PreH23 : (suffix < needle_len)) (PreH24 : ((0 : Int) <= memory)) (PreH25 : (memory < needle_len)) (PreH26 : (suffix <= i)) (PreH27 : (memory <= i)) (PreH28 : (i <= (needle_len - 1))) ,
  (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (i < (needle_len - 1)) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_right  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp))) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j suffix i) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1)) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (hn - needle_len)) ” &&
  “ ((j + needle_len) <= haystack_len) ” &&
  “ ((0 : Int) < mp) ” &&
  “ (mp <= needle_len) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (suffix < needle_len) ” &&
  “ ((0 : Int) <= memory) ” &&
  “ (memory < needle_len) ” &&
  “ (suffix <= i) ” &&
  “ (memory <= i) ” &&
  “ (i <= (needle_len - 1)) ”
  &&  (((needle + (i * sizeof(UCHAR)))) # UChar |-> ((Znth i needle0 (0 : Int))))
  ** (ucharArray.missing_i needle i (0 : Int) needle_len needle0)
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)

noncomputable def two_way_long_needle_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : (i < (needle_len - 1))) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH3 : (needle_len <= haystack_len)) (PreH4 : (haystack_len <= hn)) (PreH5 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_right  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j suffix i)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH11 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH12 : (haystack > (0 : Int))) (PreH13 : (needle > (0 : Int))) (PreH14 : (32 < needle_len)) (PreH15 : (needle_len <= hn)) (PreH16 : (hn <= INT_MAX)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= (hn - needle_len))) (PreH19 : ((j + needle_len) <= haystack_len)) (PreH20 : ((0 : Int) < mp)) (PreH21 : (mp <= needle_len)) (PreH22 : ((0 : Int) <= suffix)) (PreH23 : (suffix < needle_len)) (PreH24 : ((0 : Int) <= memory)) (PreH25 : (memory < needle_len)) (PreH26 : (suffix <= i)) (PreH27 : (memory <= i)) (PreH28 : (i <= (needle_len - 1))) ,
  (ucharArray.full needle needle_len needle0)
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (i < (needle_len - 1)) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_right  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp))) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j suffix i) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1)) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (hn - needle_len)) ” &&
  “ ((j + needle_len) <= haystack_len) ” &&
  “ ((0 : Int) < mp) ” &&
  “ (mp <= needle_len) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (suffix < needle_len) ” &&
  “ ((0 : Int) <= memory) ” &&
  “ (memory < needle_len) ” &&
  “ (suffix <= i) ” &&
  “ (memory <= i) ” &&
  “ (i <= (needle_len - 1)) ”
  &&  (((haystack + ((i + j) * sizeof(UCHAR)))) # UChar |-> ((Znth (i + j) hay0 (0 : Int))))
  ** (ucharArray.missing_i haystack (i + j) (0 : Int) hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)

noncomputable def two_way_long_needle_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : (memory < (i + 1))) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH3 : (needle_len <= haystack_len)) (PreH4 : (haystack_len <= hn)) (PreH5 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_left  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j (i + 1) needle_len)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH11 : (haystack > (0 : Int))) (PreH12 : (needle > (0 : Int))) (PreH13 : (32 < needle_len)) (PreH14 : (needle_len <= hn)) (PreH15 : (hn <= INT_MAX)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= (hn - needle_len))) (PreH18 : ((j + needle_len) <= haystack_len)) (PreH19 : ((0 : Int) < mp)) (PreH20 : (mp <= needle_len)) (PreH21 : ((0 : Int) <= suffix)) (PreH22 : (suffix < needle_len)) (PreH23 : ((0 : Int) <= memory)) (PreH24 : (memory < needle_len)) (PreH25 : ((0 : Int) <= (i + 1))) (PreH26 : ((i + 1) <= suffix)) ,
  (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (memory < (i + 1)) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_left  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp))) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j (i + 1) needle_len) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (hn - needle_len)) ” &&
  “ ((j + needle_len) <= haystack_len) ” &&
  “ ((0 : Int) < mp) ” &&
  “ (mp <= needle_len) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (suffix < needle_len) ” &&
  “ ((0 : Int) <= memory) ” &&
  “ (memory < needle_len) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= suffix) ”
  &&  (((needle + (i * sizeof(UCHAR)))) # UChar |-> ((Znth i needle0 (0 : Int))))
  ** (ucharArray.missing_i needle i (0 : Int) needle_len needle0)
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)

noncomputable def two_way_long_needle_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (mp : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (memory : Int) (j : Int) (suffix : Int) ,
forall (PreH1 : (memory < (i + 1))) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH3 : (needle_len <= haystack_len)) (PreH4 : (haystack_len <= hn)) (PreH5 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_left  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp)))) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp)) (PreH8 : ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j (i + 1) needle_len)) (PreH10 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH11 : (haystack > (0 : Int))) (PreH12 : (needle > (0 : Int))) (PreH13 : (32 < needle_len)) (PreH14 : (needle_len <= hn)) (PreH15 : (hn <= INT_MAX)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= (hn - needle_len))) (PreH18 : ((j + needle_len) <= haystack_len)) (PreH19 : ((0 : Int) < mp)) (PreH20 : (mp <= needle_len)) (PreH21 : ((0 : Int) <= suffix)) (PreH22 : (suffix < needle_len)) (PreH23 : ((0 : Int) <= memory)) (PreH24 : (memory < needle_len)) (PreH25 : ((0 : Int) <= (i + 1))) (PreH26 : ((i + 1) <= suffix)) ,
  (ucharArray.full needle needle_len needle0)
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (memory < (i + 1)) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_periodic_from_left  (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (suffix) (mp))) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.repetitive_split  needle0 suffix mp) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.periodic_memory_match  hay0 needle0 j mp memory) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.matched_range  hay0 needle0 j (i + 1) needle_len) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (hn - needle_len)) ” &&
  “ ((j + needle_len) <= haystack_len) ” &&
  “ ((0 : Int) < mp) ” &&
  “ (mp <= needle_len) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (suffix < needle_len) ” &&
  “ ((0 : Int) <= memory) ” &&
  “ (memory < needle_len) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= suffix) ”
  &&  (((haystack + ((i + j) * sizeof(UCHAR)))) # UChar |-> ((Znth (i + j) hay0 (0 : Int))))
  ** (ucharArray.missing_i haystack (i + j) (0 : Int) hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)

noncomputable def two_way_long_needle_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (period) (j)) X)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH6 : (haystack > (0 : Int))) (PreH7 : (needle > (0 : Int))) (PreH8 : (32 < needle_len)) (PreH9 : (needle_len <= hn)) (PreH10 : (hn <= INT_MAX)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= hn)) (PreH13 : (j <= haystack_len)) (PreH14 : ((0 : Int) < suffix)) (PreH15 : ((0 : Int) <= suffix)) (PreH16 : (suffix < needle_len)) (PreH17 : ((0 : Int) < period)) (PreH18 : (period <= needle_len)) ,
  (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ((0 : Int) <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= haystack_len) ” &&
  “ ((0 : Int) < needle_len) ” &&
  “ (needle_len <= INT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (period) (j)) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= hn) ” &&
  “ (j <= haystack_len) ” &&
  “ ((0 : Int) < suffix) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (suffix < needle_len) ” &&
  “ ((0 : Int) < period) ” &&
  “ (period <= needle_len) ”
  &&  (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full needle needle_len needle0)

noncomputable def two_way_long_needle_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH2 : (needle_len <= haystack_len)) (PreH3 : (haystack_len <= hn)) (PreH4 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (period) (j)) X)) (PreH5 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH6 : (haystack > (0 : Int))) (PreH7 : (needle > (0 : Int))) (PreH8 : (32 < needle_len)) (PreH9 : (needle_len <= hn)) (PreH10 : (hn <= INT_MAX)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= (hn - needle_len))) (PreH13 : ((j + needle_len) <= haystack_len)) (PreH14 : ((0 : Int) <= ((j + needle_len) - 1))) (PreH15 : (((j + needle_len) - 1) < hn)) (PreH16 : ((0 : Int) <= ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))))) (PreH17 : (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) < 256)) (PreH18 : ((0 : Int) < suffix)) (PreH19 : ((0 : Int) <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : ((0 : Int) < period)) (PreH22 : (period <= needle_len)) ,
  (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.missing_i haystack ((j + needle_len) - 1) (0 : Int) hn hay0)
  ** (((haystack + (((j + needle_len) - 1) * sizeof(UCHAR)))) # UChar |-> (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int)))))
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from  (hay0) (needle0) (suffix) (period) (j)) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (hn - needle_len)) ” &&
  “ ((j + needle_len) <= haystack_len) ” &&
  “ ((0 : Int) <= ((j + needle_len) - 1)) ” &&
  “ (((j + needle_len) - 1) < hn) ” &&
  “ ((0 : Int) <= ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int)))) ” &&
  “ (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) < 256) ” &&
  “ ((0 : Int) < suffix) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (suffix < needle_len) ” &&
  “ ((0 : Int) < period) ” &&
  “ (period <= needle_len) ”
  &&  (((( &( "shift_table" ) ) + (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) * sizeof(INT)))) # Int |-> ((Znth ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) table (0 : Int))))
  ** (intArray.missing_i ( &( "shift_table" ) ) ((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int))) (0 : Int) 256 table)
  ** (ucharArray.missing_i haystack ((j + needle_len) - 1) (0 : Int) hn hay0)
  ** (((haystack + (((j + needle_len) - 1) * sizeof(UCHAR)))) # UChar |-> (((@Znth Int) (((j + needle_len) - 1)) (hay0) ((0 : Int)))))
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)

noncomputable def two_way_long_needle_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : (i < (needle_len - 1))) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH3 : (needle_len <= haystack_len)) (PreH4 : (haystack_len <= hn)) (PreH5 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_right  (hay0) (needle0) (suffix) (period) (j) (i)) X)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH8 : (haystack > (0 : Int))) (PreH9 : (needle > (0 : Int))) (PreH10 : (32 < needle_len)) (PreH11 : (needle_len <= hn)) (PreH12 : (hn <= INT_MAX)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= (hn - needle_len))) (PreH15 : ((j + needle_len) <= haystack_len)) (PreH16 : ((0 : Int) < suffix)) (PreH17 : ((0 : Int) <= suffix)) (PreH18 : (suffix < needle_len)) (PreH19 : (suffix <= i)) (PreH20 : (i <= (needle_len - 1))) (PreH21 : ((0 : Int) <= (i + j))) (PreH22 : ((i + j) < hn)) (PreH23 : ((0 : Int) < period)) (PreH24 : (period <= needle_len)) ,
  (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (i < (needle_len - 1)) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_right  (hay0) (needle0) (suffix) (period) (j) (i)) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1)) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (hn - needle_len)) ” &&
  “ ((j + needle_len) <= haystack_len) ” &&
  “ ((0 : Int) < suffix) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (suffix < needle_len) ” &&
  “ (suffix <= i) ” &&
  “ (i <= (needle_len - 1)) ” &&
  “ ((0 : Int) <= (i + j)) ” &&
  “ ((i + j) < hn) ” &&
  “ ((0 : Int) < period) ” &&
  “ (period <= needle_len) ”
  &&  (((needle + (i * sizeof(UCHAR)))) # UChar |-> ((Znth i needle0 (0 : Int))))
  ** (ucharArray.missing_i needle i (0 : Int) needle_len needle0)
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)

noncomputable def two_way_long_needle_partial_solve_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : (i < (needle_len - 1))) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH3 : (needle_len <= haystack_len)) (PreH4 : (haystack_len <= hn)) (PreH5 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_right  (hay0) (needle0) (suffix) (period) (j) (i)) X)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1))) (PreH7 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH8 : (haystack > (0 : Int))) (PreH9 : (needle > (0 : Int))) (PreH10 : (32 < needle_len)) (PreH11 : (needle_len <= hn)) (PreH12 : (hn <= INT_MAX)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= (hn - needle_len))) (PreH15 : ((j + needle_len) <= haystack_len)) (PreH16 : ((0 : Int) < suffix)) (PreH17 : ((0 : Int) <= suffix)) (PreH18 : (suffix < needle_len)) (PreH19 : (suffix <= i)) (PreH20 : (i <= (needle_len - 1))) (PreH21 : ((0 : Int) <= (i + j))) (PreH22 : ((i + j) < hn)) (PreH23 : ((0 : Int) < period)) (PreH24 : (period <= needle_len)) ,
  (ucharArray.full needle needle_len needle0)
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (i < (needle_len - 1)) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_right  (hay0) (needle0) (suffix) (period) (j) (i)) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.match_cond  hay0 needle0 j (needle_len - 1)) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (hn - needle_len)) ” &&
  “ ((j + needle_len) <= haystack_len) ” &&
  “ ((0 : Int) < suffix) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (suffix < needle_len) ” &&
  “ (suffix <= i) ” &&
  “ (i <= (needle_len - 1)) ” &&
  “ ((0 : Int) <= (i + j)) ” &&
  “ ((i + j) < hn) ” &&
  “ ((0 : Int) < period) ” &&
  “ (period <= needle_len) ”
  &&  (((haystack + ((i + j) * sizeof(UCHAR)))) # UChar |-> ((Znth (i + j) hay0 (0 : Int))))
  ** (ucharArray.missing_i haystack (i + j) (0 : Int) hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)

noncomputable def two_way_long_needle_partial_solve_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : (i ≠ (-1))) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH3 : (needle_len <= haystack_len)) (PreH4 : (haystack_len <= hn)) (PreH5 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_left  (hay0) (needle0) (suffix) (period) (j) ((0 : Int)) (i)) X)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH7 : (haystack > (0 : Int))) (PreH8 : (needle > (0 : Int))) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= hn)) (PreH11 : (hn <= INT_MAX)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= (hn - needle_len))) (PreH14 : ((j + needle_len) <= haystack_len)) (PreH15 : ((0 : Int) < suffix)) (PreH16 : ((0 : Int) <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : ((0 : Int) <= (i + 1))) (PreH19 : ((i + 1) <= suffix)) (PreH20 : ((0 : Int) <= ((i + 1) + j))) (PreH21 : (((i + 1) + j) <= hn)) (PreH22 : ((0 : Int) < period)) (PreH23 : (period <= needle_len)) ,
  (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (i ≠ (-1)) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_left  (hay0) (needle0) (suffix) (period) (j) ((0 : Int)) (i)) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (hn - needle_len)) ” &&
  “ ((j + needle_len) <= haystack_len) ” &&
  “ ((0 : Int) < suffix) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (suffix < needle_len) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= suffix) ” &&
  “ ((0 : Int) <= ((i + 1) + j)) ” &&
  “ (((i + 1) + j) <= hn) ” &&
  “ ((0 : Int) < period) ” &&
  “ (period <= needle_len) ”
  &&  (((needle + (i * sizeof(UCHAR)))) # UChar |-> ((Znth i needle0 (0 : Int))))
  ** (ucharArray.missing_i needle i (0 : Int) needle_len needle0)
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)

noncomputable def two_way_long_needle_partial_solve_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (X : ((Option Int) -> (Unit -> Prop))) (haystack : Int) (needle : Int) (needle_len : Int) (table : (List Int)) (haystack_len : Int) (i : Int) (j : Int) (period : Int) (suffix : Int) ,
forall (PreH1 : (i ≠ (-1))) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0)) (PreH3 : (needle_len <= haystack_len)) (PreH4 : (haystack_len <= hn)) (PreH5 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_left  (hay0) (needle0) (suffix) (period) (j) ((0 : Int)) (i)) X)) (PreH6 : ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table)) (PreH7 : (haystack > (0 : Int))) (PreH8 : (needle > (0 : Int))) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= hn)) (PreH11 : (hn <= INT_MAX)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= (hn - needle_len))) (PreH14 : ((j + needle_len) <= haystack_len)) (PreH15 : ((0 : Int) < suffix)) (PreH16 : ((0 : Int) <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : ((0 : Int) <= (i + 1))) (PreH19 : ((i + 1) <= suffix)) (PreH20 : ((0 : Int) <= ((i + 1) + j))) (PreH21 : (((i + 1) + j) <= hn)) (PreH22 : ((0 : Int) < period)) (PreH23 : (period <= needle_len)) ,
  (ucharArray.full needle needle_len needle0)
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** (ucharArray.full haystack hn hay0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)
|--
  “ (i ≠ (-1)) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.generic_match_from_left  (hay0) (needle0) (suffix) (period) (j) ((0 : Int)) (i)) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.shift_table_sound  hay0 needle0 table) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (hn - needle_len)) ” &&
  “ ((j + needle_len) <= haystack_len) ” &&
  “ ((0 : Int) < suffix) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (suffix < needle_len) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= suffix) ” &&
  “ ((0 : Int) <= ((i + 1) + j)) ” &&
  “ (((i + 1) + j) <= hn) ” &&
  “ ((0 : Int) < period) ” &&
  “ (period <= needle_len) ”
  &&  (((haystack + ((i + j) * sizeof(UCHAR)))) # UChar |-> ((Znth (i + j) hay0 (0 : Int))))
  ** (ucharArray.missing_i haystack (i + j) (0 : Int) hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** (intArray.full ( &( "shift_table" ) ) 256 table)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)

noncomputable def two_way_long_needle_low_level_spec_entail_high_level_spec [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (hay0 : (List Int)) (needle0 : (List Int)) (hn : Int) (nn : Int) (haystack : Int) (haystack_len : Int) (needle : Int) (needle_len : Int) ,
  (“ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn) ” &&
  “ (needle_len = nn) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn) ” &&
  “ (hn <= INT_MAX) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ”
  &&  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn))
|--
  EX hay0_2 : (List Int),
  EX needle0_2 : (List Int),
  EX hn_2 : Int,
  EX nn_2 : Int,
  EX X : ((Option Int) -> (Unit -> Prop)),
  (“ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  hay0_2) ” &&
  “ (needle_len <= haystack_len) ” &&
  “ (haystack_len <= hn_2) ” &&
  “ (needle_len = nn_2) ” &&
  “ (32 < needle_len) ” &&
  “ (needle_len <= hn_2) ” &&
  “ (hn_2 <= INT_MAX) ” &&
  “ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.two_way_generic_prog  (hay0_2) (needle0_2)) X) ”
  &&  (ucharArray.full haystack hn_2 hay0_2)
  ** (ucharArray.full needle needle_len needle0_2)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn_2))
  **
  (ALL retval : Int,
  (“ (haystack > (0 : Int)) ” &&
  “ (needle > (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@MonadLib.MonadErr.ret Unit (Option Int)) (( SimpleC.stdlib.glibc.two_way_rel_lib.uchar_ptr_option_repr  (haystack) (retval) (sizeof(UCHAR))))) X) ”
  &&  (ucharArray.full haystack hn_2 hay0_2)
  ** (ucharArray.full needle needle_len needle0_2)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn_2))
  -*
  (EX ret_2 : (Option Int),
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.match_post  hay0 needle0 ret_2) ” &&
  “ (( SimpleC.stdlib.glibc.two_way_rel_lib.uchar_ptr_option_repr  (haystack) (retval) (sizeof(UCHAR))) = ret_2) ”
  &&  (ucharArray.full haystack hn hay0)
  ** (ucharArray.full needle needle_len needle0)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  haystack hn)))

noncomputable def critical_factorization_low_level_spec_entail_bind_spec [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (B : Type) (needle0 : (List Int)) (n0 : Int) (X : ((B) -> (Unit -> Prop))) (f : ((Int × Int) -> ( MonadLib.program  Unit (B)))) (needle : Int) (needle_len : Int) (period : Int) ,
  (“ ((@MonadLib.safeExec Unit (B)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.program  Unit) _ (Int × Int) (B)) (( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_prog  (needle0))) (f)) X) ” &&
  “ (needle_len = n0) ” &&
  “ ((0 : Int) < needle_len) ” &&
  “ (needle_len <= INT_MAX) ”
  &&  (ucharArray.full needle needle_len needle0)
  ** ((period) # Int |->_))
|--
  EX needle0_2 : (List Int),
  EX n0_2 : Int,
  EX X_2 : ((Int × Int) -> (Unit -> Prop)),
  (“ ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_prog  (needle0_2)) X_2) ” &&
  “ (needle_len = n0_2) ” &&
  “ ((0 : Int) < needle_len) ” &&
  “ (needle_len <= INT_MAX) ”
  &&  (ucharArray.full needle needle_len needle0_2)
  ** ((period) # Int |->_))
  **
  (ALL retval : Int,
  (EX mp_2 : Int,
  “ ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.MonadErr.ret Unit (Int × Int)) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (retval) (mp_2)))) X_2) ” &&
  “ ((0 : Int) < mp_2) ” &&
  “ (mp_2 <= needle_len) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < needle_len) ” &&
  “ ((mp_2 + retval) <= needle_len) ”
  &&  (ucharArray.full needle needle_len needle0_2)
  ** ((period) # Int |-> (mp_2)))
  -*
  (EX mp : Int,
  “ ((@MonadLib.safeExec Unit (B)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (B))) (f) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (retval) (mp)))) X) ” &&
  “ ((0 : Int) < mp) ” &&
  “ (mp <= needle_len) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < needle_len) ” &&
  “ ((mp + retval) <= needle_len) ”
  &&  (ucharArray.full needle needle_len needle0)
  ** ((period) # Int |-> (mp))))

noncomputable def critical_factorization_low_level_spec_entail_long_needle_bind_spec [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.two_way_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (C : Type) (needle0 : (List Int)) (n0 : Int) (X : ((C) -> (Unit -> Prop))) (f : ((Int × Int) -> ( MonadLib.program  Unit (C)))) (needle : Int) (needle_len : Int) (period : Int) ,
  (“ ((@MonadLib.safeExec Unit (C)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.program  Unit) _ (Int × Int) (C)) (( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_prog  (needle0))) (f)) X) ” &&
  “ (needle_len = n0) ” &&
  “ ((0 : Int) < needle_len) ” &&
  “ (needle_len <= INT_MAX) ”
  &&  (ucharArray.full needle needle_len needle0)
  ** ((period) # Int |->_))
|--
  EX needle0_2 : (List Int),
  EX n0_2 : Int,
  EX X_2 : ((Int × Int) -> (Unit -> Prop)),
  (“ ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_prog  (needle0_2)) X_2) ” &&
  “ (needle_len = n0_2) ” &&
  “ ((0 : Int) < needle_len) ” &&
  “ (needle_len <= INT_MAX) ”
  &&  (ucharArray.full needle needle_len needle0_2)
  ** ((period) # Int |->_))
  **
  (ALL retval : Int,
  (EX mp_2 : Int,
  “ ((@MonadLib.safeExec Unit (Int × Int)) (@MonadLib.ATrue Unit) ((@MonadLib.MonadErr.ret Unit (Int × Int)) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (retval) (mp_2)))) X_2) ” &&
  “ ((0 : Int) < mp_2) ” &&
  “ (mp_2 <= needle_len) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < needle_len) ” &&
  “ ((mp_2 + retval) <= needle_len) ”
  &&  (ucharArray.full needle needle_len needle0_2)
  ** ((period) # Int |-> (mp_2)))
  -*
  (EX mp : Int,
  “ ((@MonadLib.safeExec Unit (C)) (@MonadLib.ATrue Unit) ((@SimpleC.stdlib.glibc.two_way_rel_lib.applyf (Int × Int) ( MonadLib.program  Unit (C))) (f) (((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (retval) (mp)))) X) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_rel_lib.critical_factorization_spec  needle0 ((@SimpleC.stdlib.glibc.two_way_rel_lib.maketuple Int Int) (retval) (mp))) ” &&
  “ ((0 : Int) < mp) ” &&
  “ (mp <= needle_len) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < needle_len) ” &&
  “ ((mp + retval) <= needle_len) ”
  &&  (ucharArray.full needle needle_len needle0)
  ** ((period) # Int |-> (mp))))


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_critical_factorization_safety_wit_1 : critical_factorization_safety_wit_1 (programVariables := programVariables)
  proof_of_critical_factorization_safety_wit_2 : critical_factorization_safety_wit_2 (programVariables := programVariables)
  proof_of_critical_factorization_safety_wit_3 : critical_factorization_safety_wit_3 (programVariables := programVariables)
  proof_of_critical_factorization_safety_wit_4 : critical_factorization_safety_wit_4 (programVariables := programVariables)
  proof_of_critical_factorization_safety_wit_5 : critical_factorization_safety_wit_5 (programVariables := programVariables)
  proof_of_critical_factorization_safety_wit_6 : critical_factorization_safety_wit_6 (programVariables := programVariables)
  proof_of_critical_factorization_safety_wit_7 : critical_factorization_safety_wit_7 (programVariables := programVariables)
  proof_of_critical_factorization_safety_wit_8 : critical_factorization_safety_wit_8 (programVariables := programVariables)
  proof_of_critical_factorization_safety_wit_9 : critical_factorization_safety_wit_9 (programVariables := programVariables)
  proof_of_critical_factorization_safety_wit_10 : critical_factorization_safety_wit_10 (programVariables := programVariables)
  proof_of_critical_factorization_safety_wit_11 : critical_factorization_safety_wit_11 (programVariables := programVariables)
  proof_of_critical_factorization_safety_wit_12 : critical_factorization_safety_wit_12 (programVariables := programVariables)
  proof_of_critical_factorization_safety_wit_13 : critical_factorization_safety_wit_13 (programVariables := programVariables)
  proof_of_critical_factorization_safety_wit_14 : critical_factorization_safety_wit_14 (programVariables := programVariables)
  proof_of_critical_factorization_safety_wit_15 : critical_factorization_safety_wit_15 (programVariables := programVariables)
  proof_of_critical_factorization_safety_wit_16 : critical_factorization_safety_wit_16 (programVariables := programVariables)
  proof_of_critical_factorization_safety_wit_17 : critical_factorization_safety_wit_17 (programVariables := programVariables)
  proof_of_critical_factorization_safety_wit_18 : critical_factorization_safety_wit_18 (programVariables := programVariables)
  proof_of_critical_factorization_safety_wit_19 : critical_factorization_safety_wit_19 (programVariables := programVariables)
  proof_of_critical_factorization_safety_wit_20 : critical_factorization_safety_wit_20 (programVariables := programVariables)
  proof_of_critical_factorization_safety_wit_21 : critical_factorization_safety_wit_21 (programVariables := programVariables)
  proof_of_critical_factorization_safety_wit_22 : critical_factorization_safety_wit_22 (programVariables := programVariables)
  proof_of_critical_factorization_safety_wit_23 : critical_factorization_safety_wit_23 (programVariables := programVariables)
  proof_of_critical_factorization_safety_wit_24 : critical_factorization_safety_wit_24 (programVariables := programVariables)
  proof_of_critical_factorization_safety_wit_25 : critical_factorization_safety_wit_25 (programVariables := programVariables)
  proof_of_critical_factorization_safety_wit_26 : critical_factorization_safety_wit_26 (programVariables := programVariables)
  proof_of_critical_factorization_safety_wit_27 : critical_factorization_safety_wit_27 (programVariables := programVariables)
  proof_of_critical_factorization_safety_wit_28 : critical_factorization_safety_wit_28 (programVariables := programVariables)
  proof_of_critical_factorization_safety_wit_29 : critical_factorization_safety_wit_29 (programVariables := programVariables)
  proof_of_critical_factorization_safety_wit_30 : critical_factorization_safety_wit_30 (programVariables := programVariables)
  proof_of_critical_factorization_safety_wit_31 : critical_factorization_safety_wit_31 (programVariables := programVariables)
  proof_of_critical_factorization_safety_wit_32 : critical_factorization_safety_wit_32 (programVariables := programVariables)
  proof_of_critical_factorization_safety_wit_33 : critical_factorization_safety_wit_33 (programVariables := programVariables)
  proof_of_critical_factorization_safety_wit_34 : critical_factorization_safety_wit_34 (programVariables := programVariables)
  proof_of_critical_factorization_safety_wit_35 : critical_factorization_safety_wit_35 (programVariables := programVariables)
  proof_of_critical_factorization_safety_wit_36 : critical_factorization_safety_wit_36 (programVariables := programVariables)
  proof_of_critical_factorization_safety_wit_37 : critical_factorization_safety_wit_37 (programVariables := programVariables)
  proof_of_critical_factorization_safety_wit_38 : critical_factorization_safety_wit_38 (programVariables := programVariables)
  proof_of_critical_factorization_safety_wit_39 : critical_factorization_safety_wit_39 (programVariables := programVariables)
  proof_of_critical_factorization_safety_wit_40 : critical_factorization_safety_wit_40 (programVariables := programVariables)
  proof_of_critical_factorization_safety_wit_41 : critical_factorization_safety_wit_41 (programVariables := programVariables)
  proof_of_critical_factorization_safety_wit_42 : critical_factorization_safety_wit_42 (programVariables := programVariables)
  proof_of_critical_factorization_partial_solve_wit_1 : critical_factorization_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_critical_factorization_partial_solve_wit_2 : critical_factorization_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_critical_factorization_partial_solve_wit_3 : critical_factorization_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_critical_factorization_partial_solve_wit_4 : critical_factorization_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_1 : two_way_long_needle_safety_wit_1 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_2 : two_way_long_needle_safety_wit_2 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_3 : two_way_long_needle_safety_wit_3 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_4 : two_way_long_needle_safety_wit_4 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_5 : two_way_long_needle_safety_wit_5 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_6 : two_way_long_needle_safety_wit_6 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_7 : two_way_long_needle_safety_wit_7 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_8 : two_way_long_needle_safety_wit_8 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_9 : two_way_long_needle_safety_wit_9 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_10 : two_way_long_needle_safety_wit_10 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_11 : two_way_long_needle_safety_wit_11 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_12 : two_way_long_needle_safety_wit_12 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_13 : two_way_long_needle_safety_wit_13 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_14 : two_way_long_needle_safety_wit_14 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_15 : two_way_long_needle_safety_wit_15 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_16 : two_way_long_needle_safety_wit_16 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_17 : two_way_long_needle_safety_wit_17 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_18 : two_way_long_needle_safety_wit_18 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_19 : two_way_long_needle_safety_wit_19 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_20 : two_way_long_needle_safety_wit_20 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_21 : two_way_long_needle_safety_wit_21 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_22 : two_way_long_needle_safety_wit_22 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_23 : two_way_long_needle_safety_wit_23 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_24 : two_way_long_needle_safety_wit_24 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_25 : two_way_long_needle_safety_wit_25 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_26 : two_way_long_needle_safety_wit_26 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_27 : two_way_long_needle_safety_wit_27 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_28 : two_way_long_needle_safety_wit_28 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_29 : two_way_long_needle_safety_wit_29 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_30 : two_way_long_needle_safety_wit_30 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_31 : two_way_long_needle_safety_wit_31 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_32 : two_way_long_needle_safety_wit_32 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_33 : two_way_long_needle_safety_wit_33 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_34 : two_way_long_needle_safety_wit_34 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_35 : two_way_long_needle_safety_wit_35 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_36 : two_way_long_needle_safety_wit_36 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_37 : two_way_long_needle_safety_wit_37 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_38 : two_way_long_needle_safety_wit_38 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_39 : two_way_long_needle_safety_wit_39 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_40 : two_way_long_needle_safety_wit_40 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_41 : two_way_long_needle_safety_wit_41 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_42 : two_way_long_needle_safety_wit_42 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_43 : two_way_long_needle_safety_wit_43 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_44 : two_way_long_needle_safety_wit_44 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_45 : two_way_long_needle_safety_wit_45 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_46 : two_way_long_needle_safety_wit_46 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_47 : two_way_long_needle_safety_wit_47 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_48 : two_way_long_needle_safety_wit_48 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_49 : two_way_long_needle_safety_wit_49 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_50 : two_way_long_needle_safety_wit_50 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_51 : two_way_long_needle_safety_wit_51 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_52 : two_way_long_needle_safety_wit_52 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_53 : two_way_long_needle_safety_wit_53 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_54 : two_way_long_needle_safety_wit_54 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_55 : two_way_long_needle_safety_wit_55 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_56 : two_way_long_needle_safety_wit_56 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_57 : two_way_long_needle_safety_wit_57 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_58 : two_way_long_needle_safety_wit_58 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_59 : two_way_long_needle_safety_wit_59 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_60 : two_way_long_needle_safety_wit_60 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_61 : two_way_long_needle_safety_wit_61 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_62 : two_way_long_needle_safety_wit_62 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_63 : two_way_long_needle_safety_wit_63 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_64 : two_way_long_needle_safety_wit_64 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_65 : two_way_long_needle_safety_wit_65 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_66 : two_way_long_needle_safety_wit_66 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_68 : two_way_long_needle_safety_wit_68 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_69 : two_way_long_needle_safety_wit_69 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_70 : two_way_long_needle_safety_wit_70 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_71 : two_way_long_needle_safety_wit_71 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_72 : two_way_long_needle_safety_wit_72 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_73 : two_way_long_needle_safety_wit_73 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_74 : two_way_long_needle_safety_wit_74 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_75 : two_way_long_needle_safety_wit_75 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_76 : two_way_long_needle_safety_wit_76 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_77 : two_way_long_needle_safety_wit_77 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_78 : two_way_long_needle_safety_wit_78 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_79 : two_way_long_needle_safety_wit_79 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_80 : two_way_long_needle_safety_wit_80 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_81 : two_way_long_needle_safety_wit_81 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_82 : two_way_long_needle_safety_wit_82 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_83 : two_way_long_needle_safety_wit_83 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_84 : two_way_long_needle_safety_wit_84 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_85 : two_way_long_needle_safety_wit_85 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_86 : two_way_long_needle_safety_wit_86 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_87 : two_way_long_needle_safety_wit_87 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_88 : two_way_long_needle_safety_wit_88 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_89 : two_way_long_needle_safety_wit_89 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_90 : two_way_long_needle_safety_wit_90 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_91 : two_way_long_needle_safety_wit_91 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_92 : two_way_long_needle_safety_wit_92 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_93 : two_way_long_needle_safety_wit_93 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_94 : two_way_long_needle_safety_wit_94 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_95 : two_way_long_needle_safety_wit_95 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_96 : two_way_long_needle_safety_wit_96 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_97 : two_way_long_needle_safety_wit_97 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_98 : two_way_long_needle_safety_wit_98 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_99 : two_way_long_needle_safety_wit_99 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_100 : two_way_long_needle_safety_wit_100 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_101 : two_way_long_needle_safety_wit_101 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_102 : two_way_long_needle_safety_wit_102 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_103 : two_way_long_needle_safety_wit_103 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_104 : two_way_long_needle_safety_wit_104 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_105 : two_way_long_needle_safety_wit_105 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_106 : two_way_long_needle_safety_wit_106 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_107 : two_way_long_needle_safety_wit_107 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_108 : two_way_long_needle_safety_wit_108 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_109 : two_way_long_needle_safety_wit_109 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_110 : two_way_long_needle_safety_wit_110 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_111 : two_way_long_needle_safety_wit_111 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_112 : two_way_long_needle_safety_wit_112 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_113 : two_way_long_needle_safety_wit_113 (programVariables := programVariables)
  proof_of_two_way_long_needle_entail_wit_5 : two_way_long_needle_entail_wit_5 (programVariables := programVariables)
  proof_of_two_way_long_needle_entail_wit_9_1 : two_way_long_needle_entail_wit_9_1 (programVariables := programVariables)
  proof_of_two_way_long_needle_entail_wit_9_2 : two_way_long_needle_entail_wit_9_2 (programVariables := programVariables)
  proof_of_two_way_long_needle_entail_wit_10_1 : two_way_long_needle_entail_wit_10_1 (programVariables := programVariables)
  proof_of_two_way_long_needle_entail_wit_10_2 : two_way_long_needle_entail_wit_10_2 (programVariables := programVariables)
  proof_of_two_way_long_needle_entail_wit_18 : two_way_long_needle_entail_wit_18 (programVariables := programVariables)
  proof_of_two_way_long_needle_entail_wit_21_1 : two_way_long_needle_entail_wit_21_1 (programVariables := programVariables)
  proof_of_two_way_long_needle_entail_wit_21_2 : two_way_long_needle_entail_wit_21_2 (programVariables := programVariables)
  proof_of_two_way_long_needle_entail_wit_22_1 : two_way_long_needle_entail_wit_22_1 (programVariables := programVariables)
  proof_of_two_way_long_needle_entail_wit_22_2 : two_way_long_needle_entail_wit_22_2 (programVariables := programVariables)
  proof_of_two_way_long_needle_partial_solve_wit_1 : two_way_long_needle_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_two_way_long_needle_partial_solve_wit_2 : two_way_long_needle_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_two_way_long_needle_partial_solve_wit_3 : two_way_long_needle_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_two_way_long_needle_partial_solve_wit_4 : two_way_long_needle_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_two_way_long_needle_partial_solve_wit_5 : two_way_long_needle_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_two_way_long_needle_partial_solve_wit_6 : two_way_long_needle_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_two_way_long_needle_partial_solve_wit_7 : two_way_long_needle_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_two_way_long_needle_partial_solve_wit_8 : two_way_long_needle_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_two_way_long_needle_partial_solve_wit_9 : two_way_long_needle_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_two_way_long_needle_partial_solve_wit_10 : two_way_long_needle_partial_solve_wit_10 (programVariables := programVariables)
  proof_of_two_way_long_needle_partial_solve_wit_11 : two_way_long_needle_partial_solve_wit_11 (programVariables := programVariables)
  proof_of_two_way_long_needle_partial_solve_wit_12 : two_way_long_needle_partial_solve_wit_12 (programVariables := programVariables)
  proof_of_two_way_long_needle_partial_solve_wit_13 : two_way_long_needle_partial_solve_wit_13 (programVariables := programVariables)
  proof_of_two_way_long_needle_partial_solve_wit_14 : two_way_long_needle_partial_solve_wit_14 (programVariables := programVariables)
  proof_of_two_way_long_needle_partial_solve_wit_15 : two_way_long_needle_partial_solve_wit_15 (programVariables := programVariables)
  proof_of_two_way_long_needle_partial_solve_wit_16 : two_way_long_needle_partial_solve_wit_16 (programVariables := programVariables)
  proof_of_critical_factorization_entail_wit_1 : critical_factorization_entail_wit_1 (programVariables := programVariables)
  proof_of_critical_factorization_entail_wit_2_1 : critical_factorization_entail_wit_2_1 (programVariables := programVariables)
  proof_of_critical_factorization_entail_wit_2_2 : critical_factorization_entail_wit_2_2 (programVariables := programVariables)
  proof_of_critical_factorization_entail_wit_2_3 : critical_factorization_entail_wit_2_3 (programVariables := programVariables)
  proof_of_critical_factorization_entail_wit_2_4 : critical_factorization_entail_wit_2_4 (programVariables := programVariables)
  proof_of_critical_factorization_entail_wit_3 : critical_factorization_entail_wit_3 (programVariables := programVariables)
  proof_of_critical_factorization_entail_wit_4_1 : critical_factorization_entail_wit_4_1 (programVariables := programVariables)
  proof_of_critical_factorization_entail_wit_4_2 : critical_factorization_entail_wit_4_2 (programVariables := programVariables)
  proof_of_critical_factorization_entail_wit_4_3 : critical_factorization_entail_wit_4_3 (programVariables := programVariables)
  proof_of_critical_factorization_entail_wit_4_4 : critical_factorization_entail_wit_4_4 (programVariables := programVariables)
  proof_of_critical_factorization_return_wit_1 : critical_factorization_return_wit_1 (programVariables := programVariables)
  proof_of_critical_factorization_return_wit_2 : critical_factorization_return_wit_2 (programVariables := programVariables)
  proof_of_two_way_long_needle_safety_wit_67 : two_way_long_needle_safety_wit_67 (programVariables := programVariables)
  proof_of_two_way_long_needle_entail_wit_1 : two_way_long_needle_entail_wit_1 (programVariables := programVariables)
  proof_of_two_way_long_needle_entail_wit_2 : two_way_long_needle_entail_wit_2 (programVariables := programVariables)
  proof_of_two_way_long_needle_entail_wit_3 : two_way_long_needle_entail_wit_3 (programVariables := programVariables)
  proof_of_two_way_long_needle_entail_wit_4 : two_way_long_needle_entail_wit_4 (programVariables := programVariables)
  proof_of_two_way_long_needle_entail_wit_6 : two_way_long_needle_entail_wit_6 (programVariables := programVariables)
  proof_of_two_way_long_needle_entail_wit_7 : two_way_long_needle_entail_wit_7 (programVariables := programVariables)
  proof_of_two_way_long_needle_entail_wit_8 : two_way_long_needle_entail_wit_8 (programVariables := programVariables)
  proof_of_two_way_long_needle_entail_wit_11 : two_way_long_needle_entail_wit_11 (programVariables := programVariables)
  proof_of_two_way_long_needle_entail_wit_12_1 : two_way_long_needle_entail_wit_12_1 (programVariables := programVariables)
  proof_of_two_way_long_needle_entail_wit_12_2 : two_way_long_needle_entail_wit_12_2 (programVariables := programVariables)
  proof_of_two_way_long_needle_entail_wit_12_3 : two_way_long_needle_entail_wit_12_3 (programVariables := programVariables)
  proof_of_two_way_long_needle_entail_wit_13 : two_way_long_needle_entail_wit_13 (programVariables := programVariables)
  proof_of_two_way_long_needle_entail_wit_14_1 : two_way_long_needle_entail_wit_14_1 (programVariables := programVariables)
  proof_of_two_way_long_needle_entail_wit_14_2 : two_way_long_needle_entail_wit_14_2 (programVariables := programVariables)
  proof_of_two_way_long_needle_entail_wit_15 : two_way_long_needle_entail_wit_15 (programVariables := programVariables)
  proof_of_two_way_long_needle_entail_wit_16 : two_way_long_needle_entail_wit_16 (programVariables := programVariables)
  proof_of_two_way_long_needle_entail_wit_17 : two_way_long_needle_entail_wit_17 (programVariables := programVariables)
  proof_of_two_way_long_needle_entail_wit_19_1 : two_way_long_needle_entail_wit_19_1 (programVariables := programVariables)
  proof_of_two_way_long_needle_entail_wit_19_2 : two_way_long_needle_entail_wit_19_2 (programVariables := programVariables)
  proof_of_two_way_long_needle_entail_wit_19_3 : two_way_long_needle_entail_wit_19_3 (programVariables := programVariables)
  proof_of_two_way_long_needle_entail_wit_20_1 : two_way_long_needle_entail_wit_20_1 (programVariables := programVariables)
  proof_of_two_way_long_needle_entail_wit_20_2 : two_way_long_needle_entail_wit_20_2 (programVariables := programVariables)
  proof_of_two_way_long_needle_entail_wit_23 : two_way_long_needle_entail_wit_23 (programVariables := programVariables)
  proof_of_two_way_long_needle_entail_wit_24 : two_way_long_needle_entail_wit_24 (programVariables := programVariables)
  proof_of_two_way_long_needle_entail_wit_25 : two_way_long_needle_entail_wit_25 (programVariables := programVariables)
  proof_of_two_way_long_needle_entail_wit_26 : two_way_long_needle_entail_wit_26 (programVariables := programVariables)
  proof_of_two_way_long_needle_entail_wit_27 : two_way_long_needle_entail_wit_27 (programVariables := programVariables)
  proof_of_two_way_long_needle_entail_wit_28 : two_way_long_needle_entail_wit_28 (programVariables := programVariables)
  proof_of_two_way_long_needle_entail_wit_29 : two_way_long_needle_entail_wit_29 (programVariables := programVariables)
  proof_of_two_way_long_needle_entail_wit_30_1 : two_way_long_needle_entail_wit_30_1 (programVariables := programVariables)
  proof_of_two_way_long_needle_entail_wit_30_2 : two_way_long_needle_entail_wit_30_2 (programVariables := programVariables)
  proof_of_two_way_long_needle_entail_wit_30_3 : two_way_long_needle_entail_wit_30_3 (programVariables := programVariables)
  proof_of_two_way_long_needle_return_wit_1 : two_way_long_needle_return_wit_1 (programVariables := programVariables)
  proof_of_two_way_long_needle_return_wit_2 : two_way_long_needle_return_wit_2 (programVariables := programVariables)
  proof_of_two_way_long_needle_return_wit_3 : two_way_long_needle_return_wit_3 (programVariables := programVariables)
  proof_of_two_way_long_needle_return_wit_4 : two_way_long_needle_return_wit_4 (programVariables := programVariables)
  proof_of_two_way_long_needle_partial_solve_wit_1_pure : two_way_long_needle_partial_solve_wit_1_pure (programVariables := programVariables)
  proof_of_two_way_long_needle_low_level_spec_entail_high_level_spec : two_way_long_needle_low_level_spec_entail_high_level_spec (programVariables := programVariables)
  proof_of_critical_factorization_low_level_spec_entail_bind_spec : critical_factorization_low_level_spec_entail_bind_spec (programVariables := programVariables)
  proof_of_critical_factorization_low_level_spec_entail_long_needle_bind_spec : critical_factorization_low_level_spec_entail_long_needle_bind_spec (programVariables := programVariables)

end SimpleC.stdlib.glibc.two_way_dynamic_RL_goal
