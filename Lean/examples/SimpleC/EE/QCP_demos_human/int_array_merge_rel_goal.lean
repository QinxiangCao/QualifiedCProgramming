import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program
import SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program_spec
import MonadLib.StateRelMonad.safeexec_lib
import SimpleC.EE.QCP_demos_LLM.int_array_merge_rel_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_human.int_array_merge_rel_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program
open MonadLib MonadLib.StateRelMonad
open SimpleC.EE.QCP_demos_LLM
open SimpleC.EE.QCP_demos_LLM.int_array_merge_rel_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance int_array_merge_rel_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def merge_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (s1 : (List Int)) (s2 : (List Int)) (l0 : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (ret : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_rel (s1) (s2)) X)) (PreH2 : ((0 : Int) <= p)) (PreH3 : (p <= q)) (PreH4 : (q < r)) (PreH5 : ((r + 1) <= INT_MAX)) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |-> (p))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** (intArray.seg arr p (q + 1) s1)
  ** (intArray.seg arr (q + 1) (r + 1) s2)
  ** (intArray.seg ret p (r + 1) l0)
|--
  “ ((q + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (q + 1)) ”

noncomputable def merge_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (s1 : (List Int)) (s2 : (List Int)) (l0 : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (ret : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_rel (s1) (s2)) X)) (PreH2 : ((0 : Int) <= p)) (PreH3 : (p <= q)) (PreH4 : (q < r)) (PreH5 : ((r + 1) <= INT_MAX)) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |-> (p))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** (intArray.seg arr p (q + 1) s1)
  ** (intArray.seg arr (q + 1) (r + 1) s2)
  ** (intArray.seg ret p (r + 1) l0)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def merge_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (ret : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (l6 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) (PreH2 : (p <= i)) (PreH3 : ((q + 1) <= j)) (PreH4 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH5 : ((0 : Int) <= p)) (PreH6 : (p <= q)) (PreH7 : (q < r)) (PreH8 : ((r + 1) <= INT_MAX)) ,
  ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.seg arr p i l4)
  ** (intArray.seg arr i (q + 1) l1)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg arr j (r + 1) l2)
  ** (intArray.seg ret p k l3)
  ** (intArray.seg ret k (r + 1) l6)
|--
  “ ((q + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (q + 1)) ”

noncomputable def merge_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (ret : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (l6 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) (PreH2 : (p <= i)) (PreH3 : ((q + 1) <= j)) (PreH4 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH5 : ((0 : Int) <= p)) (PreH6 : (p <= q)) (PreH7 : (q < r)) (PreH8 : ((r + 1) <= INT_MAX)) ,
  ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.seg arr p i l4)
  ** (intArray.seg arr i (q + 1) l1)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg arr j (r + 1) l2)
  ** (intArray.seg ret p k l3)
  ** (intArray.seg ret k (r + 1) l6)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def merge_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (ret : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (l6 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (i < (q + 1))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) (PreH3 : (p <= i)) (PreH4 : ((q + 1) <= j)) (PreH5 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH6 : ((0 : Int) <= p)) (PreH7 : (p <= q)) (PreH8 : (q < r)) (PreH9 : ((r + 1) <= INT_MAX)) ,
  ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.seg arr p i l4)
  ** (intArray.seg arr i (q + 1) l1)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg arr j (r + 1) l2)
  ** (intArray.seg ret p k l3)
  ** (intArray.seg ret k (r + 1) l6)
|--
  “ ((r + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (r + 1)) ”

noncomputable def merge_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (ret : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (l6 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (i < (q + 1))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) (PreH3 : (p <= i)) (PreH4 : ((q + 1) <= j)) (PreH5 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH6 : ((0 : Int) <= p)) (PreH7 : (p <= q)) (PreH8 : (q < r)) (PreH9 : ((r + 1) <= INT_MAX)) ,
  ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.seg arr p i l4)
  ** (intArray.seg arr i (q + 1) l1)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg arr j (r + 1) l2)
  ** (intArray.seg ret p k l3)
  ** (intArray.seg ret k (r + 1) l6)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def merge_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (ret : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (l6 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : ((Znth (i - i) l1 (0 : Int)) <= (Znth (j - j) l2 (0 : Int)))) (PreH2 : (j < (r + 1))) (PreH3 : (i < (q + 1))) (PreH4 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) (PreH5 : (p <= i)) (PreH6 : ((q + 1) <= j)) (PreH7 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH8 : ((0 : Int) <= p)) (PreH9 : (p <= q)) (PreH10 : (q < r)) (PreH11 : ((r + 1) <= INT_MAX)) ,
  (intArray.seg ret k (r + 1) ((@replace_Znth Int) ((k - k)) ((Znth (i - i) l1 (0 : Int))) (l6)))
  ** (intArray.seg arr i (q + 1) l1)
  ** (intArray.seg arr j (r + 1) l2)
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.seg arr p i l4)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg ret p k l3)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def merge_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (ret : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (l6 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : ((Znth (i - i) l1 (0 : Int)) <= (Znth (j - j) l2 (0 : Int)))) (PreH2 : (j < (r + 1))) (PreH3 : (i < (q + 1))) (PreH4 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) (PreH5 : (p <= i)) (PreH6 : ((q + 1) <= j)) (PreH7 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH8 : ((0 : Int) <= p)) (PreH9 : (p <= q)) (PreH10 : (q < r)) (PreH11 : ((r + 1) <= INT_MAX)) ,
  (intArray.seg ret k (r + 1) ((@replace_Znth Int) ((k - k)) ((Znth (i - i) l1 (0 : Int))) (l6)))
  ** (intArray.seg arr i (q + 1) l1)
  ** (intArray.seg arr j (r + 1) l2)
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.seg arr p i l4)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg ret p k l3)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def merge_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (ret : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (l6 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : ((Znth (i - i) l1 (0 : Int)) > (Znth (j - j) l2 (0 : Int)))) (PreH2 : (j < (r + 1))) (PreH3 : (i < (q + 1))) (PreH4 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) (PreH5 : (p <= i)) (PreH6 : ((q + 1) <= j)) (PreH7 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH8 : ((0 : Int) <= p)) (PreH9 : (p <= q)) (PreH10 : (q < r)) (PreH11 : ((r + 1) <= INT_MAX)) ,
  (intArray.seg ret k (r + 1) ((@replace_Znth Int) ((k - k)) ((Znth (j - j) l2 (0 : Int))) (l6)))
  ** (intArray.seg arr j (r + 1) l2)
  ** (intArray.seg arr i (q + 1) l1)
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.seg arr p i l4)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg ret p k l3)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def merge_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (ret : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (l6 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : ((Znth (i - i) l1 (0 : Int)) > (Znth (j - j) l2 (0 : Int)))) (PreH2 : (j < (r + 1))) (PreH3 : (i < (q + 1))) (PreH4 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) (PreH5 : (p <= i)) (PreH6 : ((q + 1) <= j)) (PreH7 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH8 : ((0 : Int) <= p)) (PreH9 : (p <= q)) (PreH10 : (q < r)) (PreH11 : ((r + 1) <= INT_MAX)) ,
  (intArray.seg ret k (r + 1) ((@replace_Znth Int) ((k - k)) ((Znth (j - j) l2 (0 : Int))) (l6)))
  ** (intArray.seg arr j (r + 1) l2)
  ** (intArray.seg arr i (q + 1) l1)
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.seg arr p i l4)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg ret p k l3)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def merge_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (ret : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (l6 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : ((Znth (i - i) l1 (0 : Int)) <= (Znth (j - j) l2 (0 : Int)))) (PreH2 : (j < (r + 1))) (PreH3 : (i < (q + 1))) (PreH4 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) (PreH5 : (p <= i)) (PreH6 : ((q + 1) <= j)) (PreH7 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH8 : ((0 : Int) <= p)) (PreH9 : (p <= q)) (PreH10 : (q < r)) (PreH11 : ((r + 1) <= INT_MAX)) ,
  (intArray.seg ret k (r + 1) ((@replace_Znth Int) ((k - k)) ((Znth (i - i) l1 (0 : Int))) (l6)))
  ** (intArray.seg arr i (q + 1) l1)
  ** (intArray.seg arr j (r + 1) l2)
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** ((( &( "i" ) )) # Int |-> ((i + 1)))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.seg arr p i l4)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg ret p k l3)
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def merge_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (ret : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (l6 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : ((Znth (i - i) l1 (0 : Int)) <= (Znth (j - j) l2 (0 : Int)))) (PreH2 : (j < (r + 1))) (PreH3 : (i < (q + 1))) (PreH4 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) (PreH5 : (p <= i)) (PreH6 : ((q + 1) <= j)) (PreH7 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH8 : ((0 : Int) <= p)) (PreH9 : (p <= q)) (PreH10 : (q < r)) (PreH11 : ((r + 1) <= INT_MAX)) ,
  (intArray.seg ret k (r + 1) ((@replace_Znth Int) ((k - k)) ((Znth (i - i) l1 (0 : Int))) (l6)))
  ** (intArray.seg arr i (q + 1) l1)
  ** (intArray.seg arr j (r + 1) l2)
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** ((( &( "i" ) )) # Int |-> ((i + 1)))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.seg arr p i l4)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg ret p k l3)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def merge_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (ret : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (l6 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : ((Znth (i - i) l1 (0 : Int)) > (Znth (j - j) l2 (0 : Int)))) (PreH2 : (j < (r + 1))) (PreH3 : (i < (q + 1))) (PreH4 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) (PreH5 : (p <= i)) (PreH6 : ((q + 1) <= j)) (PreH7 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH8 : ((0 : Int) <= p)) (PreH9 : (p <= q)) (PreH10 : (q < r)) (PreH11 : ((r + 1) <= INT_MAX)) ,
  (intArray.seg ret k (r + 1) ((@replace_Znth Int) ((k - k)) ((Znth (j - j) l2 (0 : Int))) (l6)))
  ** (intArray.seg arr j (r + 1) l2)
  ** (intArray.seg arr i (q + 1) l1)
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> ((j + 1)))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.seg arr p i l4)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg ret p k l3)
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def merge_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (ret : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (l6 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : ((Znth (i - i) l1 (0 : Int)) > (Znth (j - j) l2 (0 : Int)))) (PreH2 : (j < (r + 1))) (PreH3 : (i < (q + 1))) (PreH4 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) (PreH5 : (p <= i)) (PreH6 : ((q + 1) <= j)) (PreH7 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH8 : ((0 : Int) <= p)) (PreH9 : (p <= q)) (PreH10 : (q < r)) (PreH11 : ((r + 1) <= INT_MAX)) ,
  (intArray.seg ret k (r + 1) ((@replace_Znth Int) ((k - k)) ((Znth (j - j) l2 (0 : Int))) (l6)))
  ** (intArray.seg arr j (r + 1) l2)
  ** (intArray.seg arr i (q + 1) l1)
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> ((j + 1)))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.seg arr p i l4)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg ret p k l3)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def merge_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (ret : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (l6 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) (PreH2 : ((0 : Int) <= p)) (PreH3 : (p <= q)) (PreH4 : (q < r)) (PreH5 : ((r + 1) <= INT_MAX)) (PreH6 : (p <= i)) (PreH7 : ((q + 1) <= j)) (PreH8 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH9 : (j = (r + 1))) ,
  ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.seg arr p i l4)
  ** (intArray.seg arr i (q + 1) l1)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg arr j (r + 1) l2)
  ** (intArray.seg ret p k l3)
  ** (intArray.seg ret k (r + 1) l6)
|--
  “ ((q + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (q + 1)) ”

noncomputable def merge_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (ret : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (l6 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) (PreH2 : ((0 : Int) <= p)) (PreH3 : (p <= q)) (PreH4 : (q < r)) (PreH5 : ((r + 1) <= INT_MAX)) (PreH6 : (p <= i)) (PreH7 : ((q + 1) <= j)) (PreH8 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH9 : (i = (q + 1))) ,
  ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.seg arr p i l4)
  ** (intArray.seg arr i (q + 1) l1)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg arr j (r + 1) l2)
  ** (intArray.seg ret p k l3)
  ** (intArray.seg ret k (r + 1) l6)
|--
  “ ((q + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (q + 1)) ”

noncomputable def merge_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (ret : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (l6 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) (PreH2 : ((0 : Int) <= p)) (PreH3 : (p <= q)) (PreH4 : (q < r)) (PreH5 : ((r + 1) <= INT_MAX)) (PreH6 : (p <= i)) (PreH7 : ((q + 1) <= j)) (PreH8 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH9 : (i = (q + 1))) ,
  ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.seg arr p i l4)
  ** (intArray.seg arr i (q + 1) l1)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg arr j (r + 1) l2)
  ** (intArray.seg ret p k l3)
  ** (intArray.seg ret k (r + 1) l6)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def merge_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (ret : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (l6 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) (PreH2 : ((0 : Int) <= p)) (PreH3 : (p <= q)) (PreH4 : (q < r)) (PreH5 : ((r + 1) <= INT_MAX)) (PreH6 : (p <= i)) (PreH7 : ((q + 1) <= j)) (PreH8 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH9 : (j = (r + 1))) ,
  ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.seg arr p i l4)
  ** (intArray.seg arr i (q + 1) l1)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg arr j (r + 1) l2)
  ** (intArray.seg ret p k l3)
  ** (intArray.seg ret k (r + 1) l6)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def merge_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (ret : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (l6 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (i < (q + 1))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) (PreH3 : ((0 : Int) <= p)) (PreH4 : (p <= q)) (PreH5 : (q < r)) (PreH6 : ((r + 1) <= INT_MAX)) (PreH7 : (p <= i)) (PreH8 : ((q + 1) <= j)) (PreH9 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH10 : (i = (q + 1))) ,
  ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.seg arr p i l4)
  ** (intArray.seg arr i (q + 1) l1)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg arr j (r + 1) l2)
  ** (intArray.seg ret p k l3)
  ** (intArray.seg ret k (r + 1) l6)
|--
  “ False ”

noncomputable def merge_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (ret : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (l6 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (i < (q + 1))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) (PreH3 : ((0 : Int) <= p)) (PreH4 : (p <= q)) (PreH5 : (q < r)) (PreH6 : ((r + 1) <= INT_MAX)) (PreH7 : (p <= i)) (PreH8 : ((q + 1) <= j)) (PreH9 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH10 : (j = (r + 1))) ,
  (intArray.seg ret k (r + 1) ((@replace_Znth Int) ((k - k)) ((Znth (i - i) l1 (0 : Int))) (l6)))
  ** (intArray.seg arr i (q + 1) l1)
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.seg arr p i l4)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg arr j (r + 1) l2)
  ** (intArray.seg ret p k l3)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def merge_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (ret : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (l6 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (i < (q + 1))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) (PreH3 : ((0 : Int) <= p)) (PreH4 : (p <= q)) (PreH5 : (q < r)) (PreH6 : ((r + 1) <= INT_MAX)) (PreH7 : (p <= i)) (PreH8 : ((q + 1) <= j)) (PreH9 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH10 : (j = (r + 1))) ,
  (intArray.seg ret k (r + 1) ((@replace_Znth Int) ((k - k)) ((Znth (i - i) l1 (0 : Int))) (l6)))
  ** (intArray.seg arr i (q + 1) l1)
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.seg arr p i l4)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg arr j (r + 1) l2)
  ** (intArray.seg ret p k l3)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def merge_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (ret : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (l6 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (i < (q + 1))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) (PreH3 : ((0 : Int) <= p)) (PreH4 : (p <= q)) (PreH5 : (q < r)) (PreH6 : ((r + 1) <= INT_MAX)) (PreH7 : (p <= i)) (PreH8 : ((q + 1) <= j)) (PreH9 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH10 : (j = (r + 1))) ,
  (intArray.seg ret k (r + 1) ((@replace_Znth Int) ((k - k)) ((Znth (i - i) l1 (0 : Int))) (l6)))
  ** (intArray.seg arr i (q + 1) l1)
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** ((( &( "i" ) )) # Int |-> ((i + 1)))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.seg arr p i l4)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg arr j (r + 1) l2)
  ** (intArray.seg ret p k l3)
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def merge_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (ret : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (l6 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (i < (q + 1))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) (PreH3 : ((0 : Int) <= p)) (PreH4 : (p <= q)) (PreH5 : (q < r)) (PreH6 : ((r + 1) <= INT_MAX)) (PreH7 : (p <= i)) (PreH8 : ((q + 1) <= j)) (PreH9 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH10 : (j = (r + 1))) ,
  (intArray.seg ret k (r + 1) ((@replace_Znth Int) ((k - k)) ((Znth (i - i) l1 (0 : Int))) (l6)))
  ** (intArray.seg arr i (q + 1) l1)
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** ((( &( "i" ) )) # Int |-> ((i + 1)))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.seg arr p i l4)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg arr j (r + 1) l2)
  ** (intArray.seg ret p k l3)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def merge_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (ret : Int) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (l6 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel ((@List.nil Int)) (l2) (l3)) X)) (PreH2 : ((0 : Int) <= p)) (PreH3 : (p <= q)) (PreH4 : (q < r)) (PreH5 : ((r + 1) <= INT_MAX)) (PreH6 : (p <= i)) (PreH7 : ((q + 1) <= j)) (PreH8 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH9 : (i = (q + 1))) ,
  ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.seg arr p i l4)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg arr j (r + 1) l2)
  ** (intArray.seg ret p k l3)
  ** (intArray.seg ret k (r + 1) l6)
|--
  “ ((r + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (r + 1)) ”

noncomputable def merge_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (ret : Int) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (l6 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel ((@List.nil Int)) (l2) (l3)) X)) (PreH2 : ((0 : Int) <= p)) (PreH3 : (p <= q)) (PreH4 : (q < r)) (PreH5 : ((r + 1) <= INT_MAX)) (PreH6 : (p <= i)) (PreH7 : ((q + 1) <= j)) (PreH8 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH9 : (i = (q + 1))) ,
  ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.seg arr p i l4)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg arr j (r + 1) l2)
  ** (intArray.seg ret p k l3)
  ** (intArray.seg ret k (r + 1) l6)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def merge_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (ret : Int) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (l6 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (j < (r + 1))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel ((@List.nil Int)) (l2) (l3)) X)) (PreH3 : ((0 : Int) <= p)) (PreH4 : (p <= q)) (PreH5 : (q < r)) (PreH6 : ((r + 1) <= INT_MAX)) (PreH7 : (p <= i)) (PreH8 : ((q + 1) <= j)) (PreH9 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH10 : (i = (q + 1))) ,
  (intArray.seg ret k (r + 1) ((@replace_Znth Int) ((k - k)) ((Znth (j - j) l2 (0 : Int))) (l6)))
  ** (intArray.seg arr j (r + 1) l2)
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.seg arr p i l4)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg ret p k l3)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def merge_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (ret : Int) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (l6 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (j < (r + 1))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel ((@List.nil Int)) (l2) (l3)) X)) (PreH3 : ((0 : Int) <= p)) (PreH4 : (p <= q)) (PreH5 : (q < r)) (PreH6 : ((r + 1) <= INT_MAX)) (PreH7 : (p <= i)) (PreH8 : ((q + 1) <= j)) (PreH9 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH10 : (i = (q + 1))) ,
  (intArray.seg ret k (r + 1) ((@replace_Znth Int) ((k - k)) ((Znth (j - j) l2 (0 : Int))) (l6)))
  ** (intArray.seg arr j (r + 1) l2)
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.seg arr p i l4)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg ret p k l3)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def merge_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (ret : Int) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (l6 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (j < (r + 1))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel ((@List.nil Int)) (l2) (l3)) X)) (PreH3 : ((0 : Int) <= p)) (PreH4 : (p <= q)) (PreH5 : (q < r)) (PreH6 : ((r + 1) <= INT_MAX)) (PreH7 : (p <= i)) (PreH8 : ((q + 1) <= j)) (PreH9 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH10 : (i = (q + 1))) ,
  (intArray.seg ret k (r + 1) ((@replace_Znth Int) ((k - k)) ((Znth (j - j) l2 (0 : Int))) (l6)))
  ** (intArray.seg arr j (r + 1) l2)
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> ((j + 1)))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.seg arr p i l4)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg ret p k l3)
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def merge_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (ret : Int) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (l6 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (j < (r + 1))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel ((@List.nil Int)) (l2) (l3)) X)) (PreH3 : ((0 : Int) <= p)) (PreH4 : (p <= q)) (PreH5 : (q < r)) (PreH6 : ((r + 1) <= INT_MAX)) (PreH7 : (p <= i)) (PreH8 : ((q + 1) <= j)) (PreH9 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH10 : (i = (q + 1))) ,
  (intArray.seg ret k (r + 1) ((@replace_Znth Int) ((k - k)) ((Znth (j - j) l2 (0 : Int))) (l6)))
  ** (intArray.seg arr j (r + 1) l2)
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> ((j + 1)))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.seg arr p i l4)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg ret p k l3)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def merge_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (s1 : (List Int)) (s2 : (List Int)) (l0 : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (ret : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_rel (s1) (s2)) X)) (PreH2 : ((0 : Int) <= p)) (PreH3 : (p <= q)) (PreH4 : (q < r)) (PreH5 : ((r + 1) <= INT_MAX)) ,
  (intArray.seg arr p (q + 1) s1)
  ** (intArray.seg arr (q + 1) (r + 1) s2)
  ** (intArray.seg ret p (r + 1) l0)
|--
  EX l1 : (List Int), EX l2 : (List Int), EX l3 : (List Int), EX l4 : (List Int), EX l5 : (List Int), EX l6 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X) ” &&
  “ (p <= p) ” &&
  “ ((q + 1) <= (q + 1)) ” &&
  “ (p = ((p + (p - p)) + ((q + 1) - (q + 1)))) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= q) ” &&
  “ (q < r) ” &&
  “ ((r + 1) <= INT_MAX) ”
  &&  (intArray.seg arr p p l4)
  ** (intArray.seg arr p (q + 1) l1)
  ** (intArray.seg arr (q + 1) (q + 1) l5)
  ** (intArray.seg arr (q + 1) (r + 1) l2)
  ** (intArray.seg ret p p l3)
  ** (intArray.seg ret p (r + 1) l6)
) ∨
(
forall (s1 : (List Int)) (s2 : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (p : Int) (q : Int) (r : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_rel (s1) (s2)) X)) (PreH2 : ((0 : Int) <= p)) (PreH3 : (p <= q)) (PreH4 : (q < r)) (PreH5 : ((r + 1) <= INT_MAX)) ,
  TT && emp 
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (s1) (s2) ((@List.nil Int))) X) ”
  &&  emp
)

noncomputable def merge_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (s1 : (List Int)) (s2 : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (p : Int) (q : Int) (r : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_rel (s1) (s2)) X)) (PreH2 : ((0 : Int) <= p)) (PreH3 : (p <= q)) (PreH4 : (q < r)) (PreH5 : ((r + 1) <= INT_MAX)) ,
  ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (s1) (s2) ((@List.nil Int))) X)

noncomputable def merge_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (ret : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (l6 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : ((Znth (i - i) l1 (0 : Int)) <= (Znth (j - j) l2 (0 : Int)))) (PreH2 : (j < (r + 1))) (PreH3 : (i < (q + 1))) (PreH4 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) (PreH5 : (p <= i)) (PreH6 : ((q + 1) <= j)) (PreH7 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH8 : ((0 : Int) <= p)) (PreH9 : (p <= q)) (PreH10 : (q < r)) (PreH11 : ((r + 1) <= INT_MAX)) ,
  (intArray.seg ret k (r + 1) ((@replace_Znth Int) ((k - k)) ((Znth (i - i) l1 (0 : Int))) (l6)))
  ** (intArray.seg arr i (q + 1) l1)
  ** (intArray.seg arr j (r + 1) l2)
  ** (intArray.seg arr p i l4)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg ret p k l3)
|--
  EX l1_2 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4_2 : (List Int), EX l5_2 : (List Int), EX l6_2 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1_2) (l2_2) (l3_2)) X) ” &&
  “ (p <= (i + 1)) ” &&
  “ ((q + 1) <= j) ” &&
  “ ((k + 1) = ((p + ((i + 1) - p)) + (j - (q + 1)))) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= q) ” &&
  “ (q < r) ” &&
  “ ((r + 1) <= INT_MAX) ”
  &&  (intArray.seg arr p (i + 1) l4_2)
  ** (intArray.seg arr (i + 1) (q + 1) l1_2)
  ** (intArray.seg arr (q + 1) j l5_2)
  ** (intArray.seg arr j (r + 1) l2_2)
  ** (intArray.seg ret p (k + 1) l3_2)
  ** (intArray.seg ret (k + 1) (r + 1) l6_2)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (ret : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l6 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : ((Znth (i - i) l1 (0 : Int)) <= (Znth (j - j) l2 (0 : Int)))) (PreH2 : (j < (r + 1))) (PreH3 : (i < (q + 1))) (PreH4 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) (PreH5 : (p <= i)) (PreH6 : ((q + 1) <= j)) (PreH7 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH8 : ((0 : Int) <= p)) (PreH9 : (p <= q)) (PreH10 : (q < r)) (PreH11 : ((r + 1) <= INT_MAX)) ,
  (intArray.seg ret k (r + 1) ((@replace_Znth Int) ((k - k)) ((Znth (i - i) l1 (0 : Int))) (l6)))
  ** (intArray.seg arr i (q + 1) l1)
  ** (intArray.seg arr p i l4)
  ** (intArray.seg ret p k l3)
|--
  EX l1_2 : (List Int), EX l3_2 : (List Int), EX l4_2 : (List Int), EX l6_2 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1_2) (l2) (l3_2)) X) ” &&
  “ (p <= (i + 1)) ” &&
  “ ((q + 1) <= j) ” &&
  “ ((k + 1) = ((p + ((i + 1) - p)) + (j - (q + 1)))) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= q) ” &&
  “ (q < r) ” &&
  “ ((r + 1) <= INT_MAX) ”
  &&  (intArray.seg arr p (i + 1) l4_2)
  ** (intArray.seg arr (i + 1) (q + 1) l1_2)
  ** (intArray.seg ret p (k + 1) l3_2)
  ** (intArray.seg ret (k + 1) (r + 1) l6_2)
)

noncomputable def merge_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (ret : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (l6 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : ((Znth (i - i) l1 (0 : Int)) > (Znth (j - j) l2 (0 : Int)))) (PreH2 : (j < (r + 1))) (PreH3 : (i < (q + 1))) (PreH4 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) (PreH5 : (p <= i)) (PreH6 : ((q + 1) <= j)) (PreH7 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH8 : ((0 : Int) <= p)) (PreH9 : (p <= q)) (PreH10 : (q < r)) (PreH11 : ((r + 1) <= INT_MAX)) ,
  (intArray.seg ret k (r + 1) ((@replace_Znth Int) ((k - k)) ((Znth (j - j) l2 (0 : Int))) (l6)))
  ** (intArray.seg arr j (r + 1) l2)
  ** (intArray.seg arr i (q + 1) l1)
  ** (intArray.seg arr p i l4)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg ret p k l3)
|--
  EX l1_2 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4_2 : (List Int), EX l5_2 : (List Int), EX l6_2 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1_2) (l2_2) (l3_2)) X) ” &&
  “ (p <= i) ” &&
  “ ((q + 1) <= (j + 1)) ” &&
  “ ((k + 1) = ((p + (i - p)) + ((j + 1) - (q + 1)))) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= q) ” &&
  “ (q < r) ” &&
  “ ((r + 1) <= INT_MAX) ”
  &&  (intArray.seg arr p i l4_2)
  ** (intArray.seg arr i (q + 1) l1_2)
  ** (intArray.seg arr (q + 1) (j + 1) l5_2)
  ** (intArray.seg arr (j + 1) (r + 1) l2_2)
  ** (intArray.seg ret p (k + 1) l3_2)
  ** (intArray.seg ret (k + 1) (r + 1) l6_2)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (ret : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l5 : (List Int)) (l6 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : ((Znth (i - i) l1 (0 : Int)) > (Znth (j - j) l2 (0 : Int)))) (PreH2 : (j < (r + 1))) (PreH3 : (i < (q + 1))) (PreH4 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) (PreH5 : (p <= i)) (PreH6 : ((q + 1) <= j)) (PreH7 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH8 : ((0 : Int) <= p)) (PreH9 : (p <= q)) (PreH10 : (q < r)) (PreH11 : ((r + 1) <= INT_MAX)) ,
  (intArray.seg ret k (r + 1) ((@replace_Znth Int) ((k - k)) ((Znth (j - j) l2 (0 : Int))) (l6)))
  ** (intArray.seg arr j (r + 1) l2)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg ret p k l3)
|--
  EX l2_2 : (List Int), EX l3_2 : (List Int), EX l5_2 : (List Int), EX l6_2 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2_2) (l3_2)) X) ” &&
  “ (p <= i) ” &&
  “ ((q + 1) <= (j + 1)) ” &&
  “ ((k + 1) = ((p + (i - p)) + ((j + 1) - (q + 1)))) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= q) ” &&
  “ (q < r) ” &&
  “ ((r + 1) <= INT_MAX) ”
  &&  (intArray.seg arr (q + 1) (j + 1) l5_2)
  ** (intArray.seg arr (j + 1) (r + 1) l2_2)
  ** (intArray.seg ret p (k + 1) l3_2)
  ** (intArray.seg ret (k + 1) (r + 1) l6_2)
)

noncomputable def merge_entail_wit_3_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (ret : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (l6 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (i >= (q + 1))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) (PreH3 : (p <= i)) (PreH4 : ((q + 1) <= j)) (PreH5 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH6 : ((0 : Int) <= p)) (PreH7 : (p <= q)) (PreH8 : (q < r)) (PreH9 : ((r + 1) <= INT_MAX)) ,
  (intArray.seg arr p i l4)
  ** (intArray.seg arr i (q + 1) l1)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg arr j (r + 1) l2)
  ** (intArray.seg ret p k l3)
  ** (intArray.seg ret k (r + 1) l6)
|--
  (EX l1_2 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4_2 : (List Int), EX l5_2 : (List Int), EX l6_2 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1_2) (l2_2) (l3_2)) X) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= q) ” &&
  “ (q < r) ” &&
  “ ((r + 1) <= INT_MAX) ” &&
  “ (p <= i) ” &&
  “ ((q + 1) <= j) ” &&
  “ (k = ((p + (i - p)) + (j - (q + 1)))) ” &&
  “ (i = (q + 1)) ”
  &&  (intArray.seg arr p i l4_2)
  ** (intArray.seg arr i (q + 1) l1_2)
  ** (intArray.seg arr (q + 1) j l5_2)
  ** (intArray.seg arr j (r + 1) l2_2)
  ** (intArray.seg ret p k l3_2)
  ** (intArray.seg ret k (r + 1) l6_2))
  ||
  (EX l1_2 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4_2 : (List Int), EX l5_2 : (List Int), EX l6_2 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1_2) (l2_2) (l3_2)) X) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= q) ” &&
  “ (q < r) ” &&
  “ ((r + 1) <= INT_MAX) ” &&
  “ (p <= i) ” &&
  “ ((q + 1) <= j) ” &&
  “ (k = ((p + (i - p)) + (j - (q + 1)))) ” &&
  “ (j = (r + 1)) ”
  &&  (intArray.seg arr p i l4_2)
  ** (intArray.seg arr i (q + 1) l1_2)
  ** (intArray.seg arr (q + 1) j l5_2)
  ** (intArray.seg arr j (r + 1) l2_2)
  ** (intArray.seg ret p k l3_2)
  ** (intArray.seg ret k (r + 1) l6_2))

noncomputable def merge_entail_wit_3_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (ret : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (l6 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (j >= (r + 1))) (PreH2 : (i < (q + 1))) (PreH3 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) (PreH4 : (p <= i)) (PreH5 : ((q + 1) <= j)) (PreH6 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH7 : ((0 : Int) <= p)) (PreH8 : (p <= q)) (PreH9 : (q < r)) (PreH10 : ((r + 1) <= INT_MAX)) ,
  (intArray.seg arr p i l4)
  ** (intArray.seg arr i (q + 1) l1)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg arr j (r + 1) l2)
  ** (intArray.seg ret p k l3)
  ** (intArray.seg ret k (r + 1) l6)
|--
  EX l1_2 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4_2 : (List Int), EX l5_2 : (List Int), EX l6_2 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1_2) (l2_2) (l3_2)) X) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= q) ” &&
  “ (q < r) ” &&
  “ ((r + 1) <= INT_MAX) ” &&
  “ (p <= i) ” &&
  “ ((q + 1) <= j) ” &&
  “ (k = ((p + (i - p)) + (j - (q + 1)))) ” &&
  “ (j = (r + 1)) ”
  &&  (intArray.seg arr p i l4_2)
  ** (intArray.seg arr i (q + 1) l1_2)
  ** (intArray.seg arr (q + 1) j l5_2)
  ** (intArray.seg arr j (r + 1) l2_2)
  ** (intArray.seg ret p k l3_2)
  ** (intArray.seg ret k (r + 1) l6_2)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (p : Int) (q : Int) (r : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (j >= (r + 1))) (PreH2 : (i < (q + 1))) (PreH3 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) (PreH4 : (p <= i)) (PreH5 : ((q + 1) <= j)) (PreH6 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH7 : ((0 : Int) <= p)) (PreH8 : (p <= q)) (PreH9 : (q < r)) (PreH10 : ((r + 1) <= INT_MAX)) ,
  TT && emp 
|--
  “ (j = (r + 1)) ”
  &&  emp
)

noncomputable def merge_entail_wit_3_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (p : Int) (q : Int) (r : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (j >= (r + 1))) (PreH2 : (i < (q + 1))) (PreH3 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) (PreH4 : (p <= i)) (PreH5 : ((q + 1) <= j)) (PreH6 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH7 : ((0 : Int) <= p)) (PreH8 : (p <= q)) (PreH9 : (q < r)) (PreH10 : ((r + 1) <= INT_MAX)) ,
  (j = (r + 1))

noncomputable def merge_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (ret : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (l6 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (i < (q + 1))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) (PreH3 : ((0 : Int) <= p)) (PreH4 : (p <= q)) (PreH5 : (q < r)) (PreH6 : ((r + 1) <= INT_MAX)) (PreH7 : (p <= i)) (PreH8 : ((q + 1) <= j)) (PreH9 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH10 : (j = (r + 1))) ,
  (intArray.seg ret k (r + 1) ((@replace_Znth Int) ((k - k)) ((Znth (i - i) l1 (0 : Int))) (l6)))
  ** (intArray.seg arr i (q + 1) l1)
  ** (intArray.seg arr p i l4)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg arr j (r + 1) l2)
  ** (intArray.seg ret p k l3)
|--
  (EX l1_2 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4_2 : (List Int), EX l5_2 : (List Int), EX l6_2 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1_2) (l2_2) (l3_2)) X) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= q) ” &&
  “ (q < r) ” &&
  “ ((r + 1) <= INT_MAX) ” &&
  “ (p <= (i + 1)) ” &&
  “ ((q + 1) <= j) ” &&
  “ ((k + 1) = ((p + ((i + 1) - p)) + (j - (q + 1)))) ” &&
  “ ((i + 1) = (q + 1)) ”
  &&  (intArray.seg arr p (i + 1) l4_2)
  ** (intArray.seg arr (i + 1) (q + 1) l1_2)
  ** (intArray.seg arr (q + 1) j l5_2)
  ** (intArray.seg arr j (r + 1) l2_2)
  ** (intArray.seg ret p (k + 1) l3_2)
  ** (intArray.seg ret (k + 1) (r + 1) l6_2))
  ||
  (EX l1_2 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4_2 : (List Int), EX l5_2 : (List Int), EX l6_2 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1_2) (l2_2) (l3_2)) X) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= q) ” &&
  “ (q < r) ” &&
  “ ((r + 1) <= INT_MAX) ” &&
  “ (p <= (i + 1)) ” &&
  “ ((q + 1) <= j) ” &&
  “ ((k + 1) = ((p + ((i + 1) - p)) + (j - (q + 1)))) ” &&
  “ (j = (r + 1)) ”
  &&  (intArray.seg arr p (i + 1) l4_2)
  ** (intArray.seg arr (i + 1) (q + 1) l1_2)
  ** (intArray.seg arr (q + 1) j l5_2)
  ** (intArray.seg arr j (r + 1) l2_2)
  ** (intArray.seg ret p (k + 1) l3_2)
  ** (intArray.seg ret (k + 1) (r + 1) l6_2))

noncomputable def merge_entail_wit_5_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (ret : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (l6 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (i >= (q + 1))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) (PreH3 : ((0 : Int) <= p)) (PreH4 : (p <= q)) (PreH5 : (q < r)) (PreH6 : ((r + 1) <= INT_MAX)) (PreH7 : (p <= i)) (PreH8 : ((q + 1) <= j)) (PreH9 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH10 : (i = (q + 1))) ,
  (intArray.seg arr p i l4)
  ** (intArray.seg arr i (q + 1) l1)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg arr j (r + 1) l2)
  ** (intArray.seg ret p k l3)
  ** (intArray.seg ret k (r + 1) l6)
|--
  EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4_2 : (List Int), EX l5_2 : (List Int), EX l6_2 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel ((@List.nil Int)) (l2_2) (l3_2)) X) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= q) ” &&
  “ (q < r) ” &&
  “ ((r + 1) <= INT_MAX) ” &&
  “ (p <= i) ” &&
  “ ((q + 1) <= j) ” &&
  “ (k = ((p + (i - p)) + (j - (q + 1)))) ” &&
  “ (i = (q + 1)) ”
  &&  (intArray.seg arr p i l4_2)
  ** (intArray.seg arr (q + 1) j l5_2)
  ** (intArray.seg arr j (r + 1) l2_2)
  ** (intArray.seg ret p k l3_2)
  ** (intArray.seg ret k (r + 1) l6_2)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (i >= (q + 1))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) (PreH3 : ((0 : Int) <= p)) (PreH4 : (p <= q)) (PreH5 : (q < r)) (PreH6 : ((r + 1) <= INT_MAX)) (PreH7 : (p <= i)) (PreH8 : ((q + 1) <= j)) (PreH9 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH10 : (i = (q + 1))) ,
  (intArray.seg arr i (q + 1) l1)
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel ((@List.nil Int)) (l2) (l3)) X) ”
  &&  emp
)

noncomputable def merge_entail_wit_5_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (i >= (q + 1))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) (PreH3 : ((0 : Int) <= p)) (PreH4 : (p <= q)) (PreH5 : (q < r)) (PreH6 : ((r + 1) <= INT_MAX)) (PreH7 : (p <= i)) (PreH8 : ((q + 1) <= j)) (PreH9 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH10 : (i = (q + 1))) ,
  (intArray.seg arr i (q + 1) l1)
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel ((@List.nil Int)) (l2) (l3)) X) ”

noncomputable def merge_entail_wit_5_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (i >= (q + 1))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) (PreH3 : ((0 : Int) <= p)) (PreH4 : (p <= q)) (PreH5 : (q < r)) (PreH6 : ((r + 1) <= INT_MAX)) (PreH7 : (p <= i)) (PreH8 : ((q + 1) <= j)) (PreH9 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH10 : (i = (q + 1))) ,
  (intArray.seg arr i (q + 1) l1)
|--
  TT && emp 

noncomputable def merge_entail_wit_5_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (ret : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (l6 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (i >= (q + 1))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) (PreH3 : ((0 : Int) <= p)) (PreH4 : (p <= q)) (PreH5 : (q < r)) (PreH6 : ((r + 1) <= INT_MAX)) (PreH7 : (p <= i)) (PreH8 : ((q + 1) <= j)) (PreH9 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH10 : (j = (r + 1))) ,
  (intArray.seg arr p i l4)
  ** (intArray.seg arr i (q + 1) l1)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg arr j (r + 1) l2)
  ** (intArray.seg ret p k l3)
  ** (intArray.seg ret k (r + 1) l6)
|--
  EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4_2 : (List Int), EX l5_2 : (List Int), EX l6_2 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel ((@List.nil Int)) (l2_2) (l3_2)) X) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= q) ” &&
  “ (q < r) ” &&
  “ ((r + 1) <= INT_MAX) ” &&
  “ (p <= i) ” &&
  “ ((q + 1) <= j) ” &&
  “ (k = ((p + (i - p)) + (j - (q + 1)))) ” &&
  “ (i = (q + 1)) ”
  &&  (intArray.seg arr p i l4_2)
  ** (intArray.seg arr (q + 1) j l5_2)
  ** (intArray.seg arr j (r + 1) l2_2)
  ** (intArray.seg ret p k l3_2)
  ** (intArray.seg ret k (r + 1) l6_2)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (i >= (q + 1))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) (PreH3 : ((0 : Int) <= p)) (PreH4 : (p <= q)) (PreH5 : (q < r)) (PreH6 : ((r + 1) <= INT_MAX)) (PreH7 : (p <= i)) (PreH8 : ((q + 1) <= j)) (PreH9 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH10 : (j = (r + 1))) ,
  (intArray.seg arr i (q + 1) l1)
|--
  “ (i = (q + 1)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel ((@List.nil Int)) (l2) (l3)) X) ”
  &&  emp
)

noncomputable def merge_entail_wit_5_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (i >= (q + 1))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) (PreH3 : ((0 : Int) <= p)) (PreH4 : (p <= q)) (PreH5 : (q < r)) (PreH6 : ((r + 1) <= INT_MAX)) (PreH7 : (p <= i)) (PreH8 : ((q + 1) <= j)) (PreH9 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH10 : (j = (r + 1))) ,
  (intArray.seg arr i (q + 1) l1)
|--
  “ (i = (q + 1)) ”

noncomputable def merge_entail_wit_5_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (i >= (q + 1))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) (PreH3 : ((0 : Int) <= p)) (PreH4 : (p <= q)) (PreH5 : (q < r)) (PreH6 : ((r + 1) <= INT_MAX)) (PreH7 : (p <= i)) (PreH8 : ((q + 1) <= j)) (PreH9 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH10 : (j = (r + 1))) ,
  (intArray.seg arr i (q + 1) l1)
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel ((@List.nil Int)) (l2) (l3)) X) ”

noncomputable def merge_entail_wit_5_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (i >= (q + 1))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) (PreH3 : ((0 : Int) <= p)) (PreH4 : (p <= q)) (PreH5 : (q < r)) (PreH6 : ((r + 1) <= INT_MAX)) (PreH7 : (p <= i)) (PreH8 : ((q + 1) <= j)) (PreH9 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH10 : (j = (r + 1))) ,
  (intArray.seg arr i (q + 1) l1)
|--
  TT && emp 

noncomputable def merge_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (ret : Int) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (l6 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (j < (r + 1))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel ((@List.nil Int)) (l2) (l3)) X)) (PreH3 : ((0 : Int) <= p)) (PreH4 : (p <= q)) (PreH5 : (q < r)) (PreH6 : ((r + 1) <= INT_MAX)) (PreH7 : (p <= i)) (PreH8 : ((q + 1) <= j)) (PreH9 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH10 : (i = (q + 1))) ,
  (intArray.seg ret k (r + 1) ((@replace_Znth Int) ((k - k)) ((Znth (j - j) l2 (0 : Int))) (l6)))
  ** (intArray.seg arr j (r + 1) l2)
  ** (intArray.seg arr p i l4)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg ret p k l3)
|--
  EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4_2 : (List Int), EX l5_2 : (List Int), EX l6_2 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel ((@List.nil Int)) (l2_2) (l3_2)) X) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= q) ” &&
  “ (q < r) ” &&
  “ ((r + 1) <= INT_MAX) ” &&
  “ (p <= i) ” &&
  “ ((q + 1) <= (j + 1)) ” &&
  “ ((k + 1) = ((p + (i - p)) + ((j + 1) - (q + 1)))) ” &&
  “ (i = (q + 1)) ”
  &&  (intArray.seg arr p i l4_2)
  ** (intArray.seg arr (q + 1) (j + 1) l5_2)
  ** (intArray.seg arr (j + 1) (r + 1) l2_2)
  ** (intArray.seg ret p (k + 1) l3_2)
  ** (intArray.seg ret (k + 1) (r + 1) l6_2)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (ret : Int) (l2 : (List Int)) (l3 : (List Int)) (l5 : (List Int)) (l6 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (j < (r + 1))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel ((@List.nil Int)) (l2) (l3)) X)) (PreH3 : ((0 : Int) <= p)) (PreH4 : (p <= q)) (PreH5 : (q < r)) (PreH6 : ((r + 1) <= INT_MAX)) (PreH7 : (p <= i)) (PreH8 : ((q + 1) <= j)) (PreH9 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH10 : (i = (q + 1))) ,
  (intArray.seg ret k (r + 1) ((@replace_Znth Int) ((k - k)) ((Znth (j - j) l2 (0 : Int))) (l6)))
  ** (intArray.seg arr j (r + 1) l2)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg ret p k l3)
|--
  EX l2_2 : (List Int), EX l3_2 : (List Int), EX l5_2 : (List Int), EX l6_2 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel ((@List.nil Int)) (l2_2) (l3_2)) X) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= q) ” &&
  “ (q < r) ” &&
  “ ((r + 1) <= INT_MAX) ” &&
  “ (p <= i) ” &&
  “ ((q + 1) <= (j + 1)) ” &&
  “ ((k + 1) = ((p + (i - p)) + ((j + 1) - (q + 1)))) ” &&
  “ (i = (q + 1)) ”
  &&  (intArray.seg arr (q + 1) (j + 1) l5_2)
  ** (intArray.seg arr (j + 1) (r + 1) l2_2)
  ** (intArray.seg ret p (k + 1) l3_2)
  ** (intArray.seg ret (k + 1) (r + 1) l6_2)
)

noncomputable def merge_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (ret : Int) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (l6 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (j >= (r + 1))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel ((@List.nil Int)) (l2) (l3)) X)) (PreH3 : ((0 : Int) <= p)) (PreH4 : (p <= q)) (PreH5 : (q < r)) (PreH6 : ((r + 1) <= INT_MAX)) (PreH7 : (p <= i)) (PreH8 : ((q + 1) <= j)) (PreH9 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH10 : (i = (q + 1))) ,
  (intArray.seg arr p i l4)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg arr j (r + 1) l2)
  ** (intArray.seg ret p k l3)
  ** (intArray.seg ret k (r + 1) l6)
|--
  EX s3 : (List Int), EX l1 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  Unit) _ (List Int)) (s3)) X) ”
  &&  (intArray.seg arr p (r + 1) l1)
  ** (intArray.seg ret p (r + 1) s3)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (ret : Int) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (l6 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (j >= (r + 1))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel ((@List.nil Int)) (l2) (l3)) X)) (PreH3 : ((0 : Int) <= p)) (PreH4 : (p <= q)) (PreH5 : (q < r)) (PreH6 : ((r + 1) <= INT_MAX)) (PreH7 : (p <= i)) (PreH8 : ((q + 1) <= j)) (PreH9 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH10 : (i = (q + 1))) ,
  (intArray.seg arr p i l4)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg arr j (r + 1) l2)
  ** (intArray.seg ret p k l3)
  ** (intArray.seg ret k (r + 1) l6)
|--
  EX s3 : (List Int), EX l1 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  Unit) _ (List Int)) (s3)) X) ”
  &&  (intArray.seg arr p (r + 1) l1)
  ** (intArray.seg ret p (r + 1) s3)
)

noncomputable def merge_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (ret : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (l6 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (j < (r + 1))) (PreH2 : (i < (q + 1))) (PreH3 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) (PreH4 : (p <= i)) (PreH5 : ((q + 1) <= j)) (PreH6 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH7 : ((0 : Int) <= p)) (PreH8 : (p <= q)) (PreH9 : (q < r)) (PreH10 : ((r + 1) <= INT_MAX)) ,
  (intArray.seg arr p i l4)
  ** (intArray.seg arr i (q + 1) l1)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg arr j (r + 1) l2)
  ** (intArray.seg ret p k l3)
  ** (intArray.seg ret k (r + 1) l6)
|--
  “ (j < (r + 1)) ” &&
  “ (i < (q + 1)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X) ” &&
  “ (p <= i) ” &&
  “ ((q + 1) <= j) ” &&
  “ (k = ((p + (i - p)) + (j - (q + 1)))) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= q) ” &&
  “ (q < r) ” &&
  “ ((r + 1) <= INT_MAX) ”
  &&  (((arr + (i * sizeof(INT)))) # Int |-> ((Znth (i - i) l1 (0 : Int))))
  ** (intArray.missing_i arr i i (q + 1) l1)
  ** (intArray.seg arr p i l4)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg arr j (r + 1) l2)
  ** (intArray.seg ret p k l3)
  ** (intArray.seg ret k (r + 1) l6)

noncomputable def merge_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (ret : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (l6 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (j < (r + 1))) (PreH2 : (i < (q + 1))) (PreH3 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) (PreH4 : (p <= i)) (PreH5 : ((q + 1) <= j)) (PreH6 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH7 : ((0 : Int) <= p)) (PreH8 : (p <= q)) (PreH9 : (q < r)) (PreH10 : ((r + 1) <= INT_MAX)) ,
  (intArray.seg arr i (q + 1) l1)
  ** (intArray.seg arr p i l4)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg arr j (r + 1) l2)
  ** (intArray.seg ret p k l3)
  ** (intArray.seg ret k (r + 1) l6)
|--
  “ (j < (r + 1)) ” &&
  “ (i < (q + 1)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X) ” &&
  “ (p <= i) ” &&
  “ ((q + 1) <= j) ” &&
  “ (k = ((p + (i - p)) + (j - (q + 1)))) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= q) ” &&
  “ (q < r) ” &&
  “ ((r + 1) <= INT_MAX) ”
  &&  (((arr + (j * sizeof(INT)))) # Int |-> ((Znth (j - j) l2 (0 : Int))))
  ** (intArray.missing_i arr j j (r + 1) l2)
  ** (intArray.seg arr i (q + 1) l1)
  ** (intArray.seg arr p i l4)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg ret p k l3)
  ** (intArray.seg ret k (r + 1) l6)

noncomputable def merge_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (ret : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (l6 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : ((Znth (i - i) l1 (0 : Int)) <= (Znth (j - j) l2 (0 : Int)))) (PreH2 : (j < (r + 1))) (PreH3 : (i < (q + 1))) (PreH4 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) (PreH5 : (p <= i)) (PreH6 : ((q + 1) <= j)) (PreH7 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH8 : ((0 : Int) <= p)) (PreH9 : (p <= q)) (PreH10 : (q < r)) (PreH11 : ((r + 1) <= INT_MAX)) ,
  (intArray.seg arr j (r + 1) l2)
  ** (intArray.seg arr i (q + 1) l1)
  ** (intArray.seg arr p i l4)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg ret p k l3)
  ** (intArray.seg ret k (r + 1) l6)
|--
  “ ((Znth (i - i) l1 (0 : Int)) <= (Znth (j - j) l2 (0 : Int))) ” &&
  “ (j < (r + 1)) ” &&
  “ (i < (q + 1)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X) ” &&
  “ (p <= i) ” &&
  “ ((q + 1) <= j) ” &&
  “ (k = ((p + (i - p)) + (j - (q + 1)))) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= q) ” &&
  “ (q < r) ” &&
  “ ((r + 1) <= INT_MAX) ”
  &&  (((arr + (i * sizeof(INT)))) # Int |-> ((Znth (i - i) l1 (0 : Int))))
  ** (intArray.missing_i arr i i (q + 1) l1)
  ** (intArray.seg arr j (r + 1) l2)
  ** (intArray.seg arr p i l4)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg ret p k l3)
  ** (intArray.seg ret k (r + 1) l6)

noncomputable def merge_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (ret : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (l6 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : ((Znth (i - i) l1 (0 : Int)) <= (Znth (j - j) l2 (0 : Int)))) (PreH2 : (j < (r + 1))) (PreH3 : (i < (q + 1))) (PreH4 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) (PreH5 : (p <= i)) (PreH6 : ((q + 1) <= j)) (PreH7 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH8 : ((0 : Int) <= p)) (PreH9 : (p <= q)) (PreH10 : (q < r)) (PreH11 : ((r + 1) <= INT_MAX)) ,
  (intArray.seg arr i (q + 1) l1)
  ** (intArray.seg arr j (r + 1) l2)
  ** (intArray.seg arr p i l4)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg ret p k l3)
  ** (intArray.seg ret k (r + 1) l6)
|--
  “ ((Znth (i - i) l1 (0 : Int)) <= (Znth (j - j) l2 (0 : Int))) ” &&
  “ (j < (r + 1)) ” &&
  “ (i < (q + 1)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X) ” &&
  “ (p <= i) ” &&
  “ ((q + 1) <= j) ” &&
  “ (k = ((p + (i - p)) + (j - (q + 1)))) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= q) ” &&
  “ (q < r) ” &&
  “ ((r + 1) <= INT_MAX) ”
  &&  (((ret + (k * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ret k k (r + 1) l6)
  ** (intArray.seg arr i (q + 1) l1)
  ** (intArray.seg arr j (r + 1) l2)
  ** (intArray.seg arr p i l4)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg ret p k l3)

noncomputable def merge_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (ret : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (l6 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : ((Znth (i - i) l1 (0 : Int)) > (Znth (j - j) l2 (0 : Int)))) (PreH2 : (j < (r + 1))) (PreH3 : (i < (q + 1))) (PreH4 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) (PreH5 : (p <= i)) (PreH6 : ((q + 1) <= j)) (PreH7 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH8 : ((0 : Int) <= p)) (PreH9 : (p <= q)) (PreH10 : (q < r)) (PreH11 : ((r + 1) <= INT_MAX)) ,
  (intArray.seg arr j (r + 1) l2)
  ** (intArray.seg arr i (q + 1) l1)
  ** (intArray.seg arr p i l4)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg ret p k l3)
  ** (intArray.seg ret k (r + 1) l6)
|--
  “ ((Znth (i - i) l1 (0 : Int)) > (Znth (j - j) l2 (0 : Int))) ” &&
  “ (j < (r + 1)) ” &&
  “ (i < (q + 1)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X) ” &&
  “ (p <= i) ” &&
  “ ((q + 1) <= j) ” &&
  “ (k = ((p + (i - p)) + (j - (q + 1)))) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= q) ” &&
  “ (q < r) ” &&
  “ ((r + 1) <= INT_MAX) ”
  &&  (((arr + (j * sizeof(INT)))) # Int |-> ((Znth (j - j) l2 (0 : Int))))
  ** (intArray.missing_i arr j j (r + 1) l2)
  ** (intArray.seg arr i (q + 1) l1)
  ** (intArray.seg arr p i l4)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg ret p k l3)
  ** (intArray.seg ret k (r + 1) l6)

noncomputable def merge_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (ret : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (l6 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : ((Znth (i - i) l1 (0 : Int)) > (Znth (j - j) l2 (0 : Int)))) (PreH2 : (j < (r + 1))) (PreH3 : (i < (q + 1))) (PreH4 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) (PreH5 : (p <= i)) (PreH6 : ((q + 1) <= j)) (PreH7 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH8 : ((0 : Int) <= p)) (PreH9 : (p <= q)) (PreH10 : (q < r)) (PreH11 : ((r + 1) <= INT_MAX)) ,
  (intArray.seg arr j (r + 1) l2)
  ** (intArray.seg arr i (q + 1) l1)
  ** (intArray.seg arr p i l4)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg ret p k l3)
  ** (intArray.seg ret k (r + 1) l6)
|--
  “ ((Znth (i - i) l1 (0 : Int)) > (Znth (j - j) l2 (0 : Int))) ” &&
  “ (j < (r + 1)) ” &&
  “ (i < (q + 1)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X) ” &&
  “ (p <= i) ” &&
  “ ((q + 1) <= j) ” &&
  “ (k = ((p + (i - p)) + (j - (q + 1)))) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= q) ” &&
  “ (q < r) ” &&
  “ ((r + 1) <= INT_MAX) ”
  &&  (((ret + (k * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ret k k (r + 1) l6)
  ** (intArray.seg arr j (r + 1) l2)
  ** (intArray.seg arr i (q + 1) l1)
  ** (intArray.seg arr p i l4)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg ret p k l3)

noncomputable def merge_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (ret : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (l6 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (i < (q + 1))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) (PreH3 : ((0 : Int) <= p)) (PreH4 : (p <= q)) (PreH5 : (q < r)) (PreH6 : ((r + 1) <= INT_MAX)) (PreH7 : (p <= i)) (PreH8 : ((q + 1) <= j)) (PreH9 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH10 : (j = (r + 1))) ,
  (intArray.seg arr p i l4)
  ** (intArray.seg arr i (q + 1) l1)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg arr j (r + 1) l2)
  ** (intArray.seg ret p k l3)
  ** (intArray.seg ret k (r + 1) l6)
|--
  “ (i < (q + 1)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= q) ” &&
  “ (q < r) ” &&
  “ ((r + 1) <= INT_MAX) ” &&
  “ (p <= i) ” &&
  “ ((q + 1) <= j) ” &&
  “ (k = ((p + (i - p)) + (j - (q + 1)))) ” &&
  “ (j = (r + 1)) ”
  &&  (((arr + (i * sizeof(INT)))) # Int |-> ((Znth (i - i) l1 (0 : Int))))
  ** (intArray.missing_i arr i i (q + 1) l1)
  ** (intArray.seg arr p i l4)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg arr j (r + 1) l2)
  ** (intArray.seg ret p k l3)
  ** (intArray.seg ret k (r + 1) l6)

noncomputable def merge_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (ret : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (l6 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (i < (q + 1))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) (PreH3 : ((0 : Int) <= p)) (PreH4 : (p <= q)) (PreH5 : (q < r)) (PreH6 : ((r + 1) <= INT_MAX)) (PreH7 : (p <= i)) (PreH8 : ((q + 1) <= j)) (PreH9 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH10 : (j = (r + 1))) ,
  (intArray.seg arr i (q + 1) l1)
  ** (intArray.seg arr p i l4)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg arr j (r + 1) l2)
  ** (intArray.seg ret p k l3)
  ** (intArray.seg ret k (r + 1) l6)
|--
  “ (i < (q + 1)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= q) ” &&
  “ (q < r) ” &&
  “ ((r + 1) <= INT_MAX) ” &&
  “ (p <= i) ” &&
  “ ((q + 1) <= j) ” &&
  “ (k = ((p + (i - p)) + (j - (q + 1)))) ” &&
  “ (j = (r + 1)) ”
  &&  (((ret + (k * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ret k k (r + 1) l6)
  ** (intArray.seg arr i (q + 1) l1)
  ** (intArray.seg arr p i l4)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg arr j (r + 1) l2)
  ** (intArray.seg ret p k l3)

noncomputable def merge_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (ret : Int) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (l6 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (j < (r + 1))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel ((@List.nil Int)) (l2) (l3)) X)) (PreH3 : ((0 : Int) <= p)) (PreH4 : (p <= q)) (PreH5 : (q < r)) (PreH6 : ((r + 1) <= INT_MAX)) (PreH7 : (p <= i)) (PreH8 : ((q + 1) <= j)) (PreH9 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH10 : (i = (q + 1))) ,
  (intArray.seg arr p i l4)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg arr j (r + 1) l2)
  ** (intArray.seg ret p k l3)
  ** (intArray.seg ret k (r + 1) l6)
|--
  “ (j < (r + 1)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel ((@List.nil Int)) (l2) (l3)) X) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= q) ” &&
  “ (q < r) ” &&
  “ ((r + 1) <= INT_MAX) ” &&
  “ (p <= i) ” &&
  “ ((q + 1) <= j) ” &&
  “ (k = ((p + (i - p)) + (j - (q + 1)))) ” &&
  “ (i = (q + 1)) ”
  &&  (((arr + (j * sizeof(INT)))) # Int |-> ((Znth (j - j) l2 (0 : Int))))
  ** (intArray.missing_i arr j j (r + 1) l2)
  ** (intArray.seg arr p i l4)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg ret p k l3)
  ** (intArray.seg ret k (r + 1) l6)

noncomputable def merge_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (p : Int) (q : Int) (r : Int) (ret : Int) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (l6 : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (j < (r + 1))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel ((@List.nil Int)) (l2) (l3)) X)) (PreH3 : ((0 : Int) <= p)) (PreH4 : (p <= q)) (PreH5 : (q < r)) (PreH6 : ((r + 1) <= INT_MAX)) (PreH7 : (p <= i)) (PreH8 : ((q + 1) <= j)) (PreH9 : (k = ((p + (i - p)) + (j - (q + 1))))) (PreH10 : (i = (q + 1))) ,
  (intArray.seg arr j (r + 1) l2)
  ** (intArray.seg arr p i l4)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg ret p k l3)
  ** (intArray.seg ret k (r + 1) l6)
|--
  “ (j < (r + 1)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel ((@List.nil Int)) (l2) (l3)) X) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= q) ” &&
  “ (q < r) ” &&
  “ ((r + 1) <= INT_MAX) ” &&
  “ (p <= i) ” &&
  “ ((q + 1) <= j) ” &&
  “ (k = ((p + (i - p)) + (j - (q + 1)))) ” &&
  “ (i = (q + 1)) ”
  &&  (((ret + (k * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ret k k (r + 1) l6)
  ** (intArray.seg arr j (r + 1) l2)
  ** (intArray.seg arr p i l4)
  ** (intArray.seg arr (q + 1) j l5)
  ** (intArray.seg ret p k l3)

noncomputable def mergeSort_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (s1 : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (l : Int) (r : Int) (ret : Int) ,
forall (PreH1 : (l < r)) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (gmergesortrec (s1)) X)) (PreH3 : ((0 : Int) <= l)) (PreH4 : (l <= r)) (PreH5 : ((r + 1) <= INT_MAX)) ,
  ((( &( "m" ) )) # Int |->_)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** (intArray.seg arr l (r + 1) s1)
  ** (intArray.seg ret l (r + 1) s1)
|--
  “ ((l + (Z.quot (r - l) 2)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (l + (Z.quot (r - l) 2))) ”
) ∨
(
forall (s1 : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (l : Int) (r : Int) (ret : Int) ,
forall (PreH1 : (l < r)) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (gmergesortrec (s1)) X)) (PreH3 : ((0 : Int) <= l)) (PreH4 : (l <= r)) (PreH5 : ((r + 1) <= INT_MAX)) ,
  ((( &( "m" ) )) # Int |->_)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** (intArray.seg arr l (r + 1) s1)
  ** (intArray.seg ret l (r + 1) s1)
|--
  “ ((l + (Z.quot (r - l) 2)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (l + (Z.quot (r - l) 2))) ”
)

noncomputable def mergeSort_safety_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (s1 : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (l : Int) (r : Int) (ret : Int) ,
forall (PreH1 : (l < r)) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (gmergesortrec (s1)) X)) (PreH3 : ((0 : Int) <= l)) (PreH4 : (l <= r)) (PreH5 : ((r + 1) <= INT_MAX)) ,
  ((( &( "m" ) )) # Int |->_)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** (intArray.seg arr l (r + 1) s1)
  ** (intArray.seg ret l (r + 1) s1)
|--
  “ ((l + (Z.quot (r - l) 2)) <= INT_MAX) ”

noncomputable def mergeSort_safety_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (s1 : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (l : Int) (r : Int) (ret : Int) ,
forall (PreH1 : (l < r)) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (gmergesortrec (s1)) X)) (PreH3 : ((0 : Int) <= l)) (PreH4 : (l <= r)) (PreH5 : ((r + 1) <= INT_MAX)) ,
  ((( &( "m" ) )) # Int |->_)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** (intArray.seg arr l (r + 1) s1)
  ** (intArray.seg ret l (r + 1) s1)
|--
  “ ((INT_MIN) <= (l + (Z.quot (r - l) 2))) ”

noncomputable def mergeSort_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (s1 : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (l : Int) (r : Int) (ret : Int) ,
forall (PreH1 : (l < r)) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (gmergesortrec (s1)) X)) (PreH3 : ((0 : Int) <= l)) (PreH4 : (l <= r)) (PreH5 : ((r + 1) <= INT_MAX)) ,
  ((( &( "m" ) )) # Int |->_)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** (intArray.seg arr l (r + 1) s1)
  ** (intArray.seg ret l (r + 1) s1)
|--
  “ (((r - l) ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def mergeSort_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (s1 : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (l : Int) (r : Int) (ret : Int) ,
forall (PreH1 : (l < r)) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (gmergesortrec (s1)) X)) (PreH3 : ((0 : Int) <= l)) (PreH4 : (l <= r)) (PreH5 : ((r + 1) <= INT_MAX)) ,
  ((( &( "m" ) )) # Int |->_)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** (intArray.seg arr l (r + 1) s1)
  ** (intArray.seg ret l (r + 1) s1)
|--
  “ ((r - l) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (r - l)) ”

noncomputable def mergeSort_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (s1 : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (l : Int) (r : Int) (ret : Int) ,
forall (PreH1 : (l < r)) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (gmergesortrec (s1)) X)) (PreH3 : ((0 : Int) <= l)) (PreH4 : (l <= r)) (PreH5 : ((r + 1) <= INT_MAX)) ,
  ((( &( "m" ) )) # Int |->_)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** (intArray.seg arr l (r + 1) s1)
  ** (intArray.seg ret l (r + 1) s1)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def mergeSort_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (l : Int) (r : Int) (ret : Int) (m : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ (List Int) (List Int)) ((gmergesortrec (l2))) ((mergesortrec_loc2 (l1)))) X)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= r)) (PreH4 : ((r + 1) <= INT_MAX)) (PreH5 : (l < r)) (PreH6 : (l <= m)) (PreH7 : (m < r)) ,
  ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** (intArray.seg arr l (m + 1) l1)
  ** ((( &( "r" ) )) # Int |-> (r))
  ** (intArray.seg arr (m + 1) (r + 1) l2)
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** (intArray.seg ret l (m + 1) l3)
  ** (intArray.seg ret (m + 1) (r + 1) l2)
|--
  “ ((m + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (m + 1)) ”

noncomputable def mergeSort_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (l : Int) (r : Int) (ret : Int) (m : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ (List Int) (List Int)) ((gmergesortrec (l2))) ((mergesortrec_loc2 (l1)))) X)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= r)) (PreH4 : ((r + 1) <= INT_MAX)) (PreH5 : (l < r)) (PreH6 : (l <= m)) (PreH7 : (m < r)) ,
  ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** (intArray.seg arr l (m + 1) l1)
  ** ((( &( "r" ) )) # Int |-> (r))
  ** (intArray.seg arr (m + 1) (r + 1) l2)
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** (intArray.seg ret l (m + 1) l3)
  ** (intArray.seg ret (m + 1) (r + 1) l2)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def mergeSort_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (s1 : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (l : Int) (r : Int) (ret : Int) ,
forall (PreH1 : (l < r)) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (gmergesortrec (s1)) X)) (PreH3 : ((0 : Int) <= l)) (PreH4 : (l <= r)) (PreH5 : ((r + 1) <= INT_MAX)) ,
  (intArray.seg arr l (r + 1) s1)
  ** (intArray.seg ret l (r + 1) s1)
|--
  EX l1 : (List Int), EX l2 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ (List Int) (List Int)) ((gmergesortrec (l1))) ((gmergesortrec_loc1 (l2)))) X) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l <= r) ” &&
  “ ((r + 1) <= INT_MAX) ” &&
  “ (l < r) ” &&
  “ (l <= (l + (Z.quot (r - l) 2))) ” &&
  “ ((l + (Z.quot (r - l) 2)) < r) ”
  &&  (intArray.seg arr l ((l + (Z.quot (r - l) 2)) + 1) l1)
  ** (intArray.seg arr ((l + (Z.quot (r - l) 2)) + 1) (r + 1) l2)
  ** (intArray.seg ret l ((l + (Z.quot (r - l) 2)) + 1) l1)
  ** (intArray.seg ret ((l + (Z.quot (r - l) 2)) + 1) (r + 1) l2)
) ∨
(
forall (s1 : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (l : Int) (r : Int) (ret : Int) ,
forall (PreH1 : (l < r)) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (gmergesortrec (s1)) X)) (PreH3 : ((0 : Int) <= l)) (PreH4 : (l <= r)) (PreH5 : ((r + 1) <= INT_MAX)) ,
  (intArray.seg arr l (r + 1) s1)
  ** (intArray.seg ret l (r + 1) s1)
|--
  EX l1 : (List Int), EX l2 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ (List Int) (List Int)) ((gmergesortrec (l1))) ((gmergesortrec_loc1 (l2)))) X) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l <= r) ” &&
  “ ((r + 1) <= INT_MAX) ” &&
  “ (l < r) ” &&
  “ (l <= (l + (Z.quot (r - l) 2))) ” &&
  “ ((l + (Z.quot (r - l) 2)) < r) ”
  &&  (intArray.seg arr l ((l + (Z.quot (r - l) 2)) + 1) l1)
  ** (intArray.seg arr ((l + (Z.quot (r - l) 2)) + 1) (r + 1) l2)
  ** (intArray.seg ret l ((l + (Z.quot (r - l) 2)) + 1) l1)
  ** (intArray.seg ret ((l + (Z.quot (r - l) 2)) + 1) (r + 1) l2)
)

noncomputable def mergeSort_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (l : Int) (r : Int) (ret : Int) (l2 : (List Int)) (m : Int) (l1 : (List Int)) (l2_2 : (List Int)) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@applyf (List Int) ( MonadLib.StateRelMonad.M  Unit (List Int))) ((gmergesortrec_loc1 (l2))) (l1)) X)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= r)) (PreH4 : ((r + 1) <= INT_MAX)) (PreH5 : (l < r)) (PreH6 : (l <= m)) (PreH7 : (m < r)) ,
  (intArray.seg ret l (m + 1) l2_2)
  ** (intArray.seg arr l (m + 1) l1)
  ** (intArray.seg arr (m + 1) (r + 1) l2)
  ** (intArray.seg ret (m + 1) (r + 1) l2)
|--
  EX l1_2 : (List Int), EX l2_3 : (List Int), EX l3 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ (List Int) (List Int)) ((gmergesortrec (l2_3))) ((mergesortrec_loc2 (l1_2)))) X) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l <= r) ” &&
  “ ((r + 1) <= INT_MAX) ” &&
  “ (l < r) ” &&
  “ (l <= m) ” &&
  “ (m < r) ”
  &&  (intArray.seg arr l (m + 1) l1_2)
  ** (intArray.seg arr (m + 1) (r + 1) l2_3)
  ** (intArray.seg ret l (m + 1) l3)
  ** (intArray.seg ret (m + 1) (r + 1) l2_3)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (l : Int) (r : Int) (l2 : (List Int)) (m : Int) (l1 : (List Int)) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@applyf (List Int) ( MonadLib.StateRelMonad.M  Unit (List Int))) ((gmergesortrec_loc1 (l2))) (l1)) X)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= r)) (PreH4 : ((r + 1) <= INT_MAX)) (PreH5 : (l < r)) (PreH6 : (l <= m)) (PreH7 : (m < r)) ,
  TT && emp 
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ (List Int) (List Int)) ((gmergesortrec (l2))) ((mergesortrec_loc2 (l1)))) X) ”
  &&  emp
)

noncomputable def mergeSort_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l : Int) (r : Int) (l2 : (List Int)) (m : Int) (l1 : (List Int)) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@applyf (List Int) ( MonadLib.StateRelMonad.M  Unit (List Int))) ((gmergesortrec_loc1 (l2))) (l1)) X)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= r)) (PreH4 : ((r + 1) <= INT_MAX)) (PreH5 : (l < r)) (PreH6 : (l <= m)) (PreH7 : (m < r)) ,
  ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ (List Int) (List Int)) ((gmergesortrec (l2))) ((mergesortrec_loc2 (l1)))) X)

noncomputable def mergeSort_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (l : Int) (r : Int) (ret : Int) (m : Int) (l1 : (List Int)) (l3 : (List Int)) (l1_2 : (List Int)) (l2 : (List Int)) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@applyf (List Int) ( MonadLib.StateRelMonad.M  Unit (List Int))) ((mergesortrec_loc2 (l1))) (l1_2)) X)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= r)) (PreH4 : ((r + 1) <= INT_MAX)) (PreH5 : (l < r)) (PreH6 : (l <= m)) (PreH7 : (m < r)) ,
  (intArray.seg ret (m + 1) (r + 1) l2)
  ** (intArray.seg arr (m + 1) (r + 1) l1_2)
  ** (intArray.seg arr l (m + 1) l1)
  ** (intArray.seg ret l (m + 1) l3)
|--
  EX s1 : (List Int), EX s2 : (List Int), EX l0 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_rel (s1) (s2)) X) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l <= r) ” &&
  “ ((r + 1) <= INT_MAX) ” &&
  “ (l < r) ” &&
  “ (l <= m) ” &&
  “ (m < r) ”
  &&  (intArray.seg arr l (m + 1) s1)
  ** (intArray.seg arr (m + 1) (r + 1) s2)
  ** (intArray.seg ret l (r + 1) l0)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (l : Int) (r : Int) (m : Int) (l1 : (List Int)) (l1_2 : (List Int)) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@applyf (List Int) ( MonadLib.StateRelMonad.M  Unit (List Int))) ((mergesortrec_loc2 (l1))) (l1_2)) X)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= r)) (PreH4 : ((r + 1) <= INT_MAX)) (PreH5 : (l < r)) (PreH6 : (l <= m)) (PreH7 : (m < r)) ,
  TT && emp 
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_rel (l1) (l1_2)) X) ”
  &&  emp
)

noncomputable def mergeSort_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l : Int) (r : Int) (m : Int) (l1 : (List Int)) (l1_2 : (List Int)) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@applyf (List Int) ( MonadLib.StateRelMonad.M  Unit (List Int))) ((mergesortrec_loc2 (l1))) (l1_2)) X)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= r)) (PreH4 : ((r + 1) <= INT_MAX)) (PreH5 : (l < r)) (PreH6 : (l <= m)) (PreH7 : (m < r)) ,
  ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_rel (l1) (l1_2)) X)

noncomputable def mergeSort_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (l : Int) (r : Int) (ret : Int) (m : Int) (s3 : (List Int)) (l1 : (List Int)) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  Unit) _ (List Int)) (s3)) X)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= r)) (PreH4 : ((r + 1) <= INT_MAX)) (PreH5 : (l < r)) (PreH6 : (l <= m)) (PreH7 : (m < r)) ,
  (intArray.seg arr l (r + 1) l1)
  ** (intArray.seg ret l (r + 1) s3)
|--
  EX s2 : (List Int), EX s3_2 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  Unit) _ (List Int)) (s2)) X) ”
  &&  (intArray.seg arr l (r + 1) s3_2)
  ** (intArray.seg ret l (r + 1) s2)

noncomputable def mergeSort_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (s1 : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (l : Int) (r : Int) (ret : Int) ,
forall (PreH1 : (l >= r)) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (gmergesortrec (s1)) X)) (PreH3 : ((0 : Int) <= l)) (PreH4 : (l <= r)) (PreH5 : ((r + 1) <= INT_MAX)) ,
  (intArray.seg arr l (r + 1) s1)
  ** (intArray.seg ret l (r + 1) s1)
|--
  EX s2 : (List Int), EX s3 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  Unit) _ (List Int)) (s2)) X) ”
  &&  (intArray.seg arr l (r + 1) s3)
  ** (intArray.seg ret l (r + 1) s2)
) ∨
(
forall (s1 : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (l : Int) (r : Int) ,
forall (PreH1 : (l >= r)) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (gmergesortrec (s1)) X)) (PreH3 : ((0 : Int) <= l)) (PreH4 : (l <= r)) (PreH5 : ((r + 1) <= INT_MAX)) ,
  TT && emp 
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  Unit) _ (List Int)) (s1)) X) ”
  &&  emp
)

noncomputable def mergeSort_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (s1 : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (l : Int) (r : Int) ,
forall (PreH1 : (l >= r)) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (gmergesortrec (s1)) X)) (PreH3 : ((0 : Int) <= l)) (PreH4 : (l <= r)) (PreH5 : ((r + 1) <= INT_MAX)) ,
  ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  Unit) _ (List Int)) (s1)) X)

noncomputable def mergeSort_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (l : Int) (r : Int) (ret : Int) (l1 : (List Int)) (l2 : (List Int)) (m : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ (List Int) (List Int)) ((gmergesortrec (l1))) ((gmergesortrec_loc1 (l2)))) X)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= r)) (PreH4 : ((r + 1) <= INT_MAX)) (PreH5 : (l < r)) (PreH6 : (l <= m)) (PreH7 : (m < r)) ,
  (intArray.seg arr l (m + 1) l1)
  ** (intArray.seg arr (m + 1) (r + 1) l2)
  ** (intArray.seg ret l (m + 1) l1)
  ** (intArray.seg ret (m + 1) (r + 1) l2)
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ (List Int) (List Int)) ((gmergesortrec (l1))) ((gmergesortrec_loc1 (l2)))) X) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l <= m) ” &&
  “ ((m + 1) <= INT_MAX) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ (List Int) (List Int)) ((gmergesortrec (l1))) ((gmergesortrec_loc1 (l2)))) X) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l <= r) ” &&
  “ ((r + 1) <= INT_MAX) ” &&
  “ (l < r) ” &&
  “ (l <= m) ” &&
  “ (m < r) ”
  &&  (intArray.seg ret l (m + 1) l1)
  ** (intArray.seg arr l (m + 1) l1)
  ** (intArray.seg arr (m + 1) (r + 1) l2)
  ** (intArray.seg ret (m + 1) (r + 1) l2)

noncomputable def mergeSort_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (l : Int) (r : Int) (ret : Int) (m : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ (List Int) (List Int)) ((gmergesortrec (l2))) ((mergesortrec_loc2 (l1)))) X)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= r)) (PreH4 : ((r + 1) <= INT_MAX)) (PreH5 : (l < r)) (PreH6 : (l <= m)) (PreH7 : (m < r)) ,
  (intArray.seg arr l (m + 1) l1)
  ** (intArray.seg arr (m + 1) (r + 1) l2)
  ** (intArray.seg ret l (m + 1) l3)
  ** (intArray.seg ret (m + 1) (r + 1) l2)
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ (List Int) (List Int)) ((gmergesortrec (l2))) ((mergesortrec_loc2 (l1)))) X) ” &&
  “ ((0 : Int) <= (m + 1)) ” &&
  “ ((m + 1) <= r) ” &&
  “ ((r + 1) <= INT_MAX) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ (List Int) (List Int)) ((gmergesortrec (l2))) ((mergesortrec_loc2 (l1)))) X) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l <= r) ” &&
  “ ((r + 1) <= INT_MAX) ” &&
  “ (l < r) ” &&
  “ (l <= m) ” &&
  “ (m < r) ”
  &&  (intArray.seg ret (m + 1) (r + 1) l2)
  ** (intArray.seg arr (m + 1) (r + 1) l2)
  ** (intArray.seg arr l (m + 1) l1)
  ** (intArray.seg ret l (m + 1) l3)

noncomputable def mergeSort_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (arr : Int) (l : Int) (r : Int) (ret : Int) (m : Int) (s1 : (List Int)) (s2 : (List Int)) (l0 : (List Int)) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_rel (s1) (s2)) X)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= r)) (PreH4 : ((r + 1) <= INT_MAX)) (PreH5 : (l < r)) (PreH6 : (l <= m)) (PreH7 : (m < r)) ,
  (intArray.seg arr l (m + 1) s1)
  ** (intArray.seg arr (m + 1) (r + 1) s2)
  ** (intArray.seg ret l (r + 1) l0)
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_rel (s1) (s2)) X) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l <= m) ” &&
  “ (m < r) ” &&
  “ ((r + 1) <= INT_MAX) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_rel (s1) (s2)) X) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l <= r) ” &&
  “ ((r + 1) <= INT_MAX) ” &&
  “ (l < r) ” &&
  “ (l <= m) ” &&
  “ (m < r) ”
  &&  (intArray.seg arr l (m + 1) s1)
  ** (intArray.seg arr (m + 1) (r + 1) s2)
  ** (intArray.seg ret l (r + 1) l0)

noncomputable def mergeSort_low_level_spec_entail_low_level_spec_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (B : Type) (l0 : (List Int)) (c : ((List Int) -> ( MonadLib.StateRelMonad.M  Unit (B)))) (X : ((B) -> (Unit -> Prop))) (arr : Int) (l : Int) (r : Int) (ret : Int) ,
  (“ ((@MonadLib.StateRelMonad.safeExec Unit (B)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ (List Int) (B)) ((gmergesortrec (l0))) (c)) X) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l <= r) ” &&
  “ ((r + 1) <= INT_MAX) ”
  &&  (intArray.seg arr l (r + 1) l0)
  ** (intArray.seg ret l (r + 1) l0))
|--
  EX s1 : (List Int),
  EX X_2 : ((List Int) -> (Unit -> Prop)),
  (“ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (gmergesortrec (s1)) X_2) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l <= r) ” &&
  “ ((r + 1) <= INT_MAX) ”
  &&  (intArray.seg arr l (r + 1) s1)
  ** (intArray.seg ret l (r + 1) s1))
  **
  (  (EX s2 : (List Int), EX s3 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  Unit) _ (List Int)) (s2)) X_2) ”
  &&  (intArray.seg arr l (r + 1) s3)
  ** (intArray.seg ret l (r + 1) s2))
  -*
  (EX l1 : (List Int), EX l2 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (B)) (@MonadLib.StateRelMonad.ATrue Unit) ((@applyf (List Int) ( MonadLib.StateRelMonad.M  Unit (B))) (c) (l1)) X) ”
  &&  (intArray.seg arr l (r + 1) l2)
  ** (intArray.seg ret l (r + 1) l1)))


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_merge_safety_wit_1 : merge_safety_wit_1 (programVariables := programVariables)
  proof_of_merge_safety_wit_2 : merge_safety_wit_2 (programVariables := programVariables)
  proof_of_merge_safety_wit_3 : merge_safety_wit_3 (programVariables := programVariables)
  proof_of_merge_safety_wit_4 : merge_safety_wit_4 (programVariables := programVariables)
  proof_of_merge_safety_wit_5 : merge_safety_wit_5 (programVariables := programVariables)
  proof_of_merge_safety_wit_6 : merge_safety_wit_6 (programVariables := programVariables)
  proof_of_merge_safety_wit_7 : merge_safety_wit_7 (programVariables := programVariables)
  proof_of_merge_safety_wit_8 : merge_safety_wit_8 (programVariables := programVariables)
  proof_of_merge_safety_wit_9 : merge_safety_wit_9 (programVariables := programVariables)
  proof_of_merge_safety_wit_10 : merge_safety_wit_10 (programVariables := programVariables)
  proof_of_merge_safety_wit_11 : merge_safety_wit_11 (programVariables := programVariables)
  proof_of_merge_safety_wit_12 : merge_safety_wit_12 (programVariables := programVariables)
  proof_of_merge_safety_wit_13 : merge_safety_wit_13 (programVariables := programVariables)
  proof_of_merge_safety_wit_14 : merge_safety_wit_14 (programVariables := programVariables)
  proof_of_merge_safety_wit_15 : merge_safety_wit_15 (programVariables := programVariables)
  proof_of_merge_safety_wit_16 : merge_safety_wit_16 (programVariables := programVariables)
  proof_of_merge_safety_wit_17 : merge_safety_wit_17 (programVariables := programVariables)
  proof_of_merge_safety_wit_18 : merge_safety_wit_18 (programVariables := programVariables)
  proof_of_merge_safety_wit_19 : merge_safety_wit_19 (programVariables := programVariables)
  proof_of_merge_safety_wit_20 : merge_safety_wit_20 (programVariables := programVariables)
  proof_of_merge_safety_wit_21 : merge_safety_wit_21 (programVariables := programVariables)
  proof_of_merge_safety_wit_22 : merge_safety_wit_22 (programVariables := programVariables)
  proof_of_merge_safety_wit_23 : merge_safety_wit_23 (programVariables := programVariables)
  proof_of_merge_safety_wit_24 : merge_safety_wit_24 (programVariables := programVariables)
  proof_of_merge_safety_wit_25 : merge_safety_wit_25 (programVariables := programVariables)
  proof_of_merge_safety_wit_26 : merge_safety_wit_26 (programVariables := programVariables)
  proof_of_merge_safety_wit_27 : merge_safety_wit_27 (programVariables := programVariables)
  proof_of_merge_safety_wit_28 : merge_safety_wit_28 (programVariables := programVariables)
  proof_of_merge_safety_wit_29 : merge_safety_wit_29 (programVariables := programVariables)
  proof_of_merge_partial_solve_wit_1 : merge_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_merge_partial_solve_wit_2 : merge_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_merge_partial_solve_wit_3 : merge_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_merge_partial_solve_wit_4 : merge_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_merge_partial_solve_wit_5 : merge_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_merge_partial_solve_wit_6 : merge_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_merge_partial_solve_wit_7 : merge_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_merge_partial_solve_wit_8 : merge_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_merge_partial_solve_wit_9 : merge_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_merge_partial_solve_wit_10 : merge_partial_solve_wit_10 (programVariables := programVariables)
  proof_of_mergeSort_safety_wit_2 : mergeSort_safety_wit_2 (programVariables := programVariables)
  proof_of_mergeSort_safety_wit_3 : mergeSort_safety_wit_3 (programVariables := programVariables)
  proof_of_mergeSort_safety_wit_4 : mergeSort_safety_wit_4 (programVariables := programVariables)
  proof_of_mergeSort_safety_wit_5 : mergeSort_safety_wit_5 (programVariables := programVariables)
  proof_of_mergeSort_safety_wit_6 : mergeSort_safety_wit_6 (programVariables := programVariables)
  proof_of_mergeSort_return_wit_1 : mergeSort_return_wit_1 (programVariables := programVariables)
  proof_of_mergeSort_partial_solve_wit_1 : mergeSort_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_mergeSort_partial_solve_wit_2 : mergeSort_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_mergeSort_partial_solve_wit_3 : mergeSort_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_merge_entail_wit_1 : merge_entail_wit_1 (programVariables := programVariables)
  proof_of_merge_entail_wit_2_1 : merge_entail_wit_2_1 (programVariables := programVariables)
  proof_of_merge_entail_wit_2_2 : merge_entail_wit_2_2 (programVariables := programVariables)
  proof_of_merge_entail_wit_3_1 : merge_entail_wit_3_1 (programVariables := programVariables)
  proof_of_merge_entail_wit_3_2 : merge_entail_wit_3_2 (programVariables := programVariables)
  proof_of_merge_entail_wit_4 : merge_entail_wit_4 (programVariables := programVariables)
  proof_of_merge_entail_wit_5_1 : merge_entail_wit_5_1 (programVariables := programVariables)
  proof_of_merge_entail_wit_5_2 : merge_entail_wit_5_2 (programVariables := programVariables)
  proof_of_merge_entail_wit_6 : merge_entail_wit_6 (programVariables := programVariables)
  proof_of_merge_return_wit_1 : merge_return_wit_1 (programVariables := programVariables)
  proof_of_mergeSort_safety_wit_1 : mergeSort_safety_wit_1 (programVariables := programVariables)
  proof_of_mergeSort_entail_wit_1 : mergeSort_entail_wit_1 (programVariables := programVariables)
  proof_of_mergeSort_entail_wit_2 : mergeSort_entail_wit_2 (programVariables := programVariables)
  proof_of_mergeSort_entail_wit_3 : mergeSort_entail_wit_3 (programVariables := programVariables)
  proof_of_mergeSort_return_wit_2 : mergeSort_return_wit_2 (programVariables := programVariables)
  proof_of_mergeSort_low_level_spec_entail_low_level_spec_aux : mergeSort_low_level_spec_entail_low_level_spec_aux (programVariables := programVariables)

end SimpleC.EE.QCP_demos_human.int_array_merge_rel_goal
