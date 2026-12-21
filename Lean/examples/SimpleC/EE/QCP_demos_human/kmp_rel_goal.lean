import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.QCP_demos_human.kmp_rel_c_program
import SimpleC.EE.QCP_demos_human.kmp_rel_c_program_spec
import MonadLib.MonadErr.monadesafe_lib
import SimpleC.EE.QCP_demos_LLM.kmp_rel_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_human.kmp_rel_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_human.kmp_rel_c_program
open MonadLib
open SimpleC.EE.QCP_demos_LLM
open SimpleC.EE.QCP_demos_LLM.kmp_rel_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance kmp_rel_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def inner_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str0 : (List Int)) (vnext0 : (List Int)) (n : Int) (m : Int) (X : (Int -> (Unit -> Prop))) (str : Int) (vnext : Int) (j : Int) (ch : Int) ,
forall (PreH1 : ((@MonadLib.safeExec Unit Int) (@MonadLib.ATrue Unit) ((@inner_loop Int) ((0 : Int)) (str0) (vnext0) (ch) (j)) X)) (PreH2 : (m <= n)) (PreH3 : (n < INT_MAX)) ,
  ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ch" ) )) # Char |-> (ch))
  ** ((( &( "str" ) )) # Ptr |-> (str))
  ** ((( &( "vnext" ) )) # Ptr |-> (vnext))
  ** (charArray.full str (n + 1) (str0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext m vnext0)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def inner_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str0 : (List Int)) (vnext0 : (List Int)) (n : Int) (m : Int) (X : (Int -> (Unit -> Prop))) (str : Int) (vnext : Int) (j : Int) (ch : Int) ,
forall (PreH1 : ((Znth j (str0 ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = ch)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j < m)) (PreH4 : ((@MonadLib.safeExec Unit Int) (@MonadLib.ATrue Unit) ((@inner_loop Int) ((0 : Int)) (str0) (vnext0) (ch) (j)) X)) (PreH5 : (m <= n)) (PreH6 : (n < INT_MAX)) ,
  (charArray.full str (n + 1) (str0 ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ch" ) )) # Char |-> (ch))
  ** ((( &( "str" ) )) # Ptr |-> (str))
  ** ((( &( "vnext" ) )) # Ptr |-> (vnext))
  ** (intArray.full vnext m vnext0)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def inner_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str0 : (List Int)) (vnext0 : (List Int)) (n : Int) (m : Int) (X : (Int -> (Unit -> Prop))) (str : Int) (vnext : Int) (j : Int) (ch : Int) ,
forall (PreH1 : ((Znth j (str0 ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = ch)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j < m)) (PreH4 : ((@MonadLib.safeExec Unit Int) (@MonadLib.ATrue Unit) ((@inner_loop Int) ((0 : Int)) (str0) (vnext0) (ch) (j)) X)) (PreH5 : (m <= n)) (PreH6 : (n < INT_MAX)) ,
  (charArray.full str (n + 1) (str0 ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ch" ) )) # Char |-> (ch))
  ** ((( &( "str" ) )) # Ptr |-> (str))
  ** ((( &( "vnext" ) )) # Ptr |-> (vnext))
  ** (intArray.full vnext m vnext0)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def inner_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str0 : (List Int)) (vnext0 : (List Int)) (n : Int) (m : Int) (X : (Int -> (Unit -> Prop))) (str : Int) (vnext : Int) (j : Int) (ch : Int) ,
forall (PreH1 : ((Znth j (str0 ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ ch)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j < m)) (PreH4 : ((@MonadLib.safeExec Unit Int) (@MonadLib.ATrue Unit) ((@inner_loop Int) ((0 : Int)) (str0) (vnext0) (ch) (j)) X)) (PreH5 : (m <= n)) (PreH6 : (n < INT_MAX)) ,
  (charArray.full str (n + 1) (str0 ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ch" ) )) # Char |-> (ch))
  ** ((( &( "str" ) )) # Ptr |-> (str))
  ** ((( &( "vnext" ) )) # Ptr |-> (vnext))
  ** (intArray.full vnext m vnext0)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def inner_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str0 : (List Int)) (vnext0 : (List Int)) (n : Int) (m : Int) (X : (Int -> (Unit -> Prop))) (str : Int) (vnext : Int) (j : Int) (ch : Int) ,
forall (PreH1 : (j = (0 : Int))) (PreH2 : ((Znth j (str0 ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ ch)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < m)) (PreH5 : ((@MonadLib.safeExec Unit Int) (@MonadLib.ATrue Unit) ((@inner_loop Int) ((0 : Int)) (str0) (vnext0) (ch) (j)) X)) (PreH6 : (m <= n)) (PreH7 : (n < INT_MAX)) ,
  (charArray.full str (n + 1) (str0 ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ch" ) )) # Char |-> (ch))
  ** ((( &( "str" ) )) # Ptr |-> (str))
  ** ((( &( "vnext" ) )) # Ptr |-> (vnext))
  ** (intArray.full vnext m vnext0)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def inner_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str0 : (List Int)) (vnext0 : (List Int)) (n : Int) (m : Int) (X : (Int -> (Unit -> Prop))) (str : Int) (vnext : Int) (j : Int) (ch : Int) ,
forall (PreH1 : (j ≠ (0 : Int))) (PreH2 : ((Znth j (str0 ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ ch)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < m)) (PreH5 : ((@MonadLib.safeExec Unit Int) (@MonadLib.ATrue Unit) ((@inner_loop Int) ((0 : Int)) (str0) (vnext0) (ch) (j)) X)) (PreH6 : (m <= n)) (PreH7 : (n < INT_MAX)) ,
  (charArray.full str (n + 1) (str0 ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ch" ) )) # Char |-> (ch))
  ** ((( &( "str" ) )) # Ptr |-> (str))
  ** ((( &( "vnext" ) )) # Ptr |-> (vnext))
  ** (intArray.full vnext m vnext0)
|--
  “ ((j - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j - 1)) ”

noncomputable def inner_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str0 : (List Int)) (vnext0 : (List Int)) (n : Int) (m : Int) (X : (Int -> (Unit -> Prop))) (str : Int) (vnext : Int) (j : Int) (ch : Int) ,
forall (PreH1 : (j ≠ (0 : Int))) (PreH2 : ((Znth j (str0 ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ ch)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < m)) (PreH5 : ((@MonadLib.safeExec Unit Int) (@MonadLib.ATrue Unit) ((@inner_loop Int) ((0 : Int)) (str0) (vnext0) (ch) (j)) X)) (PreH6 : (m <= n)) (PreH7 : (n < INT_MAX)) ,
  (charArray.full str (n + 1) (str0 ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ch" ) )) # Char |-> (ch))
  ** ((( &( "str" ) )) # Ptr |-> (str))
  ** ((( &( "vnext" ) )) # Ptr |-> (vnext))
  ** (intArray.full vnext m vnext0)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def inner_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str0 : (List Int)) (vnext0 : (List Int)) (n : Int) (m : Int) (X : (Int -> (Unit -> Prop))) (str : Int) (vnext : Int) (ch : Int) (j : Int) ,
forall (PreH1 : ((@MonadLib.safeExec Unit Int) (@MonadLib.ATrue Unit) ((@inner_loop Int) ((0 : Int)) (str0) (vnext0) (ch) (j)) X)) (PreH2 : (m <= n)) (PreH3 : (n < INT_MAX)) ,
  (charArray.full str (n + 1) (str0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext m vnext0)
|--
  “ ((@MonadLib.safeExec Unit Int) (@MonadLib.ATrue Unit) ((@inner_loop Int) ((0 : Int)) (str0) (vnext0) (ch) (j)) X) ” &&
  “ (m <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (charArray.full str (n + 1) (str0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext m vnext0)

noncomputable def inner_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (str0 : (List Int)) (vnext0 : (List Int)) (n : Int) (m : Int) (X : (Int -> (Unit -> Prop))) (str : Int) (vnext : Int) (j : Int) (ch : Int) ,
forall (PreH1 : ((@MonadLib.safeExec Unit Int) (@MonadLib.ATrue Unit) ((@inner_loop Int) ((0 : Int)) (str0) (vnext0) (ch) (j)) X)) (PreH2 : (m <= n)) (PreH3 : (n < INT_MAX)) ,
  (charArray.full str (n + 1) (str0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext m vnext0)
|--
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ ((@MonadLib.safeExec Unit Int) (@MonadLib.ATrue Unit) ((@inner_loop Int) ((0 : Int)) (str0) (vnext0) (ch) (j)) X) ” &&
  “ (m <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (charArray.full str (n + 1) (str0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext m vnext0)
) ∨
(
forall (str0 : (List Int)) (vnext0 : (List Int)) (n : Int) (m : Int) (X : (Int -> (Unit -> Prop))) (j : Int) (ch : Int) ,
forall (PreH1 : ((@MonadLib.safeExec Unit Int) (@MonadLib.ATrue Unit) ((@inner_loop Int) ((0 : Int)) (str0) (vnext0) (ch) (j)) X)) (PreH2 : (m <= n)) (PreH3 : (n < INT_MAX)) ,
  TT && emp 
|--
  “ (j < m) ” &&
  “ ((0 : Int) <= j) ”
  &&  emp
)

noncomputable def inner_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str0 : (List Int)) (vnext0 : (List Int)) (n : Int) (m : Int) (X : (Int -> (Unit -> Prop))) (j : Int) (ch : Int) ,
forall (PreH1 : ((@MonadLib.safeExec Unit Int) (@MonadLib.ATrue Unit) ((@inner_loop Int) ((0 : Int)) (str0) (vnext0) (ch) (j)) X)) (PreH2 : (m <= n)) (PreH3 : (n < INT_MAX)) ,
  (j < m)

noncomputable def inner_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str0 : (List Int)) (vnext0 : (List Int)) (n : Int) (m : Int) (X : (Int -> (Unit -> Prop))) (j : Int) (ch : Int) ,
forall (PreH1 : ((@MonadLib.safeExec Unit Int) (@MonadLib.ATrue Unit) ((@inner_loop Int) ((0 : Int)) (str0) (vnext0) (ch) (j)) X)) (PreH2 : (m <= n)) (PreH3 : (n < INT_MAX)) ,
  ((0 : Int) <= j)

noncomputable def inner_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (str0 : (List Int)) (vnext0 : (List Int)) (n : Int) (m : Int) (X : (Int -> (Unit -> Prop))) (str : Int) (vnext : Int) (j : Int) (ch : Int) ,
forall (PreH1 : (j ≠ (0 : Int))) (PreH2 : ((Znth j (str0 ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ ch)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < m)) (PreH5 : ((@MonadLib.safeExec Unit Int) (@MonadLib.ATrue Unit) ((@inner_loop Int) ((0 : Int)) (str0) (vnext0) (ch) (j)) X)) (PreH6 : (m <= n)) (PreH7 : (n < INT_MAX)) ,
  (intArray.full vnext m vnext0)
  ** (charArray.full str (n + 1) (str0 ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((@MonadLib.safeExec Unit Int) (@MonadLib.ATrue Unit) ((@inner_loop Int) ((0 : Int)) (str0) (vnext0) (ch) ((Znth (j - 1) vnext0 (0 : Int)))) X) ” &&
  “ (m <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (charArray.full str (n + 1) (str0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext m vnext0)
) ∨
(
forall (str0 : (List Int)) (vnext0 : (List Int)) (n : Int) (m : Int) (X : (Int -> (Unit -> Prop))) (j : Int) (ch : Int) ,
forall (PreH1 : (j ≠ (0 : Int))) (PreH2 : ((Znth j (str0 ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ ch)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < m)) (PreH5 : ((@MonadLib.safeExec Unit Int) (@MonadLib.ATrue Unit) ((@inner_loop Int) ((0 : Int)) (str0) (vnext0) (ch) (j)) X)) (PreH6 : (m <= n)) (PreH7 : (n < INT_MAX)) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec Unit Int) (@MonadLib.ATrue Unit) ((@inner_loop Int) ((0 : Int)) (str0) (vnext0) (ch) ((Znth (j - 1) vnext0 (0 : Int)))) X) ”
  &&  emp
)

noncomputable def inner_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str0 : (List Int)) (vnext0 : (List Int)) (n : Int) (m : Int) (X : (Int -> (Unit -> Prop))) (j : Int) (ch : Int) ,
forall (PreH1 : (j ≠ (0 : Int))) (PreH2 : ((Znth j (str0 ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ ch)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < m)) (PreH5 : ((@MonadLib.safeExec Unit Int) (@MonadLib.ATrue Unit) ((@inner_loop Int) ((0 : Int)) (str0) (vnext0) (ch) (j)) X)) (PreH6 : (m <= n)) (PreH7 : (n < INT_MAX)) ,
  ((@MonadLib.safeExec Unit Int) (@MonadLib.ATrue Unit) ((@inner_loop Int) ((0 : Int)) (str0) (vnext0) (ch) ((Znth (j - 1) vnext0 (0 : Int)))) X)

noncomputable def inner_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (str0 : (List Int)) (vnext0 : (List Int)) (n : Int) (m : Int) (X : (Int -> (Unit -> Prop))) (str : Int) (vnext : Int) (j : Int) (ch : Int) ,
forall (PreH1 : (j = (0 : Int))) (PreH2 : ((Znth j (str0 ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ ch)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < m)) (PreH5 : ((@MonadLib.safeExec Unit Int) (@MonadLib.ATrue Unit) ((@inner_loop Int) ((0 : Int)) (str0) (vnext0) (ch) (j)) X)) (PreH6 : (m <= n)) (PreH7 : (n < INT_MAX)) ,
  (charArray.full str (n + 1) (str0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext m vnext0)
|--
  “ ((@MonadLib.safeExec Unit Int) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ Int) ((0 : Int))) X) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < (m + 1)) ”
  &&  (charArray.full str (n + 1) (str0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext m vnext0)
) ∨
(
forall (str0 : (List Int)) (vnext0 : (List Int)) (n : Int) (m : Int) (X : (Int -> (Unit -> Prop))) (j : Int) (ch : Int) ,
forall (PreH1 : (j = (0 : Int))) (PreH2 : ((Znth j (str0 ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ ch)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < m)) (PreH5 : ((@MonadLib.safeExec Unit Int) (@MonadLib.ATrue Unit) ((@inner_loop Int) ((0 : Int)) (str0) (vnext0) (ch) (j)) X)) (PreH6 : (m <= n)) (PreH7 : (n < INT_MAX)) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec Unit Int) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ Int) ((0 : Int))) X) ”
  &&  emp
)

noncomputable def inner_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str0 : (List Int)) (vnext0 : (List Int)) (n : Int) (m : Int) (X : (Int -> (Unit -> Prop))) (j : Int) (ch : Int) ,
forall (PreH1 : (j = (0 : Int))) (PreH2 : ((Znth j (str0 ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ ch)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < m)) (PreH5 : ((@MonadLib.safeExec Unit Int) (@MonadLib.ATrue Unit) ((@inner_loop Int) ((0 : Int)) (str0) (vnext0) (ch) (j)) X)) (PreH6 : (m <= n)) (PreH7 : (n < INT_MAX)) ,
  ((@MonadLib.safeExec Unit Int) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ Int) ((0 : Int))) X)

noncomputable def inner_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (str0 : (List Int)) (vnext0 : (List Int)) (n : Int) (m : Int) (X : (Int -> (Unit -> Prop))) (str : Int) (vnext : Int) (j : Int) (ch : Int) ,
forall (PreH1 : ((Znth j (str0 ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = ch)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j < m)) (PreH4 : ((@MonadLib.safeExec Unit Int) (@MonadLib.ATrue Unit) ((@inner_loop Int) ((0 : Int)) (str0) (vnext0) (ch) (j)) X)) (PreH5 : (m <= n)) (PreH6 : (n < INT_MAX)) ,
  (charArray.full str (n + 1) (str0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext m vnext0)
|--
  “ ((@MonadLib.safeExec Unit Int) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ Int) ((j + 1))) X) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) < (m + 1)) ”
  &&  (charArray.full str (n + 1) (str0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext m vnext0)
) ∨
(
forall (str0 : (List Int)) (vnext0 : (List Int)) (n : Int) (m : Int) (X : (Int -> (Unit -> Prop))) (j : Int) (ch : Int) ,
forall (PreH1 : ((Znth j (str0 ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = ch)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j < m)) (PreH4 : ((@MonadLib.safeExec Unit Int) (@MonadLib.ATrue Unit) ((@inner_loop Int) ((0 : Int)) (str0) (vnext0) (ch) (j)) X)) (PreH5 : (m <= n)) (PreH6 : (n < INT_MAX)) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec Unit Int) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ Int) ((j + 1))) X) ”
  &&  emp
)

noncomputable def inner_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str0 : (List Int)) (vnext0 : (List Int)) (n : Int) (m : Int) (X : (Int -> (Unit -> Prop))) (j : Int) (ch : Int) ,
forall (PreH1 : ((Znth j (str0 ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = ch)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j < m)) (PreH4 : ((@MonadLib.safeExec Unit Int) (@MonadLib.ATrue Unit) ((@inner_loop Int) ((0 : Int)) (str0) (vnext0) (ch) (j)) X)) (PreH5 : (m <= n)) (PreH6 : (n < INT_MAX)) ,
  ((@MonadLib.safeExec Unit Int) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ Int) ((j + 1))) X)

noncomputable def inner_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str0 : (List Int)) (vnext0 : (List Int)) (n : Int) (m : Int) (X : (Int -> (Unit -> Prop))) (str : Int) (vnext : Int) (j : Int) (ch : Int) ,
forall (PreH1 : ((0 : Int) <= j)) (PreH2 : (j < m)) (PreH3 : ((@MonadLib.safeExec Unit Int) (@MonadLib.ATrue Unit) ((@inner_loop Int) ((0 : Int)) (str0) (vnext0) (ch) (j)) X)) (PreH4 : (m <= n)) (PreH5 : (n < INT_MAX)) ,
  (charArray.full str (n + 1) (str0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext m vnext0)
|--
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ ((@MonadLib.safeExec Unit Int) (@MonadLib.ATrue Unit) ((@inner_loop Int) ((0 : Int)) (str0) (vnext0) (ch) (j)) X) ” &&
  “ (m <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (((str + (j * sizeof(CHAR)))) # Char |-> ((Znth j (str0 ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i str j (0 : Int) (n + 1) (str0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext m vnext0)

noncomputable def inner_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str0 : (List Int)) (vnext0 : (List Int)) (n : Int) (m : Int) (X : (Int -> (Unit -> Prop))) (str : Int) (vnext : Int) (j : Int) (ch : Int) ,
forall (PreH1 : (j ≠ (0 : Int))) (PreH2 : ((Znth j (str0 ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ ch)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < m)) (PreH5 : ((@MonadLib.safeExec Unit Int) (@MonadLib.ATrue Unit) ((@inner_loop Int) ((0 : Int)) (str0) (vnext0) (ch) (j)) X)) (PreH6 : (m <= n)) (PreH7 : (n < INT_MAX)) ,
  (charArray.full str (n + 1) (str0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext m vnext0)
|--
  “ (j ≠ (0 : Int)) ” &&
  “ ((Znth j (str0 ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ ch) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ ((@MonadLib.safeExec Unit Int) (@MonadLib.ATrue Unit) ((@inner_loop Int) ((0 : Int)) (str0) (vnext0) (ch) (j)) X) ” &&
  “ (m <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (((vnext + ((j - 1) * sizeof(INT)))) # Int |-> ((Znth (j - 1) vnext0 (0 : Int))))
  ** (intArray.missing_i vnext (j - 1) (0 : Int) m vnext0)
  ** (charArray.full str (n + 1) (str0 ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def constr_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str : (List Int)) (n : Int) (X : ((List Int) -> (Unit -> Prop))) (patn : Int) (retval : Int) (l : (List Int)) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@constr_loop Int) ((0 : Int)) (str)) X)) (PreH2 : (n > (0 : Int))) (PreH3 : (n < INT_MAX)) ,
  (intArray.full retval n l)
  ** ((( &( "vnext" ) )) # Ptr |-> (retval))
  ** (charArray.full patn (n + 1) (str ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "len" ) )) # Int |-> (n))
  ** ((( &( "patn" ) )) # Ptr |-> (patn))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def constr_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str : (List Int)) (n : Int) (X : ((List Int) -> (Unit -> Prop))) (patn : Int) (retval : Int) (l : (List Int)) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@constr_loop Int) ((0 : Int)) (str)) X)) (PreH2 : (n > (0 : Int))) (PreH3 : (n < INT_MAX)) ,
  (intArray.full retval n l)
  ** ((( &( "vnext" ) )) # Ptr |-> (retval))
  ** (charArray.full patn (n + 1) (str ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "len" ) )) # Int |-> (n))
  ** ((( &( "patn" ) )) # Ptr |-> (patn))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def constr_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str : (List Int)) (n : Int) (X : ((List Int) -> (Unit -> Prop))) (patn : Int) (retval : Int) (l : (List Int)) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@constr_loop Int) ((0 : Int)) (str)) X)) (PreH2 : (n > (0 : Int))) (PreH3 : (n < INT_MAX)) ,
  ((( &( "j" ) )) # Int |->_)
  ** (intArray.full retval n ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (l)))
  ** ((( &( "vnext" ) )) # Ptr |-> (retval))
  ** (charArray.full patn (n + 1) (str ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "len" ) )) # Int |-> (n))
  ** ((( &( "patn" ) )) # Ptr |-> (patn))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def constr_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str : (List Int)) (n : Int) (X : ((List Int) -> (Unit -> Prop))) (patn : Int) (retval : Int) (l : (List Int)) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@constr_loop Int) ((0 : Int)) (str)) X)) (PreH2 : (n > (0 : Int))) (PreH3 : (n < INT_MAX)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full retval n ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (l)))
  ** ((( &( "vnext" ) )) # Ptr |-> (retval))
  ** (charArray.full patn (n + 1) (str ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "len" ) )) # Int |-> (n))
  ** ((( &( "patn" ) )) # Ptr |-> (patn))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def constr_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str : (List Int)) (n : Int) (X : ((List Int) -> (Unit -> Prop))) (patn : Int) (vnext0 : (List Int)) (l0 : (List Int)) (i : Int) (vnext : Int) (retval : Int) (a : Int) (l1 : (List Int)) ,
forall (PreH1 : (l0 = (a :: l1))) (PreH2 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@applyf Int ( MonadLib.MonadErr.M  Unit (List Int))) (((@constr_loop_from_after Int) ((0 : Int)) (str) (i) (vnext0))) (retval)) X)) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < (i + 1))) (PreH5 : (i < n)) (PreH6 : (n < INT_MAX)) (PreH7 : (1 <= i)) ,
  (intArray.full vnext (i + 1) ((@replace_Znth Int) (i) (retval) ((vnext0 ++ (a :: (@List.nil Int))))))
  ** ((( &( "vnext" ) )) # Ptr |-> (vnext))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full (vnext + ((i + 1) * sizeof(INT))) (n - (i + 1)) l1)
  ** (charArray.full patn (n + 1) (str ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "j" ) )) # Int |-> (retval))
  ** ((( &( "patn" ) )) # Ptr |-> (patn))
  ** ((( &( "len" ) )) # Int |-> (n))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def constr_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str : (List Int)) (n : Int) (X : ((List Int) -> (Unit -> Prop))) (patn : Int) (vnext0 : (List Int)) (l0 : (List Int)) (i : Int) (vnext : Int) (retval : Int) (a : Int) (l1 : (List Int)) ,
forall (PreH1 : (l0 = (a :: l1))) (PreH2 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@applyf Int ( MonadLib.MonadErr.M  Unit (List Int))) (((@constr_loop_from_after Int) ((0 : Int)) (str) (i) (vnext0))) (retval)) X)) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < (i + 1))) (PreH5 : (i < n)) (PreH6 : (n < INT_MAX)) (PreH7 : (1 <= i)) ,
  (intArray.full vnext (i + 1) ((@replace_Znth Int) (i) (retval) ((vnext0 ++ (a :: (@List.nil Int))))))
  ** ((( &( "vnext" ) )) # Ptr |-> (vnext))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full (vnext + ((i + 1) * sizeof(INT))) (n - (i + 1)) l1)
  ** (charArray.full patn (n + 1) (str ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "j" ) )) # Int |-> (retval))
  ** ((( &( "patn" ) )) # Ptr |-> (patn))
  ** ((( &( "len" ) )) # Int |-> (n))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def constr_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (str : (List Int)) (n : Int) (X : ((List Int) -> (Unit -> Prop))) (patn : Int) (retval : Int) (l : (List Int)) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@constr_loop Int) ((0 : Int)) (str)) X)) (PreH2 : (n > (0 : Int))) (PreH3 : (n < INT_MAX)) ,
  (intArray.full retval n ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (l)))
  ** (charArray.full patn (n + 1) (str ++ ((0 : Int) :: (@List.nil Int))))
|--
  EX vnext0 : (List Int), EX l0 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@constr_loop_from Int) ((0 : Int)) (str) (1) (vnext0) ((0 : Int))) X) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= 1) ”
  &&  (charArray.full patn (n + 1) (str ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full retval 1 vnext0)
  ** (intArray.full (retval + (1 * sizeof(INT))) (n - 1) l0)
) ∨
(
forall (str : (List Int)) (n : Int) (X : ((List Int) -> (Unit -> Prop))) (retval : Int) (l : (List Int)) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@constr_loop Int) ((0 : Int)) (str)) X)) (PreH2 : (n > (0 : Int))) (PreH3 : (n < INT_MAX)) ,
  (intArray.full retval n ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (l)))
|--
  EX vnext0 : (List Int), EX l0 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@constr_loop_from Int) ((0 : Int)) (str) (1) (vnext0) ((0 : Int))) X) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= 1) ”
  &&  (intArray.full retval 1 vnext0)
  ** (intArray.full (retval + (1 * sizeof(INT))) (n - 1) l0)
)

noncomputable def constr_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (str : (List Int)) (n : Int) (X : ((List Int) -> (Unit -> Prop))) (patn : Int) (vnext0 : (List Int)) (l0 : (List Int)) (i : Int) (vnext : Int) (retval : Int) (a : Int) (l1 : (List Int)) ,
forall (PreH1 : (l0 = (a :: l1))) (PreH2 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@applyf Int ( MonadLib.MonadErr.M  Unit (List Int))) (((@constr_loop_from_after Int) ((0 : Int)) (str) (i) (vnext0))) (retval)) X)) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < (i + 1))) (PreH5 : (i < n)) (PreH6 : (n < INT_MAX)) (PreH7 : (1 <= i)) ,
  (intArray.full vnext (i + 1) ((@replace_Znth Int) (i) (retval) ((vnext0 ++ (a :: (@List.nil Int))))))
  ** (intArray.full (vnext + ((i + 1) * sizeof(INT))) (n - (i + 1)) l1)
  ** (charArray.full patn (n + 1) (str ++ ((0 : Int) :: (@List.nil Int))))
|--
  EX vnext0_2 : (List Int), EX l0_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@constr_loop_from Int) ((0 : Int)) (str) ((i + 1)) (vnext0_2) (retval)) X) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= (i + 1)) ”
  &&  (charArray.full patn (n + 1) (str ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext (i + 1) vnext0_2)
  ** (intArray.full (vnext + ((i + 1) * sizeof(INT))) (n - (i + 1)) l0_2)
) ∨
(
forall (str : (List Int)) (n : Int) (X : ((List Int) -> (Unit -> Prop))) (vnext0 : (List Int)) (l0 : (List Int)) (i : Int) (retval : Int) (a : Int) (l1 : (List Int)) ,
forall (PreH1 : (l0 = (a :: l1))) (PreH2 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@applyf Int ( MonadLib.MonadErr.M  Unit (List Int))) (((@constr_loop_from_after Int) ((0 : Int)) (str) (i) (vnext0))) (retval)) X)) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < (i + 1))) (PreH5 : (i < n)) (PreH6 : (n < INT_MAX)) (PreH7 : (1 <= i)) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@constr_loop_from Int) ((0 : Int)) (str) ((i + 1)) (((@replace_Znth Int) (i) (retval) ((vnext0 ++ (a :: (@List.nil Int)))))) (retval)) X) ”
  &&  emp
)

noncomputable def constr_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str : (List Int)) (n : Int) (X : ((List Int) -> (Unit -> Prop))) (vnext0 : (List Int)) (l0 : (List Int)) (i : Int) (retval : Int) (a : Int) (l1 : (List Int)) ,
forall (PreH1 : (l0 = (a :: l1))) (PreH2 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@applyf Int ( MonadLib.MonadErr.M  Unit (List Int))) (((@constr_loop_from_after Int) ((0 : Int)) (str) (i) (vnext0))) (retval)) X)) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < (i + 1))) (PreH5 : (i < n)) (PreH6 : (n < INT_MAX)) (PreH7 : (1 <= i)) ,
  ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@constr_loop_from Int) ((0 : Int)) (str) ((i + 1)) (((@replace_Znth Int) (i) (retval) ((vnext0 ++ (a :: (@List.nil Int)))))) (retval)) X)

noncomputable def constr_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (str : (List Int)) (n : Int) (X : ((List Int) -> (Unit -> Prop))) (patn : Int) (vnext0 : (List Int)) (l0 : (List Int)) (j : Int) (i : Int) (vnext : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@constr_loop_from Int) ((0 : Int)) (str) (i) (vnext0) (j)) X)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= i)) ,
  (charArray.full patn (n + 1) (str ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext i vnext0)
  ** (intArray.full (vnext + (i * sizeof(INT))) (n - i) l0)
|--
  EX vnext_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ (List Int)) (vnext_2)) X) ”
  &&  (intArray.full vnext n vnext_2)
  ** (charArray.full patn (n + 1) (str ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (str : (List Int)) (n : Int) (X : ((List Int) -> (Unit -> Prop))) (vnext0 : (List Int)) (l0 : (List Int)) (j : Int) (i : Int) (vnext : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@constr_loop_from Int) ((0 : Int)) (str) (i) (vnext0) (j)) X)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= i)) ,
  (intArray.full vnext i vnext0)
  ** (intArray.full (vnext + (i * sizeof(INT))) (n - i) l0)
|--
  EX vnext_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ (List Int)) (vnext_2)) X) ”
  &&  (intArray.full vnext n vnext_2)
)

noncomputable def constr_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str : (List Int)) (n : Int) (X : ((List Int) -> (Unit -> Prop))) (patn : Int) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@constr_loop Int) ((0 : Int)) (str)) X)) (PreH2 : (n > (0 : Int))) (PreH3 : (n < INT_MAX)) ,
  (charArray.full patn (n + 1) (str ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@constr_loop Int) ((0 : Int)) (str)) X) ” &&
  “ (n > (0 : Int)) ” &&
  “ (n < INT_MAX) ”
  &&  (charArray.full patn (n + 1) (str ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def constr_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str : (List Int)) (n : Int) (X : ((List Int) -> (Unit -> Prop))) (patn : Int) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@constr_loop Int) ((0 : Int)) (str)) X)) (PreH2 : (n > (0 : Int))) (PreH3 : (n < INT_MAX)) ,
  (charArray.full patn (n + 1) (str ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (n > (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@constr_loop Int) ((0 : Int)) (str)) X) ” &&
  “ (n > (0 : Int)) ” &&
  “ (n < INT_MAX) ”
  &&  (charArray.full patn (n + 1) (str ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def constr_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str : (List Int)) (n : Int) (X : ((List Int) -> (Unit -> Prop))) (patn : Int) (retval : Int) (l : (List Int)) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@constr_loop Int) ((0 : Int)) (str)) X)) (PreH2 : (n > (0 : Int))) (PreH3 : (n < INT_MAX)) ,
  (intArray.full retval n l)
  ** (charArray.full patn (n + 1) (str ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@constr_loop Int) ((0 : Int)) (str)) X) ” &&
  “ (n > (0 : Int)) ” &&
  “ (n < INT_MAX) ”
  &&  (((retval + ((0 : Int) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i retval (0 : Int) (0 : Int) n l)
  ** (charArray.full patn (n + 1) (str ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def constr_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str : (List Int)) (n : Int) (X : ((List Int) -> (Unit -> Prop))) (patn : Int) (vnext0 : (List Int)) (l0 : (List Int)) (j : Int) (i : Int) (vnext : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@constr_loop_from Int) ((0 : Int)) (str) (i) (vnext0) (j)) X)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= i)) ,
  (charArray.full patn (n + 1) (str ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext i vnext0)
  ** (intArray.full (vnext + (i * sizeof(INT))) (n - i) l0)
|--
  “ (i < n) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@constr_loop_from Int) ((0 : Int)) (str) (i) (vnext0) (j)) X) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= i) ”
  &&  (((patn + (i * sizeof(CHAR)))) # Char |-> ((Znth i (str ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i patn i (0 : Int) (n + 1) (str ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext i vnext0)
  ** (intArray.full (vnext + (i * sizeof(INT))) (n - i) l0)

noncomputable def constr_partial_solve_wit_5_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (str : (List Int)) (n : Int) (X : ((List Int) -> (Unit -> Prop))) (patn : Int) (vnext0 : (List Int)) (l0 : (List Int)) (j : Int) (i : Int) (vnext : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@constr_loop_from Int) ((0 : Int)) (str) (i) (vnext0) (j)) X)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= i)) ,
  (charArray.full patn (n + 1) (str ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "patn" ) )) # Ptr |-> (patn))
  ** ((( &( "len" ) )) # Int |-> (n))
  ** ((( &( "vnext" ) )) # Ptr |-> (vnext))
  ** (intArray.full vnext i vnext0)
  ** (intArray.full (vnext + (i * sizeof(INT))) (n - i) l0)
|--
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ Int (List Int)) (((@inner_loop Int) ((0 : Int)) (str) (vnext0) ((Znth i (str ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))) (j))) (((@constr_loop_from_after Int) ((0 : Int)) (str) (i) (vnext0)))) X) ”
) ∨
(
forall (str : (List Int)) (n : Int) (X : ((List Int) -> (Unit -> Prop))) (patn : Int) (vnext0 : (List Int)) (l0 : (List Int)) (j : Int) (i : Int) (vnext : Int) ,
forall (PreH1 : (n <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (j <= INT_MAX)) (PreH4 : (n >= INT_MIN)) (PreH5 : (i >= INT_MIN)) (PreH6 : (j >= INT_MIN)) (PreH7 : (i < n)) (PreH8 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@constr_loop_from Int) ((0 : Int)) (str) (i) (vnext0) (j)) X)) (PreH9 : (n < INT_MAX)) (PreH10 : (1 <= i)) ,
  (charArray.full patn (n + 1) (str ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "patn" ) )) # Ptr |-> (patn))
  ** ((( &( "len" ) )) # Int |-> (n))
  ** ((( &( "vnext" ) )) # Ptr |-> (vnext))
  ** (intArray.full vnext i vnext0)
  ** (intArray.full (vnext + (i * sizeof(INT))) (n - i) l0)
|--
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ Int (List Int)) (((@inner_loop Int) ((0 : Int)) (str) (vnext0) ((Znth i (str ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))) (j))) (((@constr_loop_from_after Int) ((0 : Int)) (str) (i) (vnext0)))) X) ”
)

noncomputable def constr_partial_solve_wit_5_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str : (List Int)) (n : Int) (X : ((List Int) -> (Unit -> Prop))) (patn : Int) (vnext0 : (List Int)) (l0 : (List Int)) (j : Int) (i : Int) (vnext : Int) ,
forall (PreH1 : (n <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (j <= INT_MAX)) (PreH4 : (n >= INT_MIN)) (PreH5 : (i >= INT_MIN)) (PreH6 : (j >= INT_MIN)) (PreH7 : (i < n)) (PreH8 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@constr_loop_from Int) ((0 : Int)) (str) (i) (vnext0) (j)) X)) (PreH9 : (n < INT_MAX)) (PreH10 : (1 <= i)) ,
  (charArray.full patn (n + 1) (str ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "patn" ) )) # Ptr |-> (patn))
  ** ((( &( "len" ) )) # Int |-> (n))
  ** ((( &( "vnext" ) )) # Ptr |-> (vnext))
  ** (intArray.full vnext i vnext0)
  ** (intArray.full (vnext + (i * sizeof(INT))) (n - i) l0)
|--
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ Int (List Int)) (((@inner_loop Int) ((0 : Int)) (str) (vnext0) ((Znth i (str ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))) (j))) (((@constr_loop_from_after Int) ((0 : Int)) (str) (i) (vnext0)))) X) ”

noncomputable def constr_partial_solve_wit_5_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str : (List Int)) (n : Int) (X : ((List Int) -> (Unit -> Prop))) (patn : Int) (vnext0 : (List Int)) (l0 : (List Int)) (j : Int) (i : Int) (vnext : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@constr_loop_from Int) ((0 : Int)) (str) (i) (vnext0) (j)) X)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= i)) ,
  (charArray.full patn (n + 1) (str ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext i vnext0)
  ** (intArray.full (vnext + (i * sizeof(INT))) (n - i) l0)
|--
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ Int (List Int)) (((@inner_loop Int) ((0 : Int)) (str) (vnext0) ((Znth i (str ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))) (j))) (((@constr_loop_from_after Int) ((0 : Int)) (str) (i) (vnext0)))) X) ” &&
  “ (i <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (i < n) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@constr_loop_from Int) ((0 : Int)) (str) (i) (vnext0) (j)) X) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= i) ”
  &&  (charArray.full patn (n + 1) (str ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext i vnext0)
  ** (intArray.full (vnext + (i * sizeof(INT))) (n - i) l0)

noncomputable def constr_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  constr_partial_solve_wit_5_pure (programVariables := programVariables) -> constr_partial_solve_wit_5_aux (programVariables := programVariables)

noncomputable def constr_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str : (List Int)) (n : Int) (X : ((List Int) -> (Unit -> Prop))) (patn : Int) (vnext0 : (List Int)) (l0 : (List Int)) (i : Int) (vnext : Int) (retval : Int) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@applyf Int ( MonadLib.MonadErr.M  Unit (List Int))) (((@constr_loop_from_after Int) ((0 : Int)) (str) (i) (vnext0))) (retval)) X)) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < (i + 1))) (PreH4 : (i < n)) (PreH5 : (n < INT_MAX)) (PreH6 : (1 <= i)) ,
  (charArray.full patn (n + 1) (str ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext i vnext0)
  ** (intArray.full (vnext + (i * sizeof(INT))) (n - i) l0)
|--
  “ (i < n) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@applyf Int ( MonadLib.MonadErr.M  Unit (List Int))) (((@constr_loop_from_after Int) ((0 : Int)) (str) (i) (vnext0))) (retval)) X) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < (i + 1)) ” &&
  “ (i < n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= i) ”
  &&  (intArray.full (vnext + (i * sizeof(INT))) (n - i) l0)
  ** (charArray.full patn (n + 1) (str ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext i vnext0)

noncomputable def constr_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str : (List Int)) (n : Int) (X : ((List Int) -> (Unit -> Prop))) (patn : Int) (vnext0 : (List Int)) (l0 : (List Int)) (i : Int) (vnext : Int) (retval : Int) (a : Int) (l1 : (List Int)) ,
forall (PreH1 : (l0 = (a :: l1))) (PreH2 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@applyf Int ( MonadLib.MonadErr.M  Unit (List Int))) (((@constr_loop_from_after Int) ((0 : Int)) (str) (i) (vnext0))) (retval)) X)) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < (i + 1))) (PreH5 : (i < n)) (PreH6 : (n < INT_MAX)) (PreH7 : (1 <= i)) ,
  (intArray.full vnext (i + 1) (vnext0 ++ (a :: (@List.nil Int))))
  ** (intArray.full (vnext + ((i + 1) * sizeof(INT))) (n - (i + 1)) l1)
  ** (charArray.full patn (n + 1) (str ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (l0 = (a :: l1)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@applyf Int ( MonadLib.MonadErr.M  Unit (List Int))) (((@constr_loop_from_after Int) ((0 : Int)) (str) (i) (vnext0))) (retval)) X) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < (i + 1)) ” &&
  “ (i < n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= i) ”
  &&  (((vnext + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i vnext i (0 : Int) (i + 1) (vnext0 ++ (a :: (@List.nil Int))))
  ** (intArray.full (vnext + ((i + 1) * sizeof(INT))) (n - (i + 1)) l1)
  ** (charArray.full patn (n + 1) (str ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def constr_which_implies_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (l0 : (List Int)) (i : Int) (vnext : Int) ,
forall (PreH1 : (i < n)) ,
  (intArray.full (vnext + (i * sizeof(INT))) (n - i) l0)
|--
  EX a : Int, EX l1 : (List Int),
  “ (l0 = (a :: l1)) ”
  &&  (((vnext + (i * sizeof(INT)))) # Int |-> (a))
  ** (intArray.full (vnext + ((i + 1) * sizeof(INT))) (n - (i + 1)) l1)
) ∨
(
forall (n : Int) (l0 : (List Int)) (i : Int) (vnext : Int) ,
forall (PreH1 : (i < n)) ,
  (intArray.full (vnext + (i * sizeof(INT))) (n - i) l0)
|--
  EX a : Int, EX l1 : (List Int),
  “ (l0 = (a :: l1)) ”
  &&  (((vnext + (i * sizeof(INT)))) # Int |-> (a))
  ** (intArray.full (vnext + ((i + 1) * sizeof(INT))) (n - (i + 1)) l1)
)

noncomputable def match_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (patn0 : (List Int)) (text0 : (List Int)) (vnext0 : (List Int)) (n : Int) (m : Int) (X : ((Option Int) -> (Unit -> Prop))) (patn : Int) (text : Int) (vnext : Int) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@match_loop Int) ((0 : Int)) (patn0) (text0) (vnext0)) X)) (PreH2 : (n > (0 : Int))) (PreH3 : (n < INT_MAX)) (PreH4 : (m < INT_MAX)) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "patn" ) )) # Ptr |-> (patn))
  ** ((( &( "text" ) )) # Ptr |-> (text))
  ** ((( &( "vnext" ) )) # Ptr |-> (vnext))
  ** (charArray.full patn (n + 1) (patn0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full text (m + 1) (text0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext n vnext0)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def match_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (patn0 : (List Int)) (text0 : (List Int)) (vnext0 : (List Int)) (n : Int) (m : Int) (X : ((Option Int) -> (Unit -> Prop))) (patn : Int) (text : Int) (vnext : Int) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@match_loop Int) ((0 : Int)) (patn0) (text0) (vnext0)) X)) (PreH2 : (n > (0 : Int))) (PreH3 : (n < INT_MAX)) (PreH4 : (m < INT_MAX)) ,
  ((( &( "i" ) )) # Int |->_)
  ** (charArray.full patn (n + 1) (patn0 ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "patn_len" ) )) # Int |-> (n))
  ** (charArray.full text (m + 1) (text0 ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "text_len" ) )) # Int |-> (m))
  ** ((( &( "j" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "patn" ) )) # Ptr |-> (patn))
  ** ((( &( "text" ) )) # Ptr |-> (text))
  ** ((( &( "vnext" ) )) # Ptr |-> (vnext))
  ** (intArray.full vnext n vnext0)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def match_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (patn0 : (List Int)) (text0 : (List Int)) (vnext0 : (List Int)) (n : Int) (m : Int) (X : ((Option Int) -> (Unit -> Prop))) (patn : Int) (text : Int) (vnext : Int) (i : Int) (retval : Int) ,
forall (PreH1 : (retval = n)) (PreH2 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@applyf Int ( MonadLib.MonadErr.M  Unit (Option Int))) (((@match_loop_from_after Int) ((0 : Int)) (patn0) (text0) (vnext0) (i))) (retval)) X)) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < (n + 1))) (PreH5 : (i < m)) (PreH6 : (n < INT_MAX)) (PreH7 : (m < INT_MAX)) (PreH8 : (i >= (0 : Int))) (PreH9 : (n > (0 : Int))) (PreH10 : (n < INT_MAX)) (PreH11 : (m < INT_MAX)) ,
  (charArray.full patn (n + 1) (patn0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext n vnext0)
  ** (charArray.full text (m + 1) (text0 ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "j" ) )) # Int |-> (retval))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "vnext" ) )) # Ptr |-> (vnext))
  ** ((( &( "text" ) )) # Ptr |-> (text))
  ** ((( &( "patn" ) )) # Ptr |-> (patn))
  ** ((( &( "text_len" ) )) # Int |-> (m))
  ** ((( &( "patn_len" ) )) # Int |-> (n))
|--
  “ (((i - n) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((i - n) + 1)) ”

noncomputable def match_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (patn0 : (List Int)) (text0 : (List Int)) (vnext0 : (List Int)) (n : Int) (m : Int) (X : ((Option Int) -> (Unit -> Prop))) (patn : Int) (text : Int) (vnext : Int) (i : Int) (retval : Int) ,
forall (PreH1 : (retval = n)) (PreH2 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@applyf Int ( MonadLib.MonadErr.M  Unit (Option Int))) (((@match_loop_from_after Int) ((0 : Int)) (patn0) (text0) (vnext0) (i))) (retval)) X)) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < (n + 1))) (PreH5 : (i < m)) (PreH6 : (n < INT_MAX)) (PreH7 : (m < INT_MAX)) (PreH8 : (i >= (0 : Int))) (PreH9 : (n > (0 : Int))) (PreH10 : (n < INT_MAX)) (PreH11 : (m < INT_MAX)) ,
  (charArray.full patn (n + 1) (patn0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext n vnext0)
  ** (charArray.full text (m + 1) (text0 ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "j" ) )) # Int |-> (retval))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "vnext" ) )) # Ptr |-> (vnext))
  ** ((( &( "text" ) )) # Ptr |-> (text))
  ** ((( &( "patn" ) )) # Ptr |-> (patn))
  ** ((( &( "text_len" ) )) # Int |-> (m))
  ** ((( &( "patn_len" ) )) # Int |-> (n))
|--
  “ ((i - n) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - n)) ”

noncomputable def match_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (patn0 : (List Int)) (text0 : (List Int)) (vnext0 : (List Int)) (n : Int) (m : Int) (X : ((Option Int) -> (Unit -> Prop))) (patn : Int) (text : Int) (vnext : Int) (i : Int) (retval : Int) ,
forall (PreH1 : (retval = n)) (PreH2 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@applyf Int ( MonadLib.MonadErr.M  Unit (Option Int))) (((@match_loop_from_after Int) ((0 : Int)) (patn0) (text0) (vnext0) (i))) (retval)) X)) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < (n + 1))) (PreH5 : (i < m)) (PreH6 : (n < INT_MAX)) (PreH7 : (m < INT_MAX)) (PreH8 : (i >= (0 : Int))) (PreH9 : (n > (0 : Int))) (PreH10 : (n < INT_MAX)) (PreH11 : (m < INT_MAX)) ,
  (charArray.full patn (n + 1) (patn0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext n vnext0)
  ** (charArray.full text (m + 1) (text0 ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "j" ) )) # Int |-> (retval))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "vnext" ) )) # Ptr |-> (vnext))
  ** ((( &( "text" ) )) # Ptr |-> (text))
  ** ((( &( "patn" ) )) # Ptr |-> (patn))
  ** ((( &( "text_len" ) )) # Int |-> (m))
  ** ((( &( "patn_len" ) )) # Int |-> (n))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def match_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (patn0 : (List Int)) (text0 : (List Int)) (vnext0 : (List Int)) (n : Int) (m : Int) (X : ((Option Int) -> (Unit -> Prop))) (patn : Int) (text : Int) (vnext : Int) (i : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ n)) (PreH2 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@applyf Int ( MonadLib.MonadErr.M  Unit (Option Int))) (((@match_loop_from_after Int) ((0 : Int)) (patn0) (text0) (vnext0) (i))) (retval)) X)) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < (n + 1))) (PreH5 : (i < m)) (PreH6 : (n < INT_MAX)) (PreH7 : (m < INT_MAX)) (PreH8 : (i >= (0 : Int))) (PreH9 : (n > (0 : Int))) (PreH10 : (n < INT_MAX)) (PreH11 : (m < INT_MAX)) ,
  (charArray.full patn (n + 1) (patn0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext n vnext0)
  ** (charArray.full text (m + 1) (text0 ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "j" ) )) # Int |-> (retval))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "vnext" ) )) # Ptr |-> (vnext))
  ** ((( &( "text" ) )) # Ptr |-> (text))
  ** ((( &( "patn" ) )) # Ptr |-> (patn))
  ** ((( &( "text_len" ) )) # Int |-> (m))
  ** ((( &( "patn_len" ) )) # Int |-> (n))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def match_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (patn0 : (List Int)) (text0 : (List Int)) (vnext0 : (List Int)) (n : Int) (m : Int) (X : ((Option Int) -> (Unit -> Prop))) (patn : Int) (text : Int) (vnext : Int) (i : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ n)) (PreH2 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@applyf Int ( MonadLib.MonadErr.M  Unit (Option Int))) (((@match_loop_from_after Int) ((0 : Int)) (patn0) (text0) (vnext0) (i))) (retval)) X)) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < (n + 1))) (PreH5 : (i < m)) (PreH6 : (n < INT_MAX)) (PreH7 : (m < INT_MAX)) (PreH8 : (i >= (0 : Int))) (PreH9 : (n > (0 : Int))) (PreH10 : (n < INT_MAX)) (PreH11 : (m < INT_MAX)) ,
  (charArray.full patn (n + 1) (patn0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext n vnext0)
  ** (charArray.full text (m + 1) (text0 ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "j" ) )) # Int |-> (retval))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "vnext" ) )) # Ptr |-> (vnext))
  ** ((( &( "text" ) )) # Ptr |-> (text))
  ** ((( &( "patn" ) )) # Ptr |-> (patn))
  ** ((( &( "text_len" ) )) # Int |-> (m))
  ** ((( &( "patn_len" ) )) # Int |-> (n))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def match_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (patn0 : (List Int)) (text0 : (List Int)) (vnext0 : (List Int)) (n : Int) (m : Int) (X : ((Option Int) -> (Unit -> Prop))) (patn : Int) (text : Int) (vnext : Int) (j : Int) (i : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@match_loop_from Int) ((0 : Int)) (patn0) (text0) (vnext0) (i) (j)) X)) (PreH3 : (n < INT_MAX)) (PreH4 : (m < INT_MAX)) (PreH5 : (i >= (0 : Int))) (PreH6 : (n > (0 : Int))) (PreH7 : (n < INT_MAX)) (PreH8 : (m < INT_MAX)) ,
  ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "vnext" ) )) # Ptr |-> (vnext))
  ** ((( &( "text" ) )) # Ptr |-> (text))
  ** ((( &( "patn" ) )) # Ptr |-> (patn))
  ** ((( &( "text_len" ) )) # Int |-> (m))
  ** ((( &( "patn_len" ) )) # Int |-> (n))
  ** (charArray.full patn (n + 1) (patn0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full text (m + 1) (text0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext n vnext0)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def match_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (patn0 : (List Int)) (text0 : (List Int)) (vnext0 : (List Int)) (n : Int) (m : Int) (X : ((Option Int) -> (Unit -> Prop))) (patn : Int) (text : Int) (vnext : Int) (j : Int) (i : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@match_loop_from Int) ((0 : Int)) (patn0) (text0) (vnext0) (i) (j)) X)) (PreH3 : (n < INT_MAX)) (PreH4 : (m < INT_MAX)) (PreH5 : (i >= (0 : Int))) (PreH6 : (n > (0 : Int))) (PreH7 : (n < INT_MAX)) (PreH8 : (m < INT_MAX)) ,
  ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "vnext" ) )) # Ptr |-> (vnext))
  ** ((( &( "text" ) )) # Ptr |-> (text))
  ** ((( &( "patn" ) )) # Ptr |-> (patn))
  ** ((( &( "text_len" ) )) # Int |-> (m))
  ** ((( &( "patn_len" ) )) # Int |-> (n))
  ** (charArray.full patn (n + 1) (patn0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full text (m + 1) (text0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext n vnext0)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def match_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (patn0 : (List Int)) (text0 : (List Int)) (vnext0 : (List Int)) (n : Int) (m : Int) (X : ((Option Int) -> (Unit -> Prop))) (patn : Int) (text : Int) (vnext : Int) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@match_loop Int) ((0 : Int)) (patn0) (text0) (vnext0)) X)) (PreH2 : (n > (0 : Int))) (PreH3 : (n < INT_MAX)) (PreH4 : (m < INT_MAX)) ,
  (charArray.full patn (n + 1) (patn0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full text (m + 1) (text0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext n vnext0)
|--
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@match_loop_from Int) ((0 : Int)) (patn0) (text0) (vnext0) ((0 : Int)) ((0 : Int))) X) ” &&
  “ (n < INT_MAX) ” &&
  “ (m < INT_MAX) ” &&
  “ ((0 : Int) >= (0 : Int)) ” &&
  “ (n > (0 : Int)) ” &&
  “ (n < INT_MAX) ” &&
  “ (m < INT_MAX) ”
  &&  (charArray.full patn (n + 1) (patn0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full text (m + 1) (text0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext n vnext0)
) ∨
(
forall (patn0 : (List Int)) (text0 : (List Int)) (vnext0 : (List Int)) (n : Int) (m : Int) (X : ((Option Int) -> (Unit -> Prop))) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@match_loop Int) ((0 : Int)) (patn0) (text0) (vnext0)) X)) (PreH2 : (n > (0 : Int))) (PreH3 : (n < INT_MAX)) (PreH4 : (m < INT_MAX)) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@match_loop_from Int) ((0 : Int)) (patn0) (text0) (vnext0) ((0 : Int)) ((0 : Int))) X) ”
  &&  emp
)

noncomputable def match_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (patn0 : (List Int)) (text0 : (List Int)) (vnext0 : (List Int)) (n : Int) (m : Int) (X : ((Option Int) -> (Unit -> Prop))) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@match_loop Int) ((0 : Int)) (patn0) (text0) (vnext0)) X)) (PreH2 : (n > (0 : Int))) (PreH3 : (n < INT_MAX)) (PreH4 : (m < INT_MAX)) ,
  ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@match_loop_from Int) ((0 : Int)) (patn0) (text0) (vnext0) ((0 : Int)) ((0 : Int))) X)

noncomputable def match_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (patn0 : (List Int)) (text0 : (List Int)) (vnext0 : (List Int)) (n : Int) (m : Int) (X : ((Option Int) -> (Unit -> Prop))) (patn : Int) (text : Int) (vnext : Int) (i : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ n)) (PreH2 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@applyf Int ( MonadLib.MonadErr.M  Unit (Option Int))) (((@match_loop_from_after Int) ((0 : Int)) (patn0) (text0) (vnext0) (i))) (retval)) X)) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < (n + 1))) (PreH5 : (i < m)) (PreH6 : (n < INT_MAX)) (PreH7 : (m < INT_MAX)) (PreH8 : (i >= (0 : Int))) (PreH9 : (n > (0 : Int))) (PreH10 : (n < INT_MAX)) (PreH11 : (m < INT_MAX)) ,
  (charArray.full patn (n + 1) (patn0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext n vnext0)
  ** (charArray.full text (m + 1) (text0 ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@match_loop_from Int) ((0 : Int)) (patn0) (text0) (vnext0) ((i + 1)) (retval)) X) ” &&
  “ (n < INT_MAX) ” &&
  “ (m < INT_MAX) ” &&
  “ ((i + 1) >= (0 : Int)) ” &&
  “ (n > (0 : Int)) ” &&
  “ (n < INT_MAX) ” &&
  “ (m < INT_MAX) ”
  &&  (charArray.full patn (n + 1) (patn0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full text (m + 1) (text0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext n vnext0)
) ∨
(
forall (patn0 : (List Int)) (text0 : (List Int)) (vnext0 : (List Int)) (n : Int) (m : Int) (X : ((Option Int) -> (Unit -> Prop))) (i : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ n)) (PreH2 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@applyf Int ( MonadLib.MonadErr.M  Unit (Option Int))) (((@match_loop_from_after Int) ((0 : Int)) (patn0) (text0) (vnext0) (i))) (retval)) X)) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < (n + 1))) (PreH5 : (i < m)) (PreH6 : (n < INT_MAX)) (PreH7 : (m < INT_MAX)) (PreH8 : (i >= (0 : Int))) (PreH9 : (n > (0 : Int))) (PreH10 : (n < INT_MAX)) (PreH11 : (m < INT_MAX)) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@match_loop_from Int) ((0 : Int)) (patn0) (text0) (vnext0) ((i + 1)) (retval)) X) ”
  &&  emp
)

noncomputable def match_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (patn0 : (List Int)) (text0 : (List Int)) (vnext0 : (List Int)) (n : Int) (m : Int) (X : ((Option Int) -> (Unit -> Prop))) (i : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ n)) (PreH2 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@applyf Int ( MonadLib.MonadErr.M  Unit (Option Int))) (((@match_loop_from_after Int) ((0 : Int)) (patn0) (text0) (vnext0) (i))) (retval)) X)) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < (n + 1))) (PreH5 : (i < m)) (PreH6 : (n < INT_MAX)) (PreH7 : (m < INT_MAX)) (PreH8 : (i >= (0 : Int))) (PreH9 : (n > (0 : Int))) (PreH10 : (n < INT_MAX)) (PreH11 : (m < INT_MAX)) ,
  ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@match_loop_from Int) ((0 : Int)) (patn0) (text0) (vnext0) ((i + 1)) (retval)) X)

noncomputable def match_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (patn0 : (List Int)) (text0 : (List Int)) (vnext0 : (List Int)) (n : Int) (m : Int) (X : ((Option Int) -> (Unit -> Prop))) (patn : Int) (text : Int) (vnext : Int) (j : Int) (i : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@match_loop_from Int) ((0 : Int)) (patn0) (text0) (vnext0) (i) (j)) X)) (PreH3 : (n < INT_MAX)) (PreH4 : (m < INT_MAX)) (PreH5 : (i >= (0 : Int))) (PreH6 : (n > (0 : Int))) (PreH7 : (n < INT_MAX)) (PreH8 : (m < INT_MAX)) ,
  (charArray.full patn (n + 1) (patn0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full text (m + 1) (text0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext n vnext0)
|--
  EX ret : (Option Int),
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ (Option Int)) (ret)) X) ” &&
  “ ((-1) = (option_int_repr (ret))) ”
  &&  (charArray.full patn (n + 1) (patn0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full text (m + 1) (text0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext n vnext0)
) ∨
(
forall (patn0 : (List Int)) (text0 : (List Int)) (vnext0 : (List Int)) (n : Int) (m : Int) (X : ((Option Int) -> (Unit -> Prop))) (j : Int) (i : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@match_loop_from Int) ((0 : Int)) (patn0) (text0) (vnext0) (i) (j)) X)) (PreH3 : (n < INT_MAX)) (PreH4 : (m < INT_MAX)) (PreH5 : (i >= (0 : Int))) (PreH6 : (n > (0 : Int))) (PreH7 : (n < INT_MAX)) (PreH8 : (m < INT_MAX)) ,
  TT && emp 
|--
  EX ret : (Option Int),
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ (Option Int)) (ret)) X) ” &&
  “ ((-1) = (option_int_repr (ret))) ”
  &&  emp
)

noncomputable def match_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (patn0 : (List Int)) (text0 : (List Int)) (vnext0 : (List Int)) (n : Int) (m : Int) (X : ((Option Int) -> (Unit -> Prop))) (patn : Int) (text : Int) (vnext : Int) (i : Int) (retval : Int) ,
forall (PreH1 : (retval = n)) (PreH2 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@applyf Int ( MonadLib.MonadErr.M  Unit (Option Int))) (((@match_loop_from_after Int) ((0 : Int)) (patn0) (text0) (vnext0) (i))) (retval)) X)) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < (n + 1))) (PreH5 : (i < m)) (PreH6 : (n < INT_MAX)) (PreH7 : (m < INT_MAX)) (PreH8 : (i >= (0 : Int))) (PreH9 : (n > (0 : Int))) (PreH10 : (n < INT_MAX)) (PreH11 : (m < INT_MAX)) ,
  (charArray.full patn (n + 1) (patn0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext n vnext0)
  ** (charArray.full text (m + 1) (text0 ++ ((0 : Int) :: (@List.nil Int))))
|--
  EX ret : (Option Int),
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ (Option Int)) (ret)) X) ” &&
  “ (((i - n) + 1) = (option_int_repr (ret))) ”
  &&  (charArray.full patn (n + 1) (patn0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full text (m + 1) (text0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext n vnext0)
) ∨
(
forall (patn0 : (List Int)) (text0 : (List Int)) (vnext0 : (List Int)) (n : Int) (m : Int) (X : ((Option Int) -> (Unit -> Prop))) (i : Int) (retval : Int) ,
forall (PreH1 : (retval = n)) (PreH2 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@applyf Int ( MonadLib.MonadErr.M  Unit (Option Int))) (((@match_loop_from_after Int) ((0 : Int)) (patn0) (text0) (vnext0) (i))) (retval)) X)) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < (n + 1))) (PreH5 : (i < m)) (PreH6 : (n < INT_MAX)) (PreH7 : (m < INT_MAX)) (PreH8 : (i >= (0 : Int))) (PreH9 : (n > (0 : Int))) (PreH10 : (n < INT_MAX)) (PreH11 : (m < INT_MAX)) ,
  TT && emp 
|--
  EX ret : (Option Int),
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ (Option Int)) (ret)) X) ” &&
  “ (((i - n) + 1) = (option_int_repr (ret))) ”
  &&  emp
)

noncomputable def match_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (patn0 : (List Int)) (text0 : (List Int)) (vnext0 : (List Int)) (n : Int) (m : Int) (X : ((Option Int) -> (Unit -> Prop))) (patn : Int) (text : Int) (vnext : Int) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@match_loop Int) ((0 : Int)) (patn0) (text0) (vnext0)) X)) (PreH2 : (n > (0 : Int))) (PreH3 : (n < INT_MAX)) (PreH4 : (m < INT_MAX)) ,
  (charArray.full patn (n + 1) (patn0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full text (m + 1) (text0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext n vnext0)
|--
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@match_loop Int) ((0 : Int)) (patn0) (text0) (vnext0)) X) ” &&
  “ (n > (0 : Int)) ” &&
  “ (n < INT_MAX) ” &&
  “ (m < INT_MAX) ”
  &&  (charArray.full text (m + 1) (text0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full patn (n + 1) (patn0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext n vnext0)

noncomputable def match_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (patn0 : (List Int)) (text0 : (List Int)) (vnext0 : (List Int)) (n : Int) (m : Int) (X : ((Option Int) -> (Unit -> Prop))) (patn : Int) (text : Int) (vnext : Int) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@match_loop Int) ((0 : Int)) (patn0) (text0) (vnext0)) X)) (PreH2 : (n > (0 : Int))) (PreH3 : (n < INT_MAX)) (PreH4 : (m < INT_MAX)) ,
  (charArray.full text (m + 1) (text0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full patn (n + 1) (patn0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext n vnext0)
|--
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@match_loop Int) ((0 : Int)) (patn0) (text0) (vnext0)) X) ” &&
  “ (n > (0 : Int)) ” &&
  “ (n < INT_MAX) ” &&
  “ (m < INT_MAX) ”
  &&  (charArray.full patn (n + 1) (patn0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full text (m + 1) (text0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext n vnext0)

noncomputable def match_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (patn0 : (List Int)) (text0 : (List Int)) (vnext0 : (List Int)) (n : Int) (m : Int) (X : ((Option Int) -> (Unit -> Prop))) (patn : Int) (text : Int) (vnext : Int) (j : Int) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@match_loop_from Int) ((0 : Int)) (patn0) (text0) (vnext0) (i) (j)) X)) (PreH3 : (n < INT_MAX)) (PreH4 : (m < INT_MAX)) (PreH5 : (i >= (0 : Int))) (PreH6 : (n > (0 : Int))) (PreH7 : (n < INT_MAX)) (PreH8 : (m < INT_MAX)) ,
  (charArray.full patn (n + 1) (patn0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full text (m + 1) (text0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext n vnext0)
|--
  “ (i < m) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@match_loop_from Int) ((0 : Int)) (patn0) (text0) (vnext0) (i) (j)) X) ” &&
  “ (n < INT_MAX) ” &&
  “ (m < INT_MAX) ” &&
  “ (i >= (0 : Int)) ” &&
  “ (n > (0 : Int)) ” &&
  “ (n < INT_MAX) ” &&
  “ (m < INT_MAX) ”
  &&  (((text + (i * sizeof(CHAR)))) # Char |-> ((Znth i (text0 ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i text i (0 : Int) (m + 1) (text0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full patn (n + 1) (patn0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext n vnext0)

noncomputable def match_partial_solve_wit_4_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (patn0 : (List Int)) (text0 : (List Int)) (vnext0 : (List Int)) (n : Int) (m : Int) (X : ((Option Int) -> (Unit -> Prop))) (patn : Int) (text : Int) (vnext : Int) (j : Int) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@match_loop_from Int) ((0 : Int)) (patn0) (text0) (vnext0) (i) (j)) X)) (PreH3 : (n < INT_MAX)) (PreH4 : (m < INT_MAX)) (PreH5 : (i >= (0 : Int))) (PreH6 : (n > (0 : Int))) (PreH7 : (n < INT_MAX)) (PreH8 : (m < INT_MAX)) ,
  (charArray.full text (m + 1) (text0 ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "vnext" ) )) # Ptr |-> (vnext))
  ** ((( &( "text" ) )) # Ptr |-> (text))
  ** ((( &( "patn" ) )) # Ptr |-> (patn))
  ** ((( &( "text_len" ) )) # Int |-> (m))
  ** ((( &( "patn_len" ) )) # Int |-> (n))
  ** (charArray.full patn (n + 1) (patn0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext n vnext0)
|--
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ Int (Option Int)) (((@inner_loop Int) ((0 : Int)) (patn0) (vnext0) ((Znth i (text0 ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))) (j))) (((@match_loop_from_after Int) ((0 : Int)) (patn0) (text0) (vnext0) (i)))) X) ”
) ∨
(
forall (patn0 : (List Int)) (text0 : (List Int)) (vnext0 : (List Int)) (n : Int) (m : Int) (X : ((Option Int) -> (Unit -> Prop))) (patn : Int) (text : Int) (vnext : Int) (j : Int) (i : Int) ,
forall (PreH1 : (n <= INT_MAX)) (PreH2 : (m <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (j <= INT_MAX)) (PreH5 : (n >= INT_MIN)) (PreH6 : (m >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (j >= INT_MIN)) (PreH9 : (i < m)) (PreH10 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@match_loop_from Int) ((0 : Int)) (patn0) (text0) (vnext0) (i) (j)) X)) (PreH11 : (n < INT_MAX)) (PreH12 : (m < INT_MAX)) (PreH13 : (i >= (0 : Int))) (PreH14 : (n > (0 : Int))) (PreH15 : (n < INT_MAX)) (PreH16 : (m < INT_MAX)) ,
  (charArray.full text (m + 1) (text0 ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "vnext" ) )) # Ptr |-> (vnext))
  ** ((( &( "text" ) )) # Ptr |-> (text))
  ** ((( &( "patn" ) )) # Ptr |-> (patn))
  ** ((( &( "text_len" ) )) # Int |-> (m))
  ** ((( &( "patn_len" ) )) # Int |-> (n))
  ** (charArray.full patn (n + 1) (patn0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext n vnext0)
|--
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ Int (Option Int)) (((@inner_loop Int) ((0 : Int)) (patn0) (vnext0) ((Znth i (text0 ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))) (j))) (((@match_loop_from_after Int) ((0 : Int)) (patn0) (text0) (vnext0) (i)))) X) ”
)

noncomputable def match_partial_solve_wit_4_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (patn0 : (List Int)) (text0 : (List Int)) (vnext0 : (List Int)) (n : Int) (m : Int) (X : ((Option Int) -> (Unit -> Prop))) (patn : Int) (text : Int) (vnext : Int) (j : Int) (i : Int) ,
forall (PreH1 : (n <= INT_MAX)) (PreH2 : (m <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (j <= INT_MAX)) (PreH5 : (n >= INT_MIN)) (PreH6 : (m >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (j >= INT_MIN)) (PreH9 : (i < m)) (PreH10 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@match_loop_from Int) ((0 : Int)) (patn0) (text0) (vnext0) (i) (j)) X)) (PreH11 : (n < INT_MAX)) (PreH12 : (m < INT_MAX)) (PreH13 : (i >= (0 : Int))) (PreH14 : (n > (0 : Int))) (PreH15 : (n < INT_MAX)) (PreH16 : (m < INT_MAX)) ,
  (charArray.full text (m + 1) (text0 ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "vnext" ) )) # Ptr |-> (vnext))
  ** ((( &( "text" ) )) # Ptr |-> (text))
  ** ((( &( "patn" ) )) # Ptr |-> (patn))
  ** ((( &( "text_len" ) )) # Int |-> (m))
  ** ((( &( "patn_len" ) )) # Int |-> (n))
  ** (charArray.full patn (n + 1) (patn0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext n vnext0)
|--
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ Int (Option Int)) (((@inner_loop Int) ((0 : Int)) (patn0) (vnext0) ((Znth i (text0 ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))) (j))) (((@match_loop_from_after Int) ((0 : Int)) (patn0) (text0) (vnext0) (i)))) X) ”

noncomputable def match_partial_solve_wit_4_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (patn0 : (List Int)) (text0 : (List Int)) (vnext0 : (List Int)) (n : Int) (m : Int) (X : ((Option Int) -> (Unit -> Prop))) (patn : Int) (text : Int) (vnext : Int) (j : Int) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@match_loop_from Int) ((0 : Int)) (patn0) (text0) (vnext0) (i) (j)) X)) (PreH3 : (n < INT_MAX)) (PreH4 : (m < INT_MAX)) (PreH5 : (i >= (0 : Int))) (PreH6 : (n > (0 : Int))) (PreH7 : (n < INT_MAX)) (PreH8 : (m < INT_MAX)) ,
  (charArray.full text (m + 1) (text0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full patn (n + 1) (patn0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext n vnext0)
|--
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ Int (Option Int)) (((@inner_loop Int) ((0 : Int)) (patn0) (vnext0) ((Znth i (text0 ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))) (j))) (((@match_loop_from_after Int) ((0 : Int)) (patn0) (text0) (vnext0) (i)))) X) ” &&
  “ (n <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (i < m) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@match_loop_from Int) ((0 : Int)) (patn0) (text0) (vnext0) (i) (j)) X) ” &&
  “ (n < INT_MAX) ” &&
  “ (m < INT_MAX) ” &&
  “ (i >= (0 : Int)) ” &&
  “ (n > (0 : Int)) ” &&
  “ (n < INT_MAX) ” &&
  “ (m < INT_MAX) ”
  &&  (charArray.full patn (n + 1) (patn0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext n vnext0)
  ** (charArray.full text (m + 1) (text0 ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def match_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  match_partial_solve_wit_4_pure (programVariables := programVariables) -> match_partial_solve_wit_4_aux (programVariables := programVariables)

noncomputable def main_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (patn0 : (List Int)) (text0 : (List Int)) (n : Int) (m : Int) (patn : Int) (text : Int) (retval : Int) (vnext : (List Int)) ,
forall (PreH1 : ((@is_prefix_func Int) vnext patn0)) (PreH2 : (n > (0 : Int))) (PreH3 : (n < INT_MAX)) (PreH4 : (m < INT_MAX)) ,
  (intArray.full retval n vnext)
  ** (charArray.full patn (n + 1) (patn0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full text (m + 1) (text0 ++ ((0 : Int) :: (@List.nil Int))))
|--
  EX vnext0 : (List Int),
  “ ((@is_prefix_func Int) vnext0 patn0) ” &&
  “ (n > (0 : Int)) ” &&
  “ (n < INT_MAX) ” &&
  “ (m < INT_MAX) ”
  &&  (charArray.full patn (n + 1) (patn0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full text (m + 1) (text0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full retval n vnext0)

noncomputable def main_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (patn0 : (List Int)) (text0 : (List Int)) (n : Int) (m : Int) (patn : Int) (text : Int) (vnext0 : (List Int)) (retval : Int) ,
forall (PreH1 : (retval = (-1))) (PreH2 : ((@no_occurance Int) patn0 text0)) (PreH3 : ((@is_prefix_func Int) vnext0 patn0)) (PreH4 : (n > (0 : Int))) (PreH5 : (n < INT_MAX)) (PreH6 : (m < INT_MAX)) ,
  (charArray.full patn (n + 1) (patn0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full text (m + 1) (text0 ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (retval = (-1)) ” &&
  “ ((@no_occurance Int) patn0 text0) ”
  &&  (charArray.full patn (n + 1) (patn0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full text (m + 1) (text0 ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def main_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (patn0 : (List Int)) (text0 : (List Int)) (n : Int) (m : Int) (patn : Int) (text : Int) (vnext0 : (List Int)) (retval : Int) ,
forall (PreH1 : (retval >= (0 : Int))) (PreH2 : ((@first_occur Int) patn0 text0 retval)) (PreH3 : ((@is_prefix_func Int) vnext0 patn0)) (PreH4 : (n > (0 : Int))) (PreH5 : (n < INT_MAX)) (PreH6 : (m < INT_MAX)) ,
  (charArray.full patn (n + 1) (patn0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full text (m + 1) (text0 ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (retval >= (0 : Int)) ” &&
  “ ((@first_occur Int) patn0 text0 retval) ”
  &&  (charArray.full patn (n + 1) (patn0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full text (m + 1) (text0 ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def main_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (patn0 : (List Int)) (text0 : (List Int)) (n : Int) (m : Int) (patn : Int) (text : Int) ,
forall (PreH1 : (n > (0 : Int))) (PreH2 : (n < INT_MAX)) (PreH3 : (m < INT_MAX)) ,
  (charArray.full patn (n + 1) (patn0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full text (m + 1) (text0 ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (n > (0 : Int)) ” &&
  “ (n < INT_MAX) ” &&
  “ (n > (0 : Int)) ” &&
  “ (n < INT_MAX) ” &&
  “ (m < INT_MAX) ”
  &&  (charArray.full patn (n + 1) (patn0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full text (m + 1) (text0 ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def main_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (patn0 : (List Int)) (text0 : (List Int)) (n : Int) (m : Int) (patn : Int) (text : Int) (vnext0 : (List Int)) (vnext : Int) ,
forall (PreH1 : ((@is_prefix_func Int) vnext0 patn0)) (PreH2 : (n > (0 : Int))) (PreH3 : (n < INT_MAX)) (PreH4 : (m < INT_MAX)) ,
  (charArray.full patn (n + 1) (patn0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full text (m + 1) (text0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext n vnext0)
|--
  “ ((@is_prefix_func Int) vnext0 patn0) ” &&
  “ (n > (0 : Int)) ” &&
  “ (n < INT_MAX) ” &&
  “ (m < INT_MAX) ” &&
  “ ((@is_prefix_func Int) vnext0 patn0) ” &&
  “ (n > (0 : Int)) ” &&
  “ (n < INT_MAX) ” &&
  “ (m < INT_MAX) ”
  &&  (charArray.full patn (n + 1) (patn0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full text (m + 1) (text0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext n vnext0)

noncomputable def main_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (patn0 : (List Int)) (text0 : (List Int)) (n : Int) (m : Int) (patn : Int) (text : Int) (vnext0 : (List Int)) (vnext : Int) (retval : Int) ,
forall (PreH1 : (retval = (-1))) (PreH2 : ((@no_occurance Int) patn0 text0)) (PreH3 : ((@is_prefix_func Int) vnext0 patn0)) (PreH4 : (n > (0 : Int))) (PreH5 : (n < INT_MAX)) (PreH6 : (m < INT_MAX)) ,
  (charArray.full patn (n + 1) (patn0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full text (m + 1) (text0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext n vnext0)
|--
  “ (retval = (-1)) ” &&
  “ ((@no_occurance Int) patn0 text0) ” &&
  “ ((@is_prefix_func Int) vnext0 patn0) ” &&
  “ (n > (0 : Int)) ” &&
  “ (n < INT_MAX) ” &&
  “ (m < INT_MAX) ”
  &&  (intArray.full vnext n vnext0)
  ** (charArray.full patn (n + 1) (patn0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full text (m + 1) (text0 ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def main_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (patn0 : (List Int)) (text0 : (List Int)) (n : Int) (m : Int) (patn : Int) (text : Int) (vnext0 : (List Int)) (vnext : Int) (retval : Int) ,
forall (PreH1 : (retval >= (0 : Int))) (PreH2 : ((@first_occur Int) patn0 text0 retval)) (PreH3 : ((@is_prefix_func Int) vnext0 patn0)) (PreH4 : (n > (0 : Int))) (PreH5 : (n < INT_MAX)) (PreH6 : (m < INT_MAX)) ,
  (charArray.full patn (n + 1) (patn0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full text (m + 1) (text0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext n vnext0)
|--
  “ (retval >= (0 : Int)) ” &&
  “ ((@first_occur Int) patn0 text0 retval) ” &&
  “ ((@is_prefix_func Int) vnext0 patn0) ” &&
  “ (n > (0 : Int)) ” &&
  “ (n < INT_MAX) ” &&
  “ (m < INT_MAX) ”
  &&  (intArray.full vnext n vnext0)
  ** (charArray.full patn (n + 1) (patn0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full text (m + 1) (text0 ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def match_low_level_spec_entail_high_level_spec [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (patn0 : (List Int)) (text0 : (List Int)) (vnext0 : (List Int)) (n : Int) (m : Int) (patn : Int) (text : Int) (vnext : Int) ,
  (“ ((@is_prefix_func Int) vnext0 patn0) ” &&
  “ (n > (0 : Int)) ” &&
  “ (n < INT_MAX) ” &&
  “ (m < INT_MAX) ”
  &&  (charArray.full patn (n + 1) (patn0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full text (m + 1) (text0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext n vnext0))
|--
  EX patn0_2 : (List Int),
  EX text0_2 : (List Int),
  EX vnext0_2 : (List Int),
  EX n_2 : Int,
  EX m_2 : Int,
  EX X : ((Option Int) -> (Unit -> Prop)),
  (“ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@match_loop Int) ((0 : Int)) (patn0_2) (text0_2) (vnext0_2)) X) ” &&
  “ (n_2 > (0 : Int)) ” &&
  “ (n_2 < INT_MAX) ” &&
  “ (m_2 < INT_MAX) ”
  &&  (charArray.full patn (n_2 + 1) (patn0_2 ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full text (m_2 + 1) (text0_2 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext n_2 vnext0_2))
  **
  (ALL retval : Int,
  (EX ret : (Option Int),
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ (Option Int)) (ret)) X) ” &&
  “ (retval = (option_int_repr (ret))) ”
  &&  (charArray.full patn (n_2 + 1) (patn0_2 ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full text (m_2 + 1) (text0_2 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext n_2 vnext0_2))
  -*
  ((“ (retval = (-1)) ” &&
  “ ((@no_occurance Int) patn0 text0) ”
  &&  (charArray.full patn (n + 1) (patn0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full text (m + 1) (text0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext n vnext0))
  ||
  (“ (retval >= (0 : Int)) ” &&
  “ ((@first_occur Int) patn0 text0 retval) ”
  &&  (charArray.full patn (n + 1) (patn0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full text (m + 1) (text0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext n vnext0))))

noncomputable def constr_low_level_spec_entail_high_level_spec [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str : (List Int)) (n : Int) (patn : Int) ,
  (“ (n > (0 : Int)) ” &&
  “ (n < INT_MAX) ”
  &&  (charArray.full patn (n + 1) (str ++ ((0 : Int) :: (@List.nil Int)))))
|--
  EX str_2 : (List Int),
  EX n_2 : Int,
  EX X : ((List Int) -> (Unit -> Prop)),
  (“ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@constr_loop Int) ((0 : Int)) (str_2)) X) ” &&
  “ (n_2 > (0 : Int)) ” &&
  “ (n_2 < INT_MAX) ”
  &&  (charArray.full patn (n_2 + 1) (str_2 ++ ((0 : Int) :: (@List.nil Int)))))
  **
  (ALL retval : Int,
  (EX vnext_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ (List Int)) (vnext_2)) X) ”
  &&  (intArray.full retval n_2 vnext_2)
  ** (charArray.full patn (n_2 + 1) (str_2 ++ ((0 : Int) :: (@List.nil Int)))))
  -*
  (EX vnext : (List Int),
  “ ((@is_prefix_func Int) vnext str) ”
  &&  (intArray.full retval n vnext)
  ** (charArray.full patn (n + 1) (str ++ ((0 : Int) :: (@List.nil Int))))))

noncomputable def inner_low_level_spec_entail_bind_spec [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (B : Type) (str0 : (List Int)) (vnext0 : (List Int)) (n : Int) (m : Int) (X : ((B) -> (Unit -> Prop))) (f : (Int -> ( MonadLib.MonadErr.M  Unit (B)))) (str : Int) (vnext : Int) (ch : Int) (j : Int) ,
  (“ ((@MonadLib.safeExec Unit (B)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ Int (B)) (((@inner_loop Int) ((0 : Int)) (str0) (vnext0) (ch) (j))) (f)) X) ” &&
  “ (m <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (charArray.full str (n + 1) (str0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext m vnext0))
|--
  EX str0_2 : (List Int),
  EX vnext0_2 : (List Int),
  EX n_2 : Int,
  EX m_2 : Int,
  EX X_2 : (Int -> (Unit -> Prop)),
  (“ ((@MonadLib.safeExec Unit Int) (@MonadLib.ATrue Unit) ((@inner_loop Int) ((0 : Int)) (str0_2) (vnext0_2) (ch) (j)) X_2) ” &&
  “ (m_2 <= n_2) ” &&
  “ (n_2 < INT_MAX) ”
  &&  (charArray.full str (n_2 + 1) (str0_2 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext m_2 vnext0_2))
  **
  (ALL retval : Int,
  (“ ((@MonadLib.safeExec Unit Int) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ Int) (retval)) X_2) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < (m_2 + 1)) ”
  &&  (charArray.full str (n_2 + 1) (str0_2 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext m_2 vnext0_2))
  -*
  (“ ((@MonadLib.safeExec Unit (B)) (@MonadLib.ATrue Unit) ((@applyf Int ( MonadLib.MonadErr.M  Unit (B))) (f) (retval)) X) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < (m + 1)) ”
  &&  (charArray.full str (n + 1) (str0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext m vnext0)))


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_inner_safety_wit_1 : inner_safety_wit_1 (programVariables := programVariables)
  proof_of_inner_safety_wit_2 : inner_safety_wit_2 (programVariables := programVariables)
  proof_of_inner_safety_wit_3 : inner_safety_wit_3 (programVariables := programVariables)
  proof_of_inner_safety_wit_4 : inner_safety_wit_4 (programVariables := programVariables)
  proof_of_inner_safety_wit_5 : inner_safety_wit_5 (programVariables := programVariables)
  proof_of_inner_safety_wit_6 : inner_safety_wit_6 (programVariables := programVariables)
  proof_of_inner_safety_wit_7 : inner_safety_wit_7 (programVariables := programVariables)
  proof_of_inner_entail_wit_1 : inner_entail_wit_1 (programVariables := programVariables)
  proof_of_inner_partial_solve_wit_1 : inner_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_inner_partial_solve_wit_2 : inner_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_constr_safety_wit_1 : constr_safety_wit_1 (programVariables := programVariables)
  proof_of_constr_safety_wit_2 : constr_safety_wit_2 (programVariables := programVariables)
  proof_of_constr_safety_wit_3 : constr_safety_wit_3 (programVariables := programVariables)
  proof_of_constr_safety_wit_4 : constr_safety_wit_4 (programVariables := programVariables)
  proof_of_constr_safety_wit_5 : constr_safety_wit_5 (programVariables := programVariables)
  proof_of_constr_safety_wit_6 : constr_safety_wit_6 (programVariables := programVariables)
  proof_of_constr_partial_solve_wit_1 : constr_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_constr_partial_solve_wit_2 : constr_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_constr_partial_solve_wit_3 : constr_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_constr_partial_solve_wit_4 : constr_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_constr_partial_solve_wit_5 : constr_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_constr_partial_solve_wit_6 : constr_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_constr_partial_solve_wit_7 : constr_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_match_safety_wit_1 : match_safety_wit_1 (programVariables := programVariables)
  proof_of_match_safety_wit_2 : match_safety_wit_2 (programVariables := programVariables)
  proof_of_match_safety_wit_3 : match_safety_wit_3 (programVariables := programVariables)
  proof_of_match_safety_wit_4 : match_safety_wit_4 (programVariables := programVariables)
  proof_of_match_safety_wit_5 : match_safety_wit_5 (programVariables := programVariables)
  proof_of_match_safety_wit_6 : match_safety_wit_6 (programVariables := programVariables)
  proof_of_match_safety_wit_7 : match_safety_wit_7 (programVariables := programVariables)
  proof_of_match_safety_wit_8 : match_safety_wit_8 (programVariables := programVariables)
  proof_of_match_safety_wit_9 : match_safety_wit_9 (programVariables := programVariables)
  proof_of_match_partial_solve_wit_1 : match_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_match_partial_solve_wit_2 : match_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_match_partial_solve_wit_3 : match_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_match_partial_solve_wit_4 : match_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_main_entail_wit_1 : main_entail_wit_1 (programVariables := programVariables)
  proof_of_main_return_wit_1 : main_return_wit_1 (programVariables := programVariables)
  proof_of_main_return_wit_2 : main_return_wit_2 (programVariables := programVariables)
  proof_of_main_partial_solve_wit_1 : main_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_main_partial_solve_wit_2 : main_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_main_partial_solve_wit_3 : main_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_main_partial_solve_wit_4 : main_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_inner_entail_wit_2 : inner_entail_wit_2 (programVariables := programVariables)
  proof_of_inner_entail_wit_3 : inner_entail_wit_3 (programVariables := programVariables)
  proof_of_inner_return_wit_1 : inner_return_wit_1 (programVariables := programVariables)
  proof_of_inner_return_wit_2 : inner_return_wit_2 (programVariables := programVariables)
  proof_of_constr_entail_wit_1 : constr_entail_wit_1 (programVariables := programVariables)
  proof_of_constr_entail_wit_2 : constr_entail_wit_2 (programVariables := programVariables)
  proof_of_constr_return_wit_1 : constr_return_wit_1 (programVariables := programVariables)
  proof_of_constr_partial_solve_wit_5_pure : constr_partial_solve_wit_5_pure (programVariables := programVariables)
  proof_of_constr_which_implies_wit_1 : constr_which_implies_wit_1 (programVariables := programVariables)
  proof_of_match_entail_wit_1 : match_entail_wit_1 (programVariables := programVariables)
  proof_of_match_entail_wit_2 : match_entail_wit_2 (programVariables := programVariables)
  proof_of_match_return_wit_1 : match_return_wit_1 (programVariables := programVariables)
  proof_of_match_return_wit_2 : match_return_wit_2 (programVariables := programVariables)
  proof_of_match_partial_solve_wit_4_pure : match_partial_solve_wit_4_pure (programVariables := programVariables)
  proof_of_match_low_level_spec_entail_high_level_spec : match_low_level_spec_entail_high_level_spec (programVariables := programVariables)
  proof_of_constr_low_level_spec_entail_high_level_spec : constr_low_level_spec_entail_high_level_spec (programVariables := programVariables)
  proof_of_inner_low_level_spec_entail_bind_spec : inner_low_level_spec_entail_bind_spec (programVariables := programVariables)

end SimpleC.EE.QCP_demos_human.kmp_rel_goal
