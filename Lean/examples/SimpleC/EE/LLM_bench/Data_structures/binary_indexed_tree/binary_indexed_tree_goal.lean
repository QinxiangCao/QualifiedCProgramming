import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Data_structures.binary_indexed_tree.binary_indexed_tree_c_program
import SimpleC.EE.LLM_bench.Data_structures.binary_indexed_tree.binary_indexed_tree_c_program_spec
import SimpleC.EE.LLM_bench.Data_structures.binary_indexed_tree.binary_indexed_tree_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Data_structures.binary_indexed_tree.binary_indexed_tree_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Data_structures.binary_indexed_tree.binary_indexed_tree_c_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Data_structures.binary_indexed_tree.binary_indexed_tree_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance binary_indexed_tree_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def lowbit_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.binary_indexed_tree.binary_indexed_tree_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= INT_MAX)) ,
  ((( &( "x" ) )) # Int |-> (x))
|--
  “ (x ≠ (INT_MIN)) ”

noncomputable def lowbit_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.binary_indexed_tree.binary_indexed_tree_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= INT_MAX)) ,
  TT && emp 
|--
  “ ((Z.land x (-x)) = (FenwickLowbit (x))) ”
  &&  emp
) ∨
(
forall (x : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= INT_MAX)) ,
  TT && emp 
|--
  “ ((Z.land x (-x)) = (FenwickLowbit (x))) ”
  &&  emp
)

noncomputable def lowbit_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.binary_indexed_tree.binary_indexed_tree_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= INT_MAX)) ,
  ((Z.land x (-x)) = (FenwickLowbit (x)))

noncomputable def add_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.binary_indexed_tree.binary_indexed_tree_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : (List Int)) (bit_l : (List Int)) (bit : Int) (n : Int) (pos : Int) (delta : Int) (bit_cur : (List Int)) (pos_2 : Int) ,
forall (PreH1 : (pos_2 <= n)) (PreH2 : (1 <= n)) (PreH3 : ((2 * n) <= INT_MAX)) (PreH4 : (1 <= pos)) (PreH5 : (pos <= n)) (PreH6 : (1 <= pos_2)) (PreH7 : (pos_2 <= (2 * n))) (PreH8 : (FenwickRep a bit_l n)) (PreH9 : forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) ((FenwickAddArray (a) (pos) (delta))))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) ((FenwickAddArray (a) (pos) (delta)))))) <= INT_MAX)))) (PreH10 : (FenwickAddProgress bit_l bit_cur n pos pos_2 delta)) ,
  (intArray.full bit (n + 1) bit_cur)
  ** ((( &( "bit" ) )) # Ptr |-> (bit))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "delta" ) )) # Int |-> (delta))
  ** ((( &( "pos" ) )) # Int |-> (pos_2))
|--
  “ (((Znth pos_2 bit_cur (0 : Int)) + delta) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth pos_2 bit_cur (0 : Int)) + delta)) ”
) ∨
(
forall (a : (List Int)) (bit_l : (List Int)) (bit : Int) (n : Int) (pos : Int) (delta : Int) (bit_cur : (List Int)) (pos_2 : Int) ,
forall (PreH1 : (pos_2 <= n)) (PreH2 : (1 <= n)) (PreH3 : ((2 * n) <= INT_MAX)) (PreH4 : (1 <= pos)) (PreH5 : (pos <= n)) (PreH6 : (1 <= pos_2)) (PreH7 : (pos_2 <= (2 * n))) (PreH8 : (FenwickRep a bit_l n)) (PreH9 : forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) ((FenwickAddArray (a) (pos) (delta))))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) ((FenwickAddArray (a) (pos) (delta)))))) <= INT_MAX)))) (PreH10 : (FenwickAddProgress bit_l bit_cur n pos pos_2 delta)) ,
  (intArray.full bit (n + 1) bit_cur)
  ** ((( &( "bit" ) )) # Ptr |-> (bit))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "delta" ) )) # Int |-> (delta))
  ** ((( &( "pos" ) )) # Int |-> (pos_2))
|--
  “ (((Znth pos_2 bit_cur (0 : Int)) + delta) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth pos_2 bit_cur (0 : Int)) + delta)) ”
)

noncomputable def add_safety_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.binary_indexed_tree.binary_indexed_tree_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (bit_l : (List Int)) (bit : Int) (n : Int) (pos : Int) (delta : Int) (bit_cur : (List Int)) (pos_2 : Int) ,
forall (PreH1 : (pos_2 <= n)) (PreH2 : (1 <= n)) (PreH3 : ((2 * n) <= INT_MAX)) (PreH4 : (1 <= pos)) (PreH5 : (pos <= n)) (PreH6 : (1 <= pos_2)) (PreH7 : (pos_2 <= (2 * n))) (PreH8 : (FenwickRep a bit_l n)) (PreH9 : forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) ((FenwickAddArray (a) (pos) (delta))))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) ((FenwickAddArray (a) (pos) (delta)))))) <= INT_MAX)))) (PreH10 : (FenwickAddProgress bit_l bit_cur n pos pos_2 delta)) ,
  (intArray.full bit (n + 1) bit_cur)
  ** ((( &( "bit" ) )) # Ptr |-> (bit))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "delta" ) )) # Int |-> (delta))
  ** ((( &( "pos" ) )) # Int |-> (pos_2))
|--
  “ (((Znth pos_2 bit_cur (0 : Int)) + delta) <= INT_MAX) ”

noncomputable def add_safety_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.binary_indexed_tree.binary_indexed_tree_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (bit_l : (List Int)) (bit : Int) (n : Int) (pos : Int) (delta : Int) (bit_cur : (List Int)) (pos_2 : Int) ,
forall (PreH1 : (pos_2 <= n)) (PreH2 : (1 <= n)) (PreH3 : ((2 * n) <= INT_MAX)) (PreH4 : (1 <= pos)) (PreH5 : (pos <= n)) (PreH6 : (1 <= pos_2)) (PreH7 : (pos_2 <= (2 * n))) (PreH8 : (FenwickRep a bit_l n)) (PreH9 : forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) ((FenwickAddArray (a) (pos) (delta))))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) ((FenwickAddArray (a) (pos) (delta)))))) <= INT_MAX)))) (PreH10 : (FenwickAddProgress bit_l bit_cur n pos pos_2 delta)) ,
  (intArray.full bit (n + 1) bit_cur)
  ** ((( &( "bit" ) )) # Ptr |-> (bit))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "delta" ) )) # Int |-> (delta))
  ** ((( &( "pos" ) )) # Int |-> (pos_2))
|--
  “ ((INT_MIN) <= ((Znth pos_2 bit_cur (0 : Int)) + delta)) ”

noncomputable def add_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.binary_indexed_tree.binary_indexed_tree_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : (List Int)) (bit_l : (List Int)) (bit : Int) (n : Int) (pos : Int) (delta : Int) (bit_cur : (List Int)) (pos_2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (FenwickLowbit (pos_2)))) (PreH2 : (pos_2 <= n)) (PreH3 : (1 <= n)) (PreH4 : ((2 * n) <= INT_MAX)) (PreH5 : (1 <= pos)) (PreH6 : (pos <= n)) (PreH7 : (1 <= pos_2)) (PreH8 : (pos_2 <= (2 * n))) (PreH9 : (FenwickRep a bit_l n)) (PreH10 : forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) ((FenwickAddArray (a) (pos) (delta))))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) ((FenwickAddArray (a) (pos) (delta)))))) <= INT_MAX)))) (PreH11 : (FenwickAddProgress bit_l bit_cur n pos pos_2 delta)) ,
  (intArray.full bit (n + 1) ((@replace_Znth Int) (pos_2) (((Znth pos_2 bit_cur (0 : Int)) + delta)) (bit_cur)))
  ** ((( &( "bit" ) )) # Ptr |-> (bit))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "delta" ) )) # Int |-> (delta))
  ** ((( &( "pos" ) )) # Int |-> (pos_2))
|--
  “ ((pos_2 + retval) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (pos_2 + retval)) ”
) ∨
(
forall (a : (List Int)) (bit_l : (List Int)) (bit : Int) (n : Int) (pos : Int) (delta : Int) (bit_cur : (List Int)) (pos_2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (FenwickLowbit (pos_2)))) (PreH2 : (pos_2 <= n)) (PreH3 : (1 <= n)) (PreH4 : ((2 * n) <= INT_MAX)) (PreH5 : (1 <= pos)) (PreH6 : (pos <= n)) (PreH7 : (1 <= pos_2)) (PreH8 : (pos_2 <= (2 * n))) (PreH9 : (FenwickRep a bit_l n)) (PreH10 : forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) ((FenwickAddArray (a) (pos) (delta))))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) ((FenwickAddArray (a) (pos) (delta)))))) <= INT_MAX)))) (PreH11 : (FenwickAddProgress bit_l bit_cur n pos pos_2 delta)) ,
  (intArray.full bit (n + 1) ((@replace_Znth Int) (pos_2) (((Znth pos_2 bit_cur (0 : Int)) + delta)) (bit_cur)))
  ** ((( &( "bit" ) )) # Ptr |-> (bit))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "delta" ) )) # Int |-> (delta))
  ** ((( &( "pos" ) )) # Int |-> (pos_2))
|--
  “ ((pos_2 + retval) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (pos_2 + retval)) ”
)

noncomputable def add_safety_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.binary_indexed_tree.binary_indexed_tree_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (bit_l : (List Int)) (bit : Int) (n : Int) (pos : Int) (delta : Int) (bit_cur : (List Int)) (pos_2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (FenwickLowbit (pos_2)))) (PreH2 : (pos_2 <= n)) (PreH3 : (1 <= n)) (PreH4 : ((2 * n) <= INT_MAX)) (PreH5 : (1 <= pos)) (PreH6 : (pos <= n)) (PreH7 : (1 <= pos_2)) (PreH8 : (pos_2 <= (2 * n))) (PreH9 : (FenwickRep a bit_l n)) (PreH10 : forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) ((FenwickAddArray (a) (pos) (delta))))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) ((FenwickAddArray (a) (pos) (delta)))))) <= INT_MAX)))) (PreH11 : (FenwickAddProgress bit_l bit_cur n pos pos_2 delta)) ,
  (intArray.full bit (n + 1) ((@replace_Znth Int) (pos_2) (((Znth pos_2 bit_cur (0 : Int)) + delta)) (bit_cur)))
  ** ((( &( "bit" ) )) # Ptr |-> (bit))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "delta" ) )) # Int |-> (delta))
  ** ((( &( "pos" ) )) # Int |-> (pos_2))
|--
  “ ((pos_2 + retval) <= INT_MAX) ”

noncomputable def add_safety_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.binary_indexed_tree.binary_indexed_tree_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (bit_l : (List Int)) (bit : Int) (n : Int) (pos : Int) (delta : Int) (bit_cur : (List Int)) (pos_2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (FenwickLowbit (pos_2)))) (PreH2 : (pos_2 <= n)) (PreH3 : (1 <= n)) (PreH4 : ((2 * n) <= INT_MAX)) (PreH5 : (1 <= pos)) (PreH6 : (pos <= n)) (PreH7 : (1 <= pos_2)) (PreH8 : (pos_2 <= (2 * n))) (PreH9 : (FenwickRep a bit_l n)) (PreH10 : forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) ((FenwickAddArray (a) (pos) (delta))))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) ((FenwickAddArray (a) (pos) (delta)))))) <= INT_MAX)))) (PreH11 : (FenwickAddProgress bit_l bit_cur n pos pos_2 delta)) ,
  (intArray.full bit (n + 1) ((@replace_Znth Int) (pos_2) (((Znth pos_2 bit_cur (0 : Int)) + delta)) (bit_cur)))
  ** ((( &( "bit" ) )) # Ptr |-> (bit))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "delta" ) )) # Int |-> (delta))
  ** ((( &( "pos" ) )) # Int |-> (pos_2))
|--
  “ ((INT_MIN) <= (pos_2 + retval)) ”

noncomputable def add_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.binary_indexed_tree.binary_indexed_tree_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : (List Int)) (bit_l : (List Int)) (bit : Int) (n : Int) (pos : Int) (delta : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : ((2 * n) <= INT_MAX)) (PreH3 : (1 <= pos)) (PreH4 : (pos <= n)) (PreH5 : (FenwickRep a bit_l n)) (PreH6 : forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a)))) <= INT_MAX)))) (PreH7 : forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) ((FenwickAddArray (a) (pos) (delta))))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) ((FenwickAddArray (a) (pos) (delta)))))) <= INT_MAX)))) ,
  (intArray.full bit (n + 1) bit_l)
|--
  EX bit_cur : (List Int),
  “ (1 <= n) ” &&
  “ ((2 * n) <= INT_MAX) ” &&
  “ (1 <= pos) ” &&
  “ (pos <= n) ” &&
  “ (1 <= pos) ” &&
  “ (pos <= (2 * n)) ” &&
  “ (FenwickRep a bit_l n) ” &&
  “ forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) ((FenwickAddArray (a) (pos) (delta))))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) ((FenwickAddArray (a) (pos) (delta)))))) <= INT_MAX))) ” &&
  “ (FenwickAddProgress bit_l bit_cur n pos pos delta) ”
  &&  (intArray.full bit (n + 1) bit_cur)
) ∨
(
forall (a : (List Int)) (bit_l : (List Int)) (n : Int) (pos : Int) (delta : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : ((2 * n) <= INT_MAX)) (PreH3 : (1 <= pos)) (PreH4 : (pos <= n)) (PreH5 : (FenwickRep a bit_l n)) (PreH6 : forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a)))) <= INT_MAX)))) (PreH7 : forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) ((FenwickAddArray (a) (pos) (delta))))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) ((FenwickAddArray (a) (pos) (delta)))))) <= INT_MAX)))) ,
  TT && emp 
|--
  “ (FenwickAddProgress bit_l bit_l n pos pos delta) ”
  &&  emp
)

noncomputable def add_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.binary_indexed_tree.binary_indexed_tree_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (bit_l : (List Int)) (n : Int) (pos : Int) (delta : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : ((2 * n) <= INT_MAX)) (PreH3 : (1 <= pos)) (PreH4 : (pos <= n)) (PreH5 : (FenwickRep a bit_l n)) (PreH6 : forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a)))) <= INT_MAX)))) (PreH7 : forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) ((FenwickAddArray (a) (pos) (delta))))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) ((FenwickAddArray (a) (pos) (delta)))))) <= INT_MAX)))) ,
  (FenwickAddProgress bit_l bit_l n pos pos delta)

noncomputable def add_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.binary_indexed_tree.binary_indexed_tree_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : (List Int)) (bit_l : (List Int)) (bit : Int) (n : Int) (pos : Int) (delta : Int) (bit_cur : (List Int)) (pos_2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (FenwickLowbit (pos_2)))) (PreH2 : (pos_2 <= n)) (PreH3 : (1 <= n)) (PreH4 : ((2 * n) <= INT_MAX)) (PreH5 : (1 <= pos)) (PreH6 : (pos <= n)) (PreH7 : (1 <= pos_2)) (PreH8 : (pos_2 <= (2 * n))) (PreH9 : (FenwickRep a bit_l n)) (PreH10 : forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) ((FenwickAddArray (a) (pos) (delta))))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) ((FenwickAddArray (a) (pos) (delta)))))) <= INT_MAX)))) (PreH11 : (FenwickAddProgress bit_l bit_cur n pos pos_2 delta)) ,
  (intArray.full bit (n + 1) ((@replace_Znth Int) (pos_2) (((Znth pos_2 bit_cur (0 : Int)) + delta)) (bit_cur)))
|--
  EX bit_cur_2 : (List Int),
  “ (1 <= n) ” &&
  “ ((2 * n) <= INT_MAX) ” &&
  “ (1 <= pos) ” &&
  “ (pos <= n) ” &&
  “ (1 <= (pos_2 + retval)) ” &&
  “ ((pos_2 + retval) <= (2 * n)) ” &&
  “ (FenwickRep a bit_l n) ” &&
  “ forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) ((FenwickAddArray (a) (pos) (delta))))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) ((FenwickAddArray (a) (pos) (delta)))))) <= INT_MAX))) ” &&
  “ (FenwickAddProgress bit_l bit_cur_2 n pos (pos_2 + retval) delta) ”
  &&  (intArray.full bit (n + 1) bit_cur_2)
) ∨
(
forall (a : (List Int)) (bit_l : (List Int)) (n : Int) (pos : Int) (delta : Int) (bit_cur : (List Int)) (pos_2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (FenwickLowbit (pos_2)))) (PreH2 : (pos_2 <= n)) (PreH3 : (1 <= n)) (PreH4 : ((2 * n) <= INT_MAX)) (PreH5 : (1 <= pos)) (PreH6 : (pos <= n)) (PreH7 : (1 <= pos_2)) (PreH8 : (pos_2 <= (2 * n))) (PreH9 : (FenwickRep a bit_l n)) (PreH10 : forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) ((FenwickAddArray (a) (pos) (delta))))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) ((FenwickAddArray (a) (pos) (delta)))))) <= INT_MAX)))) (PreH11 : (FenwickAddProgress bit_l bit_cur n pos pos_2 delta)) ,
  TT && emp 
|--
  “ (FenwickAddProgress bit_l ((@replace_Znth Int) (pos_2) (((Znth pos_2 bit_cur (0 : Int)) + delta)) (bit_cur)) n pos (pos_2 + retval) delta) ” &&
  “ ((pos_2 + retval) <= (2 * n)) ” &&
  “ (1 <= (pos_2 + retval)) ”
  &&  emp
)

noncomputable def add_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.binary_indexed_tree.binary_indexed_tree_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (bit_l : (List Int)) (n : Int) (pos : Int) (delta : Int) (bit_cur : (List Int)) (pos_2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (FenwickLowbit (pos_2)))) (PreH2 : (pos_2 <= n)) (PreH3 : (1 <= n)) (PreH4 : ((2 * n) <= INT_MAX)) (PreH5 : (1 <= pos)) (PreH6 : (pos <= n)) (PreH7 : (1 <= pos_2)) (PreH8 : (pos_2 <= (2 * n))) (PreH9 : (FenwickRep a bit_l n)) (PreH10 : forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) ((FenwickAddArray (a) (pos) (delta))))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) ((FenwickAddArray (a) (pos) (delta)))))) <= INT_MAX)))) (PreH11 : (FenwickAddProgress bit_l bit_cur n pos pos_2 delta)) ,
  (FenwickAddProgress bit_l ((@replace_Znth Int) (pos_2) (((Znth pos_2 bit_cur (0 : Int)) + delta)) (bit_cur)) n pos (pos_2 + retval) delta)

noncomputable def add_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.binary_indexed_tree.binary_indexed_tree_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (bit_l : (List Int)) (n : Int) (pos : Int) (delta : Int) (bit_cur : (List Int)) (pos_2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (FenwickLowbit (pos_2)))) (PreH2 : (pos_2 <= n)) (PreH3 : (1 <= n)) (PreH4 : ((2 * n) <= INT_MAX)) (PreH5 : (1 <= pos)) (PreH6 : (pos <= n)) (PreH7 : (1 <= pos_2)) (PreH8 : (pos_2 <= (2 * n))) (PreH9 : (FenwickRep a bit_l n)) (PreH10 : forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) ((FenwickAddArray (a) (pos) (delta))))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) ((FenwickAddArray (a) (pos) (delta)))))) <= INT_MAX)))) (PreH11 : (FenwickAddProgress bit_l bit_cur n pos pos_2 delta)) ,
  ((pos_2 + retval) <= (2 * n))

noncomputable def add_entail_wit_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.binary_indexed_tree.binary_indexed_tree_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (bit_l : (List Int)) (n : Int) (pos : Int) (delta : Int) (bit_cur : (List Int)) (pos_2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (FenwickLowbit (pos_2)))) (PreH2 : (pos_2 <= n)) (PreH3 : (1 <= n)) (PreH4 : ((2 * n) <= INT_MAX)) (PreH5 : (1 <= pos)) (PreH6 : (pos <= n)) (PreH7 : (1 <= pos_2)) (PreH8 : (pos_2 <= (2 * n))) (PreH9 : (FenwickRep a bit_l n)) (PreH10 : forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) ((FenwickAddArray (a) (pos) (delta))))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) ((FenwickAddArray (a) (pos) (delta)))))) <= INT_MAX)))) (PreH11 : (FenwickAddProgress bit_l bit_cur n pos pos_2 delta)) ,
  (1 <= (pos_2 + retval))

noncomputable def add_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.binary_indexed_tree.binary_indexed_tree_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : (List Int)) (bit_l : (List Int)) (bit : Int) (n : Int) (pos : Int) (delta : Int) (bit_cur : (List Int)) (pos_2 : Int) ,
forall (PreH1 : (pos_2 > n)) (PreH2 : (1 <= n)) (PreH3 : ((2 * n) <= INT_MAX)) (PreH4 : (1 <= pos)) (PreH5 : (pos <= n)) (PreH6 : (1 <= pos_2)) (PreH7 : (pos_2 <= (2 * n))) (PreH8 : (FenwickRep a bit_l n)) (PreH9 : forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) ((FenwickAddArray (a) (pos) (delta))))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) ((FenwickAddArray (a) (pos) (delta)))))) <= INT_MAX)))) (PreH10 : (FenwickAddProgress bit_l bit_cur n pos pos_2 delta)) ,
  (intArray.full bit (n + 1) bit_cur)
|--
  EX bit_l1 : (List Int),
  “ (FenwickRep (FenwickAddArray (a) (pos) (delta)) bit_l1 n) ”
  &&  (intArray.full bit (n + 1) bit_l1)
) ∨
(
forall (a : (List Int)) (bit_l : (List Int)) (n : Int) (pos : Int) (delta : Int) (bit_cur : (List Int)) (pos_2 : Int) ,
forall (PreH1 : (pos_2 > n)) (PreH2 : (1 <= n)) (PreH3 : ((2 * n) <= INT_MAX)) (PreH4 : (1 <= pos)) (PreH5 : (pos <= n)) (PreH6 : (1 <= pos_2)) (PreH7 : (pos_2 <= (2 * n))) (PreH8 : (FenwickRep a bit_l n)) (PreH9 : forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) ((FenwickAddArray (a) (pos) (delta))))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) ((FenwickAddArray (a) (pos) (delta)))))) <= INT_MAX)))) (PreH10 : (FenwickAddProgress bit_l bit_cur n pos pos_2 delta)) ,
  TT && emp 
|--
  “ (FenwickRep (FenwickAddArray (a) (pos) (delta)) bit_cur n) ”
  &&  emp
)

noncomputable def add_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.binary_indexed_tree.binary_indexed_tree_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (bit_l : (List Int)) (n : Int) (pos : Int) (delta : Int) (bit_cur : (List Int)) (pos_2 : Int) ,
forall (PreH1 : (pos_2 > n)) (PreH2 : (1 <= n)) (PreH3 : ((2 * n) <= INT_MAX)) (PreH4 : (1 <= pos)) (PreH5 : (pos <= n)) (PreH6 : (1 <= pos_2)) (PreH7 : (pos_2 <= (2 * n))) (PreH8 : (FenwickRep a bit_l n)) (PreH9 : forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) ((FenwickAddArray (a) (pos) (delta))))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) ((FenwickAddArray (a) (pos) (delta)))))) <= INT_MAX)))) (PreH10 : (FenwickAddProgress bit_l bit_cur n pos pos_2 delta)) ,
  (FenwickRep (FenwickAddArray (a) (pos) (delta)) bit_cur n)

noncomputable def add_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.binary_indexed_tree.binary_indexed_tree_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (bit_l : (List Int)) (bit : Int) (n : Int) (pos : Int) (delta : Int) (bit_cur : (List Int)) (pos_2 : Int) ,
forall (PreH1 : (pos_2 <= n)) (PreH2 : (1 <= n)) (PreH3 : ((2 * n) <= INT_MAX)) (PreH4 : (1 <= pos)) (PreH5 : (pos <= n)) (PreH6 : (1 <= pos_2)) (PreH7 : (pos_2 <= (2 * n))) (PreH8 : (FenwickRep a bit_l n)) (PreH9 : forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) ((FenwickAddArray (a) (pos) (delta))))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) ((FenwickAddArray (a) (pos) (delta)))))) <= INT_MAX)))) (PreH10 : (FenwickAddProgress bit_l bit_cur n pos pos_2 delta)) ,
  (intArray.full bit (n + 1) bit_cur)
|--
  “ (pos_2 <= n) ” &&
  “ (1 <= n) ” &&
  “ ((2 * n) <= INT_MAX) ” &&
  “ (1 <= pos) ” &&
  “ (pos <= n) ” &&
  “ (1 <= pos_2) ” &&
  “ (pos_2 <= (2 * n)) ” &&
  “ (FenwickRep a bit_l n) ” &&
  “ forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) ((FenwickAddArray (a) (pos) (delta))))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) ((FenwickAddArray (a) (pos) (delta)))))) <= INT_MAX))) ” &&
  “ (FenwickAddProgress bit_l bit_cur n pos pos_2 delta) ”
  &&  (((bit + (pos_2 * sizeof(INT)))) # Int |-> ((Znth pos_2 bit_cur (0 : Int))))
  ** (intArray.missing_i bit pos_2 (0 : Int) (n + 1) bit_cur)

noncomputable def add_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.binary_indexed_tree.binary_indexed_tree_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (bit_l : (List Int)) (bit : Int) (n : Int) (pos : Int) (delta : Int) (bit_cur : (List Int)) (pos_2 : Int) ,
forall (PreH1 : (pos_2 <= n)) (PreH2 : (1 <= n)) (PreH3 : ((2 * n) <= INT_MAX)) (PreH4 : (1 <= pos)) (PreH5 : (pos <= n)) (PreH6 : (1 <= pos_2)) (PreH7 : (pos_2 <= (2 * n))) (PreH8 : (FenwickRep a bit_l n)) (PreH9 : forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) ((FenwickAddArray (a) (pos) (delta))))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) ((FenwickAddArray (a) (pos) (delta)))))) <= INT_MAX)))) (PreH10 : (FenwickAddProgress bit_l bit_cur n pos pos_2 delta)) ,
  (intArray.full bit (n + 1) bit_cur)
|--
  “ (pos_2 <= n) ” &&
  “ (1 <= n) ” &&
  “ ((2 * n) <= INT_MAX) ” &&
  “ (1 <= pos) ” &&
  “ (pos <= n) ” &&
  “ (1 <= pos_2) ” &&
  “ (pos_2 <= (2 * n)) ” &&
  “ (FenwickRep a bit_l n) ” &&
  “ forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) ((FenwickAddArray (a) (pos) (delta))))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) ((FenwickAddArray (a) (pos) (delta)))))) <= INT_MAX))) ” &&
  “ (FenwickAddProgress bit_l bit_cur n pos pos_2 delta) ”
  &&  (((bit + (pos_2 * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i bit pos_2 (0 : Int) (n + 1) bit_cur)

noncomputable def add_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.binary_indexed_tree.binary_indexed_tree_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (bit_l : (List Int)) (bit : Int) (n : Int) (pos : Int) (delta : Int) (bit_cur : (List Int)) (pos_2 : Int) ,
forall (PreH1 : (pos_2 <= n)) (PreH2 : (1 <= n)) (PreH3 : ((2 * n) <= INT_MAX)) (PreH4 : (1 <= pos)) (PreH5 : (pos <= n)) (PreH6 : (1 <= pos_2)) (PreH7 : (pos_2 <= (2 * n))) (PreH8 : (FenwickRep a bit_l n)) (PreH9 : forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) ((FenwickAddArray (a) (pos) (delta))))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) ((FenwickAddArray (a) (pos) (delta)))))) <= INT_MAX)))) (PreH10 : (FenwickAddProgress bit_l bit_cur n pos pos_2 delta)) ,
  (intArray.full bit (n + 1) ((@replace_Znth Int) (pos_2) (((Znth pos_2 bit_cur (0 : Int)) + delta)) (bit_cur)))
|--
  “ (1 <= pos_2) ” &&
  “ (pos_2 <= INT_MAX) ” &&
  “ (pos_2 <= n) ” &&
  “ (1 <= n) ” &&
  “ ((2 * n) <= INT_MAX) ” &&
  “ (1 <= pos) ” &&
  “ (pos <= n) ” &&
  “ (1 <= pos_2) ” &&
  “ (pos_2 <= (2 * n)) ” &&
  “ (FenwickRep a bit_l n) ” &&
  “ forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) ((FenwickAddArray (a) (pos) (delta))))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) ((FenwickAddArray (a) (pos) (delta)))))) <= INT_MAX))) ” &&
  “ (FenwickAddProgress bit_l bit_cur n pos pos_2 delta) ”
  &&  (intArray.full bit (n + 1) ((@replace_Znth Int) (pos_2) (((Znth pos_2 bit_cur (0 : Int)) + delta)) (bit_cur)))

noncomputable def query_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.binary_indexed_tree.binary_indexed_tree_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (bit_l : (List Int)) (n : Int) (bit : Int) (pos : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : ((0 : Int) <= pos)) (PreH4 : (pos <= n)) (PreH5 : (FenwickRep a bit_l n)) (PreH6 : forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a)))) <= INT_MAX)))) ,
  ((( &( "sum" ) )) # Int |->_)
  ** ((( &( "bit" ) )) # Ptr |-> (bit))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** (intArray.full bit (n + 1) bit_l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def query_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.binary_indexed_tree.binary_indexed_tree_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (bit_l : (List Int)) (n : Int) (bit : Int) (pos : Int) (pos_2 : Int) (sum_2 : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : ((0 : Int) <= pos_2)) (PreH4 : (pos_2 <= pos)) (PreH5 : (pos <= n)) (PreH6 : (INT_MIN <= sum_2)) (PreH7 : (sum_2 <= INT_MAX)) (PreH8 : (FenwickRep a bit_l n)) (PreH9 : forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a)))) <= INT_MAX)))) (PreH10 : (FenwickQueryState a pos pos_2 sum_2)) ,
  ((( &( "bit" ) )) # Ptr |-> (bit))
  ** ((( &( "pos" ) )) # Int |-> (pos_2))
  ** ((( &( "sum" ) )) # Int |-> (sum_2))
  ** (intArray.full bit (n + 1) bit_l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def query_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.binary_indexed_tree.binary_indexed_tree_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : (List Int)) (bit_l : (List Int)) (n : Int) (bit : Int) (pos : Int) (pos_2 : Int) (sum_2 : Int) ,
forall (PreH1 : (pos_2 > (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : ((0 : Int) <= pos_2)) (PreH5 : (pos_2 <= pos)) (PreH6 : (pos <= n)) (PreH7 : (INT_MIN <= sum_2)) (PreH8 : (sum_2 <= INT_MAX)) (PreH9 : (FenwickRep a bit_l n)) (PreH10 : forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a)))) <= INT_MAX)))) (PreH11 : (FenwickQueryState a pos pos_2 sum_2)) ,
  (intArray.full bit (n + 1) bit_l)
  ** ((( &( "bit" ) )) # Ptr |-> (bit))
  ** ((( &( "pos" ) )) # Int |-> (pos_2))
  ** ((( &( "sum" ) )) # Int |-> (sum_2))
|--
  “ ((sum_2 + (Znth pos_2 bit_l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (sum_2 + (Znth pos_2 bit_l (0 : Int)))) ”
) ∨
(
forall (a : (List Int)) (bit_l : (List Int)) (n : Int) (bit : Int) (pos : Int) (pos_2 : Int) (sum_2 : Int) ,
forall (PreH1 : (pos_2 > (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : ((0 : Int) <= pos_2)) (PreH5 : (pos_2 <= pos)) (PreH6 : (pos <= n)) (PreH7 : (INT_MIN <= sum_2)) (PreH8 : (sum_2 <= INT_MAX)) (PreH9 : (FenwickRep a bit_l n)) (PreH10 : forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a)))) <= INT_MAX)))) (PreH11 : (FenwickQueryState a pos pos_2 sum_2)) ,
  (intArray.full bit (n + 1) bit_l)
  ** ((( &( "bit" ) )) # Ptr |-> (bit))
  ** ((( &( "pos" ) )) # Int |-> (pos_2))
  ** ((( &( "sum" ) )) # Int |-> (sum_2))
|--
  “ ((sum_2 + (Znth pos_2 bit_l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (sum_2 + (Znth pos_2 bit_l (0 : Int)))) ”
)

noncomputable def query_safety_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.binary_indexed_tree.binary_indexed_tree_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (bit_l : (List Int)) (n : Int) (bit : Int) (pos : Int) (pos_2 : Int) (sum_2 : Int) ,
forall (PreH1 : (pos_2 > (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : ((0 : Int) <= pos_2)) (PreH5 : (pos_2 <= pos)) (PreH6 : (pos <= n)) (PreH7 : (INT_MIN <= sum_2)) (PreH8 : (sum_2 <= INT_MAX)) (PreH9 : (FenwickRep a bit_l n)) (PreH10 : forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a)))) <= INT_MAX)))) (PreH11 : (FenwickQueryState a pos pos_2 sum_2)) ,
  (intArray.full bit (n + 1) bit_l)
  ** ((( &( "bit" ) )) # Ptr |-> (bit))
  ** ((( &( "pos" ) )) # Int |-> (pos_2))
  ** ((( &( "sum" ) )) # Int |-> (sum_2))
|--
  “ ((sum_2 + (Znth pos_2 bit_l (0 : Int))) <= INT_MAX) ”

noncomputable def query_safety_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.binary_indexed_tree.binary_indexed_tree_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (bit_l : (List Int)) (n : Int) (bit : Int) (pos : Int) (pos_2 : Int) (sum_2 : Int) ,
forall (PreH1 : (pos_2 > (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : ((0 : Int) <= pos_2)) (PreH5 : (pos_2 <= pos)) (PreH6 : (pos <= n)) (PreH7 : (INT_MIN <= sum_2)) (PreH8 : (sum_2 <= INT_MAX)) (PreH9 : (FenwickRep a bit_l n)) (PreH10 : forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a)))) <= INT_MAX)))) (PreH11 : (FenwickQueryState a pos pos_2 sum_2)) ,
  (intArray.full bit (n + 1) bit_l)
  ** ((( &( "bit" ) )) # Ptr |-> (bit))
  ** ((( &( "pos" ) )) # Int |-> (pos_2))
  ** ((( &( "sum" ) )) # Int |-> (sum_2))
|--
  “ ((INT_MIN) <= (sum_2 + (Znth pos_2 bit_l (0 : Int)))) ”

noncomputable def query_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.binary_indexed_tree.binary_indexed_tree_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : (List Int)) (bit_l : (List Int)) (n : Int) (bit : Int) (pos : Int) (pos_2 : Int) (sum_2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (FenwickLowbit (pos_2)))) (PreH2 : (pos_2 > (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((0 : Int) <= pos_2)) (PreH6 : (pos_2 <= pos)) (PreH7 : (pos <= n)) (PreH8 : (INT_MIN <= sum_2)) (PreH9 : (sum_2 <= INT_MAX)) (PreH10 : (FenwickRep a bit_l n)) (PreH11 : forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a)))) <= INT_MAX)))) (PreH12 : (FenwickQueryState a pos pos_2 sum_2)) ,
  (intArray.full bit (n + 1) bit_l)
  ** ((( &( "bit" ) )) # Ptr |-> (bit))
  ** ((( &( "pos" ) )) # Int |-> (pos_2))
  ** ((( &( "sum" ) )) # Int |-> ((sum_2 + (Znth pos_2 bit_l (0 : Int)))))
|--
  “ ((pos_2 - retval) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (pos_2 - retval)) ”
) ∨
(
forall (a : (List Int)) (bit_l : (List Int)) (n : Int) (bit : Int) (pos : Int) (pos_2 : Int) (sum_2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (FenwickLowbit (pos_2)))) (PreH2 : (pos_2 > (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((0 : Int) <= pos_2)) (PreH6 : (pos_2 <= pos)) (PreH7 : (pos <= n)) (PreH8 : (INT_MIN <= sum_2)) (PreH9 : (sum_2 <= INT_MAX)) (PreH10 : (FenwickRep a bit_l n)) (PreH11 : forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a)))) <= INT_MAX)))) (PreH12 : (FenwickQueryState a pos pos_2 sum_2)) ,
  (intArray.full bit (n + 1) bit_l)
  ** ((( &( "bit" ) )) # Ptr |-> (bit))
  ** ((( &( "pos" ) )) # Int |-> (pos_2))
  ** ((( &( "sum" ) )) # Int |-> ((sum_2 + (Znth pos_2 bit_l (0 : Int)))))
|--
  “ ((pos_2 - retval) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (pos_2 - retval)) ”
)

noncomputable def query_safety_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.binary_indexed_tree.binary_indexed_tree_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (bit_l : (List Int)) (n : Int) (bit : Int) (pos : Int) (pos_2 : Int) (sum_2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (FenwickLowbit (pos_2)))) (PreH2 : (pos_2 > (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((0 : Int) <= pos_2)) (PreH6 : (pos_2 <= pos)) (PreH7 : (pos <= n)) (PreH8 : (INT_MIN <= sum_2)) (PreH9 : (sum_2 <= INT_MAX)) (PreH10 : (FenwickRep a bit_l n)) (PreH11 : forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a)))) <= INT_MAX)))) (PreH12 : (FenwickQueryState a pos pos_2 sum_2)) ,
  (intArray.full bit (n + 1) bit_l)
  ** ((( &( "bit" ) )) # Ptr |-> (bit))
  ** ((( &( "pos" ) )) # Int |-> (pos_2))
  ** ((( &( "sum" ) )) # Int |-> ((sum_2 + (Znth pos_2 bit_l (0 : Int)))))
|--
  “ ((pos_2 - retval) <= INT_MAX) ”

noncomputable def query_safety_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.binary_indexed_tree.binary_indexed_tree_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (bit_l : (List Int)) (n : Int) (bit : Int) (pos : Int) (pos_2 : Int) (sum_2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (FenwickLowbit (pos_2)))) (PreH2 : (pos_2 > (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((0 : Int) <= pos_2)) (PreH6 : (pos_2 <= pos)) (PreH7 : (pos <= n)) (PreH8 : (INT_MIN <= sum_2)) (PreH9 : (sum_2 <= INT_MAX)) (PreH10 : (FenwickRep a bit_l n)) (PreH11 : forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a)))) <= INT_MAX)))) (PreH12 : (FenwickQueryState a pos pos_2 sum_2)) ,
  (intArray.full bit (n + 1) bit_l)
  ** ((( &( "bit" ) )) # Ptr |-> (bit))
  ** ((( &( "pos" ) )) # Int |-> (pos_2))
  ** ((( &( "sum" ) )) # Int |-> ((sum_2 + (Znth pos_2 bit_l (0 : Int)))))
|--
  “ ((INT_MIN) <= (pos_2 - retval)) ”

noncomputable def query_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.binary_indexed_tree.binary_indexed_tree_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : (List Int)) (bit_l : (List Int)) (n : Int) (bit : Int) (pos : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : ((0 : Int) <= pos)) (PreH4 : (pos <= n)) (PreH5 : (FenwickRep a bit_l n)) (PreH6 : forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a)))) <= INT_MAX)))) ,
  (intArray.full bit (n + 1) bit_l)
|--
  “ (1 <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos <= pos) ” &&
  “ (pos <= n) ” &&
  “ (INT_MIN <= (0 : Int)) ” &&
  “ ((0 : Int) <= INT_MAX) ” &&
  “ (FenwickRep a bit_l n) ” &&
  “ forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a)))) <= INT_MAX))) ” &&
  “ (FenwickQueryState a pos pos (0 : Int)) ”
  &&  (intArray.full bit (n + 1) bit_l)
) ∨
(
forall (a : (List Int)) (bit_l : (List Int)) (n : Int) (pos : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : ((0 : Int) <= pos)) (PreH4 : (pos <= n)) (PreH5 : (FenwickRep a bit_l n)) (PreH6 : forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a)))) <= INT_MAX)))) ,
  TT && emp 
|--
  “ (FenwickQueryState a pos pos (0 : Int)) ”
  &&  emp
)

noncomputable def query_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.binary_indexed_tree.binary_indexed_tree_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (bit_l : (List Int)) (n : Int) (pos : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : ((0 : Int) <= pos)) (PreH4 : (pos <= n)) (PreH5 : (FenwickRep a bit_l n)) (PreH6 : forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a)))) <= INT_MAX)))) ,
  (FenwickQueryState a pos pos (0 : Int))

noncomputable def query_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.binary_indexed_tree.binary_indexed_tree_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : (List Int)) (bit_l : (List Int)) (n : Int) (bit : Int) (pos : Int) (pos_2 : Int) (sum_2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (FenwickLowbit (pos_2)))) (PreH2 : (pos_2 > (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((0 : Int) <= pos_2)) (PreH6 : (pos_2 <= pos)) (PreH7 : (pos <= n)) (PreH8 : (INT_MIN <= sum_2)) (PreH9 : (sum_2 <= INT_MAX)) (PreH10 : (FenwickRep a bit_l n)) (PreH11 : forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a)))) <= INT_MAX)))) (PreH12 : (FenwickQueryState a pos pos_2 sum_2)) ,
  (intArray.full bit (n + 1) bit_l)
|--
  “ (1 <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= (pos_2 - retval)) ” &&
  “ ((pos_2 - retval) <= pos) ” &&
  “ (pos <= n) ” &&
  “ (INT_MIN <= (sum_2 + (Znth pos_2 bit_l (0 : Int)))) ” &&
  “ ((sum_2 + (Znth pos_2 bit_l (0 : Int))) <= INT_MAX) ” &&
  “ (FenwickRep a bit_l n) ” &&
  “ forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a)))) <= INT_MAX))) ” &&
  “ (FenwickQueryState a pos (pos_2 - retval) (sum_2 + (Znth pos_2 bit_l (0 : Int)))) ”
  &&  (intArray.full bit (n + 1) bit_l)
) ∨
(
forall (a : (List Int)) (bit_l : (List Int)) (n : Int) (pos : Int) (pos_2 : Int) (sum_2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (FenwickLowbit (pos_2)))) (PreH2 : (pos_2 > (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((0 : Int) <= pos_2)) (PreH6 : (pos_2 <= pos)) (PreH7 : (pos <= n)) (PreH8 : (INT_MIN <= sum_2)) (PreH9 : (sum_2 <= INT_MAX)) (PreH10 : (FenwickRep a bit_l n)) (PreH11 : forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a)))) <= INT_MAX)))) (PreH12 : (FenwickQueryState a pos pos_2 sum_2)) ,
  TT && emp 
|--
  “ (FenwickQueryState a pos (pos_2 - retval) (sum_2 + (Znth pos_2 bit_l (0 : Int)))) ” &&
  “ ((sum_2 + (Znth pos_2 bit_l (0 : Int))) <= INT_MAX) ” &&
  “ (INT_MIN <= (sum_2 + (Znth pos_2 bit_l (0 : Int)))) ” &&
  “ ((pos_2 - retval) <= pos) ” &&
  “ ((0 : Int) <= (pos_2 - retval)) ”
  &&  emp
)

noncomputable def query_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.binary_indexed_tree.binary_indexed_tree_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (bit_l : (List Int)) (n : Int) (pos : Int) (pos_2 : Int) (sum_2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (FenwickLowbit (pos_2)))) (PreH2 : (pos_2 > (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((0 : Int) <= pos_2)) (PreH6 : (pos_2 <= pos)) (PreH7 : (pos <= n)) (PreH8 : (INT_MIN <= sum_2)) (PreH9 : (sum_2 <= INT_MAX)) (PreH10 : (FenwickRep a bit_l n)) (PreH11 : forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a)))) <= INT_MAX)))) (PreH12 : (FenwickQueryState a pos pos_2 sum_2)) ,
  (FenwickQueryState a pos (pos_2 - retval) (sum_2 + (Znth pos_2 bit_l (0 : Int))))

noncomputable def query_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.binary_indexed_tree.binary_indexed_tree_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (bit_l : (List Int)) (n : Int) (pos : Int) (pos_2 : Int) (sum_2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (FenwickLowbit (pos_2)))) (PreH2 : (pos_2 > (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((0 : Int) <= pos_2)) (PreH6 : (pos_2 <= pos)) (PreH7 : (pos <= n)) (PreH8 : (INT_MIN <= sum_2)) (PreH9 : (sum_2 <= INT_MAX)) (PreH10 : (FenwickRep a bit_l n)) (PreH11 : forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a)))) <= INT_MAX)))) (PreH12 : (FenwickQueryState a pos pos_2 sum_2)) ,
  ((sum_2 + (Znth pos_2 bit_l (0 : Int))) <= INT_MAX)

noncomputable def query_entail_wit_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.binary_indexed_tree.binary_indexed_tree_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (bit_l : (List Int)) (n : Int) (pos : Int) (pos_2 : Int) (sum_2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (FenwickLowbit (pos_2)))) (PreH2 : (pos_2 > (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((0 : Int) <= pos_2)) (PreH6 : (pos_2 <= pos)) (PreH7 : (pos <= n)) (PreH8 : (INT_MIN <= sum_2)) (PreH9 : (sum_2 <= INT_MAX)) (PreH10 : (FenwickRep a bit_l n)) (PreH11 : forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a)))) <= INT_MAX)))) (PreH12 : (FenwickQueryState a pos pos_2 sum_2)) ,
  (INT_MIN <= (sum_2 + (Znth pos_2 bit_l (0 : Int))))

noncomputable def query_entail_wit_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.binary_indexed_tree.binary_indexed_tree_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (bit_l : (List Int)) (n : Int) (pos : Int) (pos_2 : Int) (sum_2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (FenwickLowbit (pos_2)))) (PreH2 : (pos_2 > (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((0 : Int) <= pos_2)) (PreH6 : (pos_2 <= pos)) (PreH7 : (pos <= n)) (PreH8 : (INT_MIN <= sum_2)) (PreH9 : (sum_2 <= INT_MAX)) (PreH10 : (FenwickRep a bit_l n)) (PreH11 : forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a)))) <= INT_MAX)))) (PreH12 : (FenwickQueryState a pos pos_2 sum_2)) ,
  ((pos_2 - retval) <= pos)

noncomputable def query_entail_wit_2_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.binary_indexed_tree.binary_indexed_tree_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (bit_l : (List Int)) (n : Int) (pos : Int) (pos_2 : Int) (sum_2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (FenwickLowbit (pos_2)))) (PreH2 : (pos_2 > (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((0 : Int) <= pos_2)) (PreH6 : (pos_2 <= pos)) (PreH7 : (pos <= n)) (PreH8 : (INT_MIN <= sum_2)) (PreH9 : (sum_2 <= INT_MAX)) (PreH10 : (FenwickRep a bit_l n)) (PreH11 : forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a)))) <= INT_MAX)))) (PreH12 : (FenwickQueryState a pos pos_2 sum_2)) ,
  ((0 : Int) <= (pos_2 - retval))

noncomputable def query_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.binary_indexed_tree.binary_indexed_tree_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : (List Int)) (bit_l : (List Int)) (n : Int) (bit : Int) (pos : Int) (pos_2 : Int) (sum_2 : Int) ,
forall (PreH1 : (pos_2 <= (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : ((0 : Int) <= pos_2)) (PreH5 : (pos_2 <= pos)) (PreH6 : (pos <= n)) (PreH7 : (INT_MIN <= sum_2)) (PreH8 : (sum_2 <= INT_MAX)) (PreH9 : (FenwickRep a bit_l n)) (PreH10 : forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a)))) <= INT_MAX)))) (PreH11 : (FenwickQueryState a pos pos_2 sum_2)) ,
  (intArray.full bit (n + 1) bit_l)
|--
  “ (sum_2 = (FenwickPrefixSum (a) (pos))) ”
  &&  (intArray.full bit (n + 1) bit_l)
) ∨
(
forall (a : (List Int)) (bit_l : (List Int)) (n : Int) (pos : Int) (pos_2 : Int) (sum_2 : Int) ,
forall (PreH1 : (pos_2 <= (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : ((0 : Int) <= pos_2)) (PreH5 : (pos_2 <= pos)) (PreH6 : (pos <= n)) (PreH7 : (INT_MIN <= sum_2)) (PreH8 : (sum_2 <= INT_MAX)) (PreH9 : (FenwickRep a bit_l n)) (PreH10 : forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a)))) <= INT_MAX)))) (PreH11 : (FenwickQueryState a pos pos_2 sum_2)) ,
  TT && emp 
|--
  “ (sum_2 = (FenwickPrefixSum (a) (pos))) ”
  &&  emp
)

noncomputable def query_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.binary_indexed_tree.binary_indexed_tree_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (bit_l : (List Int)) (n : Int) (pos : Int) (pos_2 : Int) (sum_2 : Int) ,
forall (PreH1 : (pos_2 <= (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : ((0 : Int) <= pos_2)) (PreH5 : (pos_2 <= pos)) (PreH6 : (pos <= n)) (PreH7 : (INT_MIN <= sum_2)) (PreH8 : (sum_2 <= INT_MAX)) (PreH9 : (FenwickRep a bit_l n)) (PreH10 : forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a)))) <= INT_MAX)))) (PreH11 : (FenwickQueryState a pos pos_2 sum_2)) ,
  (sum_2 = (FenwickPrefixSum (a) (pos)))

noncomputable def query_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.binary_indexed_tree.binary_indexed_tree_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (bit_l : (List Int)) (n : Int) (bit : Int) (pos : Int) (pos_2 : Int) (sum_2 : Int) ,
forall (PreH1 : (pos_2 > (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : ((0 : Int) <= pos_2)) (PreH5 : (pos_2 <= pos)) (PreH6 : (pos <= n)) (PreH7 : (INT_MIN <= sum_2)) (PreH8 : (sum_2 <= INT_MAX)) (PreH9 : (FenwickRep a bit_l n)) (PreH10 : forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a)))) <= INT_MAX)))) (PreH11 : (FenwickQueryState a pos pos_2 sum_2)) ,
  (intArray.full bit (n + 1) bit_l)
|--
  “ (pos_2 > (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= pos_2) ” &&
  “ (pos_2 <= pos) ” &&
  “ (pos <= n) ” &&
  “ (INT_MIN <= sum_2) ” &&
  “ (sum_2 <= INT_MAX) ” &&
  “ (FenwickRep a bit_l n) ” &&
  “ forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a)))) <= INT_MAX))) ” &&
  “ (FenwickQueryState a pos pos_2 sum_2) ”
  &&  (((bit + (pos_2 * sizeof(INT)))) # Int |-> ((Znth pos_2 bit_l (0 : Int))))
  ** (intArray.missing_i bit pos_2 (0 : Int) (n + 1) bit_l)

noncomputable def query_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.binary_indexed_tree.binary_indexed_tree_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : (List Int)) (bit_l : (List Int)) (n : Int) (bit : Int) (pos : Int) (pos_2 : Int) (sum_2 : Int) ,
forall (PreH1 : (pos_2 > (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : ((0 : Int) <= pos_2)) (PreH5 : (pos_2 <= pos)) (PreH6 : (pos <= n)) (PreH7 : (INT_MIN <= sum_2)) (PreH8 : (sum_2 <= INT_MAX)) (PreH9 : (FenwickRep a bit_l n)) (PreH10 : forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a)))) <= INT_MAX)))) (PreH11 : (FenwickQueryState a pos pos_2 sum_2)) ,
  (intArray.full bit (n + 1) bit_l)
|--
  “ (1 <= pos_2) ” &&
  “ (pos_2 <= INT_MAX) ” &&
  “ (pos_2 > (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= pos_2) ” &&
  “ (pos_2 <= pos) ” &&
  “ (pos <= n) ” &&
  “ (INT_MIN <= sum_2) ” &&
  “ (sum_2 <= INT_MAX) ” &&
  “ (FenwickRep a bit_l n) ” &&
  “ forall (lo : Int), forall (hi : Int), ((((1 <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a))))) ∧ ((ListLib.sum (((@sublist Int) (lo) ((hi + 1)) (a)))) <= INT_MAX))) ” &&
  “ (FenwickQueryState a pos pos_2 sum_2) ”
  &&  (intArray.full bit (n + 1) bit_l)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_lowbit_safety_wit_1 : lowbit_safety_wit_1 (programVariables := programVariables)
  proof_of_add_partial_solve_wit_1 : add_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_add_partial_solve_wit_2 : add_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_add_partial_solve_wit_3 : add_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_query_safety_wit_1 : query_safety_wit_1 (programVariables := programVariables)
  proof_of_query_safety_wit_2 : query_safety_wit_2 (programVariables := programVariables)
  proof_of_query_partial_solve_wit_1 : query_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_query_partial_solve_wit_2 : query_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_lowbit_return_wit_1 : lowbit_return_wit_1 (programVariables := programVariables)
  proof_of_add_safety_wit_1 : add_safety_wit_1 (programVariables := programVariables)
  proof_of_add_safety_wit_2 : add_safety_wit_2 (programVariables := programVariables)
  proof_of_add_entail_wit_1 : add_entail_wit_1 (programVariables := programVariables)
  proof_of_add_entail_wit_2 : add_entail_wit_2 (programVariables := programVariables)
  proof_of_add_return_wit_1 : add_return_wit_1 (programVariables := programVariables)
  proof_of_query_safety_wit_3 : query_safety_wit_3 (programVariables := programVariables)
  proof_of_query_safety_wit_4 : query_safety_wit_4 (programVariables := programVariables)
  proof_of_query_entail_wit_1 : query_entail_wit_1 (programVariables := programVariables)
  proof_of_query_entail_wit_2 : query_entail_wit_2 (programVariables := programVariables)
  proof_of_query_return_wit_1 : query_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Data_structures.binary_indexed_tree.binary_indexed_tree_goal
