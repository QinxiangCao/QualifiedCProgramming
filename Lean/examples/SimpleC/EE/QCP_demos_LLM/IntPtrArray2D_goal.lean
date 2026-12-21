import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_c_program
import SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_c_program_spec

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_c_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance IntPtrArray2D_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def max_fill_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((0 : Int) <= grid_rows)) (PreH2 : (grid_rows <= 100)) (PreH3 : ((0 : Int) <= grid_cols)) (PreH4 : (grid_cols <= 100)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 10)) (PreH7 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < grid_rows)) -> (((@Zlength Int) ((Znth i rows __default))) = grid_cols))) (PreH9 : forall (i : Int), forall (j : Int), ((((((0 : Int) <= i) ∧ (i < grid_rows)) ∧ ((0 : Int) <= j)) ∧ (j < grid_cols)) -> (((0 : Int) <= (Znth j (Znth i rows __default) (0 : Int))) ∧ ((Znth j (Znth i rows __default) (0 : Int)) <= 1)))) ,
  ((( &( "out" ) )) # Int |->_)
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "grid_rows" ) )) # Int |-> (grid_rows))
  ** ((( &( "grid_cols" ) )) # Int |-> (grid_cols))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** (intPtrArray2.full grid grid_rows rows)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def max_fill_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((0 : Int) <= grid_rows)) (PreH2 : (grid_rows <= 100)) (PreH3 : ((0 : Int) <= grid_cols)) (PreH4 : (grid_cols <= 100)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 10)) (PreH7 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < grid_rows)) -> (((@Zlength Int) ((Znth i rows __default))) = grid_cols))) (PreH9 : forall (i : Int), forall (j : Int), ((((((0 : Int) <= i) ∧ (i < grid_rows)) ∧ ((0 : Int) <= j)) ∧ (j < grid_cols)) -> (((0 : Int) <= (Znth j (Znth i rows __default) (0 : Int))) ∧ ((Znth j (Znth i rows __default) (0 : Int)) <= 1)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "out" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "grid_rows" ) )) # Int |-> (grid_rows))
  ** ((( &( "grid_cols" ) )) # Int |-> (grid_cols))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** (intPtrArray2.full grid grid_rows rows)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def max_fill_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (i : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < grid_rows)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= grid_rows)) (PreH4 : ((0 : Int) <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : ((0 : Int) <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH12 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH13 : ((0 : Int) <= out)) (PreH14 : (out <= (i * grid_cols))) ,
  ((( &( "sum" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "grid_rows" ) )) # Int |-> (grid_rows))
  ** ((( &( "grid_cols" ) )) # Int |-> (grid_cols))
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "out" ) )) # Int |-> (out))
  ** (intPtrArray2.full grid grid_rows rows)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def max_fill_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (row_ptr : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < grid_rows)) (PreH3 : ((0 : Int) <= grid_rows)) (PreH4 : (grid_rows <= 100)) (PreH5 : ((0 : Int) <= grid_cols)) (PreH6 : (grid_cols <= 100)) (PreH7 : (1 <= capacity)) (PreH8 : (capacity <= 10)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < grid_rows)) (PreH11 : ((0 : Int) <= sum)) (PreH12 : (sum <= grid_cols)) (PreH13 : ((0 : Int) <= out)) (PreH14 : (out <= (i * grid_cols))) (PreH15 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH16 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH17 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH18 : (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols)) (PreH19 : ((0 : Int) <= out)) (PreH20 : (out <= (i * grid_cols))) (PreH21 : (sum = (0 : Int))) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "grid_rows" ) )) # Int |-> (grid_rows))
  ** ((( &( "grid_cols" ) )) # Int |-> (grid_cols))
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** ((( &( "out" ) )) # Int |-> (out))
  ** (intPtrArray2.missing_i grid grid_rows i row_ptr rows)
  ** (((grid + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (i) (rows) ((@List.nil Int))))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def max_fill_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (row_ptr : Int) (j : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j < grid_cols)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= grid_cols)) (PreH4 : ((0 : Int) <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : ((0 : Int) <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < grid_rows)) (PreH12 : ((0 : Int) <= sum)) (PreH13 : (sum <= grid_cols)) (PreH14 : ((0 : Int) <= out)) (PreH15 : (out <= (i * grid_cols))) (PreH16 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH17 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH18 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH19 : (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < grid_rows)) (PreH22 : ((0 : Int) <= sum)) (PreH23 : (sum <= j)) (PreH24 : ((0 : Int) <= out)) (PreH25 : (out <= (i * grid_cols))) ,
  (intArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (i) (rows) ((@List.nil Int))))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "grid_rows" ) )) # Int |-> (grid_rows))
  ** ((( &( "grid_cols" ) )) # Int |-> (grid_cols))
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int |-> ((sum + (Znth j ((@Znth (List Int)) (i) (rows) ((@List.nil Int))) (0 : Int)))))
  ** ((( &( "out" ) )) # Int |-> (out))
  ** (intPtrArray2.missing_i grid grid_rows i row_ptr rows)
  ** (((grid + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def max_fill_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (row_ptr : Int) (j : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j < grid_cols)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= grid_cols)) (PreH4 : ((0 : Int) <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : ((0 : Int) <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < grid_rows)) (PreH12 : ((0 : Int) <= sum)) (PreH13 : (sum <= grid_cols)) (PreH14 : ((0 : Int) <= out)) (PreH15 : (out <= (i * grid_cols))) (PreH16 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH17 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH18 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH19 : (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < grid_rows)) (PreH22 : ((0 : Int) <= sum)) (PreH23 : (sum <= j)) (PreH24 : ((0 : Int) <= out)) (PreH25 : (out <= (i * grid_cols))) ,
  (intArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (i) (rows) ((@List.nil Int))))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "grid_rows" ) )) # Int |-> (grid_rows))
  ** ((( &( "grid_cols" ) )) # Int |-> (grid_cols))
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int |-> ((sum + (Znth j ((@Znth (List Int)) (i) (rows) ((@List.nil Int))) (0 : Int)))))
  ** ((( &( "out" ) )) # Int |-> (out))
  ** (intPtrArray2.missing_i grid grid_rows i row_ptr rows)
  ** (((grid + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def max_fill_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (row_ptr : Int) (j : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j < grid_cols)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= grid_cols)) (PreH4 : ((0 : Int) <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : ((0 : Int) <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < grid_rows)) (PreH12 : ((0 : Int) <= sum)) (PreH13 : (sum <= grid_cols)) (PreH14 : ((0 : Int) <= out)) (PreH15 : (out <= (i * grid_cols))) (PreH16 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH17 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH18 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH19 : (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < grid_rows)) (PreH22 : ((0 : Int) <= sum)) (PreH23 : (sum <= j)) (PreH24 : ((0 : Int) <= out)) (PreH25 : (out <= (i * grid_cols))) ,
  (intArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (i) (rows) ((@List.nil Int))))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "grid_rows" ) )) # Int |-> (grid_rows))
  ** ((( &( "grid_cols" ) )) # Int |-> (grid_cols))
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** ((( &( "out" ) )) # Int |-> (out))
  ** (intPtrArray2.missing_i grid grid_rows i row_ptr rows)
  ** (((grid + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ ((sum + (Znth j ((@Znth (List Int)) (i) (rows) ((@List.nil Int))) (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (sum + (Znth j ((@Znth (List Int)) (i) (rows) ((@List.nil Int))) (0 : Int)))) ”
) ∨
(
forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (row_ptr : Int) (j : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j < grid_cols)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= grid_cols)) (PreH4 : ((0 : Int) <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : ((0 : Int) <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < grid_rows)) (PreH12 : ((0 : Int) <= sum)) (PreH13 : (sum <= grid_cols)) (PreH14 : ((0 : Int) <= out)) (PreH15 : (out <= (i * grid_cols))) (PreH16 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH17 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH18 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH19 : (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < grid_rows)) (PreH22 : ((0 : Int) <= sum)) (PreH23 : (sum <= j)) (PreH24 : ((0 : Int) <= out)) (PreH25 : (out <= (i * grid_cols))) ,
  (intArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (i) (rows) ((@List.nil Int))))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "grid_rows" ) )) # Int |-> (grid_rows))
  ** ((( &( "grid_cols" ) )) # Int |-> (grid_cols))
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** ((( &( "out" ) )) # Int |-> (out))
  ** (intPtrArray2.missing_i grid grid_rows i row_ptr rows)
  ** (((grid + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ ((sum + (Znth j ((@Znth (List Int)) (i) (rows) ((@List.nil Int))) (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (sum + (Znth j ((@Znth (List Int)) (i) (rows) ((@List.nil Int))) (0 : Int)))) ”
)

noncomputable def max_fill_safety_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (row_ptr : Int) (j : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j < grid_cols)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= grid_cols)) (PreH4 : ((0 : Int) <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : ((0 : Int) <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < grid_rows)) (PreH12 : ((0 : Int) <= sum)) (PreH13 : (sum <= grid_cols)) (PreH14 : ((0 : Int) <= out)) (PreH15 : (out <= (i * grid_cols))) (PreH16 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH17 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH18 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH19 : (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < grid_rows)) (PreH22 : ((0 : Int) <= sum)) (PreH23 : (sum <= j)) (PreH24 : ((0 : Int) <= out)) (PreH25 : (out <= (i * grid_cols))) ,
  (intArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (i) (rows) ((@List.nil Int))))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "grid_rows" ) )) # Int |-> (grid_rows))
  ** ((( &( "grid_cols" ) )) # Int |-> (grid_cols))
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** ((( &( "out" ) )) # Int |-> (out))
  ** (intPtrArray2.missing_i grid grid_rows i row_ptr rows)
  ** (((grid + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ ((sum + (Znth j ((@Znth (List Int)) (i) (rows) ((@List.nil Int))) (0 : Int))) <= INT_MAX) ”

noncomputable def max_fill_safety_wit_7_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (row_ptr : Int) (j : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j < grid_cols)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= grid_cols)) (PreH4 : ((0 : Int) <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : ((0 : Int) <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < grid_rows)) (PreH12 : ((0 : Int) <= sum)) (PreH13 : (sum <= grid_cols)) (PreH14 : ((0 : Int) <= out)) (PreH15 : (out <= (i * grid_cols))) (PreH16 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH17 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH18 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH19 : (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < grid_rows)) (PreH22 : ((0 : Int) <= sum)) (PreH23 : (sum <= j)) (PreH24 : ((0 : Int) <= out)) (PreH25 : (out <= (i * grid_cols))) ,
  (intArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (i) (rows) ((@List.nil Int))))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "grid_rows" ) )) # Int |-> (grid_rows))
  ** ((( &( "grid_cols" ) )) # Int |-> (grid_cols))
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** ((( &( "out" ) )) # Int |-> (out))
  ** (intPtrArray2.missing_i grid grid_rows i row_ptr rows)
  ** (((grid + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ ((INT_MIN) <= (sum + (Znth j ((@Znth (List Int)) (i) (rows) ((@List.nil Int))) (0 : Int)))) ”

noncomputable def max_fill_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((0 : Int) <= grid_rows)) (PreH2 : (grid_rows <= 100)) (PreH3 : ((0 : Int) <= grid_cols)) (PreH4 : (grid_cols <= 100)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 10)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < grid_rows)) (PreH9 : ((0 : Int) <= sum)) (PreH10 : (sum <= grid_cols)) (PreH11 : ((0 : Int) <= out)) (PreH12 : (out <= (i * grid_cols))) (PreH13 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH14 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH15 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** ((( &( "out" ) )) # Int |-> (out))
  ** ((( &( "grid_rows" ) )) # Int |-> (grid_rows))
  ** ((( &( "grid_cols" ) )) # Int |-> (grid_cols))
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** (intPtrArray2.full grid grid_rows rows)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def max_fill_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (sum > (0 : Int))) (PreH2 : ((0 : Int) <= grid_rows)) (PreH3 : (grid_rows <= 100)) (PreH4 : ((0 : Int) <= grid_cols)) (PreH5 : (grid_cols <= 100)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 10)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < grid_rows)) (PreH10 : ((0 : Int) <= sum)) (PreH11 : (sum <= grid_cols)) (PreH12 : ((0 : Int) <= out)) (PreH13 : (out <= (i * grid_cols))) (PreH14 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH16 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** ((( &( "out" ) )) # Int |-> (out))
  ** ((( &( "grid_rows" ) )) # Int |-> (grid_rows))
  ** ((( &( "grid_cols" ) )) # Int |-> (grid_cols))
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** (intPtrArray2.full grid grid_rows rows)
|--
  “ ((out + ((Z.quot (sum - 1) capacity) + 1)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (out + ((Z.quot (sum - 1) capacity) + 1))) ”
) ∨
(
forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (sum > (0 : Int))) (PreH2 : ((0 : Int) <= grid_rows)) (PreH3 : (grid_rows <= 100)) (PreH4 : ((0 : Int) <= grid_cols)) (PreH5 : (grid_cols <= 100)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 10)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < grid_rows)) (PreH10 : ((0 : Int) <= sum)) (PreH11 : (sum <= grid_cols)) (PreH12 : ((0 : Int) <= out)) (PreH13 : (out <= (i * grid_cols))) (PreH14 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH16 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** ((( &( "out" ) )) # Int |-> (out))
  ** ((( &( "grid_rows" ) )) # Int |-> (grid_rows))
  ** ((( &( "grid_cols" ) )) # Int |-> (grid_cols))
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** (intPtrArray2.full grid grid_rows rows)
|--
  “ ((out + ((Z.quot (sum - 1) capacity) + 1)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (out + ((Z.quot (sum - 1) capacity) + 1))) ”
)

noncomputable def max_fill_safety_wit_9_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (sum > (0 : Int))) (PreH2 : ((0 : Int) <= grid_rows)) (PreH3 : (grid_rows <= 100)) (PreH4 : ((0 : Int) <= grid_cols)) (PreH5 : (grid_cols <= 100)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 10)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < grid_rows)) (PreH10 : ((0 : Int) <= sum)) (PreH11 : (sum <= grid_cols)) (PreH12 : ((0 : Int) <= out)) (PreH13 : (out <= (i * grid_cols))) (PreH14 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH16 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** ((( &( "out" ) )) # Int |-> (out))
  ** ((( &( "grid_rows" ) )) # Int |-> (grid_rows))
  ** ((( &( "grid_cols" ) )) # Int |-> (grid_cols))
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** (intPtrArray2.full grid grid_rows rows)
|--
  “ ((out + ((Z.quot (sum - 1) capacity) + 1)) <= INT_MAX) ”

noncomputable def max_fill_safety_wit_9_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (sum > (0 : Int))) (PreH2 : ((0 : Int) <= grid_rows)) (PreH3 : (grid_rows <= 100)) (PreH4 : ((0 : Int) <= grid_cols)) (PreH5 : (grid_cols <= 100)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 10)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < grid_rows)) (PreH10 : ((0 : Int) <= sum)) (PreH11 : (sum <= grid_cols)) (PreH12 : ((0 : Int) <= out)) (PreH13 : (out <= (i * grid_cols))) (PreH14 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH16 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** ((( &( "out" ) )) # Int |-> (out))
  ** ((( &( "grid_rows" ) )) # Int |-> (grid_rows))
  ** ((( &( "grid_cols" ) )) # Int |-> (grid_cols))
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** (intPtrArray2.full grid grid_rows rows)
|--
  “ ((INT_MIN) <= (out + ((Z.quot (sum - 1) capacity) + 1))) ”

noncomputable def max_fill_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (sum > (0 : Int))) (PreH2 : ((0 : Int) <= grid_rows)) (PreH3 : (grid_rows <= 100)) (PreH4 : ((0 : Int) <= grid_cols)) (PreH5 : (grid_cols <= 100)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 10)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < grid_rows)) (PreH10 : ((0 : Int) <= sum)) (PreH11 : (sum <= grid_cols)) (PreH12 : ((0 : Int) <= out)) (PreH13 : (out <= (i * grid_cols))) (PreH14 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH16 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** ((( &( "out" ) )) # Int |-> (out))
  ** ((( &( "grid_rows" ) )) # Int |-> (grid_rows))
  ** ((( &( "grid_cols" ) )) # Int |-> (grid_cols))
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** (intPtrArray2.full grid grid_rows rows)
|--
  “ (((Z.quot (sum - 1) capacity) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot (sum - 1) capacity) + 1)) ”
) ∨
(
forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (sum > (0 : Int))) (PreH2 : ((0 : Int) <= grid_rows)) (PreH3 : (grid_rows <= 100)) (PreH4 : ((0 : Int) <= grid_cols)) (PreH5 : (grid_cols <= 100)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 10)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < grid_rows)) (PreH10 : ((0 : Int) <= sum)) (PreH11 : (sum <= grid_cols)) (PreH12 : ((0 : Int) <= out)) (PreH13 : (out <= (i * grid_cols))) (PreH14 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH16 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** ((( &( "out" ) )) # Int |-> (out))
  ** ((( &( "grid_rows" ) )) # Int |-> (grid_rows))
  ** ((( &( "grid_cols" ) )) # Int |-> (grid_cols))
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** (intPtrArray2.full grid grid_rows rows)
|--
  “ (((Z.quot (sum - 1) capacity) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot (sum - 1) capacity) + 1)) ”
)

noncomputable def max_fill_safety_wit_10_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (sum > (0 : Int))) (PreH2 : ((0 : Int) <= grid_rows)) (PreH3 : (grid_rows <= 100)) (PreH4 : ((0 : Int) <= grid_cols)) (PreH5 : (grid_cols <= 100)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 10)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < grid_rows)) (PreH10 : ((0 : Int) <= sum)) (PreH11 : (sum <= grid_cols)) (PreH12 : ((0 : Int) <= out)) (PreH13 : (out <= (i * grid_cols))) (PreH14 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH16 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** ((( &( "out" ) )) # Int |-> (out))
  ** ((( &( "grid_rows" ) )) # Int |-> (grid_rows))
  ** ((( &( "grid_cols" ) )) # Int |-> (grid_cols))
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** (intPtrArray2.full grid grid_rows rows)
|--
  “ (((Z.quot (sum - 1) capacity) + 1) <= INT_MAX) ”

noncomputable def max_fill_safety_wit_10_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (sum > (0 : Int))) (PreH2 : ((0 : Int) <= grid_rows)) (PreH3 : (grid_rows <= 100)) (PreH4 : ((0 : Int) <= grid_cols)) (PreH5 : (grid_cols <= 100)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 10)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < grid_rows)) (PreH10 : ((0 : Int) <= sum)) (PreH11 : (sum <= grid_cols)) (PreH12 : ((0 : Int) <= out)) (PreH13 : (out <= (i * grid_cols))) (PreH14 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH16 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** ((( &( "out" ) )) # Int |-> (out))
  ** ((( &( "grid_rows" ) )) # Int |-> (grid_rows))
  ** ((( &( "grid_cols" ) )) # Int |-> (grid_cols))
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** (intPtrArray2.full grid grid_rows rows)
|--
  “ ((INT_MIN) <= ((Z.quot (sum - 1) capacity) + 1)) ”

noncomputable def max_fill_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (sum > (0 : Int))) (PreH2 : ((0 : Int) <= grid_rows)) (PreH3 : (grid_rows <= 100)) (PreH4 : ((0 : Int) <= grid_cols)) (PreH5 : (grid_cols <= 100)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 10)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < grid_rows)) (PreH10 : ((0 : Int) <= sum)) (PreH11 : (sum <= grid_cols)) (PreH12 : ((0 : Int) <= out)) (PreH13 : (out <= (i * grid_cols))) (PreH14 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH16 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** ((( &( "out" ) )) # Int |-> (out))
  ** ((( &( "grid_rows" ) )) # Int |-> (grid_rows))
  ** ((( &( "grid_cols" ) )) # Int |-> (grid_cols))
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** (intPtrArray2.full grid grid_rows rows)
|--
  “ (((sum - 1) ≠ (INT_MIN)) ∨ (capacity ≠ (-1))) ” &&
  “ (capacity ≠ (0 : Int)) ”

noncomputable def max_fill_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (sum > (0 : Int))) (PreH2 : ((0 : Int) <= grid_rows)) (PreH3 : (grid_rows <= 100)) (PreH4 : ((0 : Int) <= grid_cols)) (PreH5 : (grid_cols <= 100)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 10)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < grid_rows)) (PreH10 : ((0 : Int) <= sum)) (PreH11 : (sum <= grid_cols)) (PreH12 : ((0 : Int) <= out)) (PreH13 : (out <= (i * grid_cols))) (PreH14 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH16 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** ((( &( "out" ) )) # Int |-> (out))
  ** ((( &( "grid_rows" ) )) # Int |-> (grid_rows))
  ** ((( &( "grid_cols" ) )) # Int |-> (grid_cols))
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** (intPtrArray2.full grid grid_rows rows)
|--
  “ ((sum - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (sum - 1)) ”

noncomputable def max_fill_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (sum > (0 : Int))) (PreH2 : ((0 : Int) <= grid_rows)) (PreH3 : (grid_rows <= 100)) (PreH4 : ((0 : Int) <= grid_cols)) (PreH5 : (grid_cols <= 100)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 10)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < grid_rows)) (PreH10 : ((0 : Int) <= sum)) (PreH11 : (sum <= grid_cols)) (PreH12 : ((0 : Int) <= out)) (PreH13 : (out <= (i * grid_cols))) (PreH14 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH16 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** ((( &( "out" ) )) # Int |-> (out))
  ** ((( &( "grid_rows" ) )) # Int |-> (grid_rows))
  ** ((( &( "grid_cols" ) )) # Int |-> (grid_cols))
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** (intPtrArray2.full grid grid_rows rows)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def max_fill_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (sum > (0 : Int))) (PreH2 : ((0 : Int) <= grid_rows)) (PreH3 : (grid_rows <= 100)) (PreH4 : ((0 : Int) <= grid_cols)) (PreH5 : (grid_cols <= 100)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 10)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < grid_rows)) (PreH10 : ((0 : Int) <= sum)) (PreH11 : (sum <= grid_cols)) (PreH12 : ((0 : Int) <= out)) (PreH13 : (out <= (i * grid_cols))) (PreH14 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH16 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** ((( &( "out" ) )) # Int |-> (out))
  ** ((( &( "grid_rows" ) )) # Int |-> (grid_rows))
  ** ((( &( "grid_cols" ) )) # Int |-> (grid_cols))
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** (intPtrArray2.full grid grid_rows rows)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def max_fill_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (sum > (0 : Int))) (PreH2 : ((0 : Int) <= grid_rows)) (PreH3 : (grid_rows <= 100)) (PreH4 : ((0 : Int) <= grid_cols)) (PreH5 : (grid_cols <= 100)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 10)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < grid_rows)) (PreH10 : ((0 : Int) <= sum)) (PreH11 : (sum <= grid_cols)) (PreH12 : ((0 : Int) <= out)) (PreH13 : (out <= (i * grid_cols))) (PreH14 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH16 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "out" ) )) # Int |-> ((out + ((Z.quot (sum - 1) capacity) + 1))))
  ** ((( &( "grid_rows" ) )) # Int |-> (grid_rows))
  ** ((( &( "grid_cols" ) )) # Int |-> (grid_cols))
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** (intPtrArray2.full grid grid_rows rows)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def max_fill_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (sum > (0 : Int))) (PreH2 : ((0 : Int) <= grid_rows)) (PreH3 : (grid_rows <= 100)) (PreH4 : ((0 : Int) <= grid_cols)) (PreH5 : (grid_cols <= 100)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 10)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < grid_rows)) (PreH10 : ((0 : Int) <= sum)) (PreH11 : (sum <= grid_cols)) (PreH12 : ((0 : Int) <= out)) (PreH13 : (out <= (i * grid_cols))) (PreH14 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH16 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "out" ) )) # Int |-> ((out + ((Z.quot (sum - 1) capacity) + 1))))
  ** ((( &( "grid_rows" ) )) # Int |-> (grid_rows))
  ** ((( &( "grid_cols" ) )) # Int |-> (grid_cols))
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** (intPtrArray2.full grid grid_rows rows)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def max_fill_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (sum <= (0 : Int))) (PreH2 : ((0 : Int) <= grid_rows)) (PreH3 : (grid_rows <= 100)) (PreH4 : ((0 : Int) <= grid_cols)) (PreH5 : (grid_cols <= 100)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 10)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < grid_rows)) (PreH10 : ((0 : Int) <= sum)) (PreH11 : (sum <= grid_cols)) (PreH12 : ((0 : Int) <= out)) (PreH13 : (out <= (i * grid_cols))) (PreH14 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH16 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "out" ) )) # Int |-> (out))
  ** ((( &( "grid_rows" ) )) # Int |-> (grid_rows))
  ** ((( &( "grid_cols" ) )) # Int |-> (grid_cols))
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** (intPtrArray2.full grid grid_rows rows)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def max_fill_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (sum <= (0 : Int))) (PreH2 : ((0 : Int) <= grid_rows)) (PreH3 : (grid_rows <= 100)) (PreH4 : ((0 : Int) <= grid_cols)) (PreH5 : (grid_cols <= 100)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 10)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < grid_rows)) (PreH10 : ((0 : Int) <= sum)) (PreH11 : (sum <= grid_cols)) (PreH12 : ((0 : Int) <= out)) (PreH13 : (out <= (i * grid_cols))) (PreH14 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH16 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "out" ) )) # Int |-> (out))
  ** ((( &( "grid_rows" ) )) # Int |-> (grid_rows))
  ** ((( &( "grid_cols" ) )) # Int |-> (grid_cols))
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** (intPtrArray2.full grid grid_rows rows)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def max_fill_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((0 : Int) <= grid_rows)) (PreH2 : (grid_rows <= 100)) (PreH3 : ((0 : Int) <= grid_cols)) (PreH4 : (grid_cols <= 100)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 10)) (PreH7 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < grid_rows)) -> (((@Zlength Int) ((Znth i rows __default))) = grid_cols))) (PreH9 : forall (i : Int), forall (j : Int), ((((((0 : Int) <= i) ∧ (i < grid_rows)) ∧ ((0 : Int) <= j)) ∧ (j < grid_cols)) -> (((0 : Int) <= (Znth j (Znth i rows __default) (0 : Int))) ∧ ((Znth j (Znth i rows __default) (0 : Int)) <= 1)))) ,
  (intPtrArray2.full grid grid_rows rows)
|--
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= grid_rows) ” &&
  “ ((0 : Int) <= grid_rows) ” &&
  “ (grid_rows <= 100) ” &&
  “ ((0 : Int) <= grid_cols) ” &&
  “ (grid_cols <= 100) ” &&
  “ (1 <= capacity) ” &&
  “ (capacity <= 10) ” &&
  “ (((@Zlength (List Int)) (rows)) = grid_rows) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols)) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((0 : Int) * grid_cols)) ”
  &&  (intPtrArray2.full grid grid_rows rows)

noncomputable def max_fill_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (i : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < grid_rows)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= grid_rows)) (PreH4 : ((0 : Int) <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : ((0 : Int) <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH12 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH13 : ((0 : Int) <= out)) (PreH14 : (out <= (i * grid_cols))) ,
  (intPtrArray2.full grid grid_rows rows)
|--
  EX row_ptr : Int,
  “ ((0 : Int) <= i) ” &&
  “ (i < grid_rows) ” &&
  “ ((0 : Int) <= grid_rows) ” &&
  “ (grid_rows <= 100) ” &&
  “ ((0 : Int) <= grid_cols) ” &&
  “ (grid_cols <= 100) ” &&
  “ (1 <= capacity) ” &&
  “ (capacity <= 10) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < grid_rows) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= grid_cols) ” &&
  “ ((0 : Int) <= out) ” &&
  “ (out <= (i * grid_cols)) ” &&
  “ (((@Zlength (List Int)) (rows)) = grid_rows) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols)) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1))) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols) ” &&
  “ ((0 : Int) <= out) ” &&
  “ (out <= (i * grid_cols)) ” &&
  “ ((0 : Int) = (0 : Int)) ”
  &&  (intPtrArray2.missing_i grid grid_rows i row_ptr rows)
  ** (((grid + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (i) (rows) ((@List.nil Int))))
) ∨
(
forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (i : Int) (out : Int) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < grid_rows)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= grid_rows)) (PreH4 : ((0 : Int) <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : ((0 : Int) <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH12 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH13 : ((0 : Int) <= out)) (PreH14 : (out <= (i * grid_cols))) ,
  (intArray.full row_ptr ((@Zlength Int) ((Znth i rows __default))) (Znth i rows __default))
  ** (intPtrArray2.missing_i grid grid_rows i row_ptr rows)
|--
  “ (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols) ”
  &&  (intPtrArray2.missing_i grid grid_rows i row_ptr rows)
  ** (intArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (i) (rows) ((@List.nil Int))))
)

noncomputable def max_fill_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (i : Int) (out : Int) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < grid_rows)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= grid_rows)) (PreH4 : ((0 : Int) <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : ((0 : Int) <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH12 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH13 : ((0 : Int) <= out)) (PreH14 : (out <= (i * grid_cols))) ,
  (intArray.full row_ptr ((@Zlength Int) ((Znth i rows __default))) (Znth i rows __default))
  ** (intPtrArray2.missing_i grid grid_rows i row_ptr rows)
|--
  “ (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols) ”

noncomputable def max_fill_entail_wit_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (i : Int) (out : Int) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < grid_rows)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= grid_rows)) (PreH4 : ((0 : Int) <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : ((0 : Int) <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH12 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH13 : ((0 : Int) <= out)) (PreH14 : (out <= (i * grid_cols))) ,
  (intArray.full row_ptr ((@Zlength Int) ((Znth i rows __default))) (Znth i rows __default))
  ** (intPtrArray2.missing_i grid grid_rows i row_ptr rows)
|--
  (intPtrArray2.missing_i grid grid_rows i row_ptr rows)
  ** (intArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (i) (rows) ((@List.nil Int))))

noncomputable def max_fill_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (row_ptr : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < grid_rows)) (PreH3 : ((0 : Int) <= grid_rows)) (PreH4 : (grid_rows <= 100)) (PreH5 : ((0 : Int) <= grid_cols)) (PreH6 : (grid_cols <= 100)) (PreH7 : (1 <= capacity)) (PreH8 : (capacity <= 10)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < grid_rows)) (PreH11 : ((0 : Int) <= sum)) (PreH12 : (sum <= grid_cols)) (PreH13 : ((0 : Int) <= out)) (PreH14 : (out <= (i * grid_cols))) (PreH15 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH16 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH17 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH18 : (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols)) (PreH19 : ((0 : Int) <= out)) (PreH20 : (out <= (i * grid_cols))) (PreH21 : (sum = (0 : Int))) ,
  (intPtrArray2.missing_i grid grid_rows i row_ptr rows)
  ** (((grid + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (i) (rows) ((@List.nil Int))))
|--
  EX row_ptr_2 : Int,
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= grid_cols) ” &&
  “ ((0 : Int) <= grid_rows) ” &&
  “ (grid_rows <= 100) ” &&
  “ ((0 : Int) <= grid_cols) ” &&
  “ (grid_cols <= 100) ” &&
  “ (1 <= capacity) ” &&
  “ (capacity <= 10) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < grid_rows) ” &&
  “ ((0 : Int) <= sum) ” &&
  “ (sum <= grid_cols) ” &&
  “ ((0 : Int) <= out) ” &&
  “ (out <= (i * grid_cols)) ” &&
  “ (((@Zlength (List Int)) (rows)) = grid_rows) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols)) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1))) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < grid_rows) ” &&
  “ ((0 : Int) <= sum) ” &&
  “ (sum <= (0 : Int)) ” &&
  “ ((0 : Int) <= out) ” &&
  “ (out <= (i * grid_cols)) ”
  &&  (intPtrArray2.missing_i grid grid_rows i row_ptr_2 rows)
  ** (((grid + (i * sizeof(PTR)))) # Ptr |-> (row_ptr_2))
  ** (intArray.full row_ptr_2 ((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (i) (rows) ((@List.nil Int))))

noncomputable def max_fill_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (row_ptr : Int) (j : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j < grid_cols)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= grid_cols)) (PreH4 : ((0 : Int) <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : ((0 : Int) <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < grid_rows)) (PreH12 : ((0 : Int) <= sum)) (PreH13 : (sum <= grid_cols)) (PreH14 : ((0 : Int) <= out)) (PreH15 : (out <= (i * grid_cols))) (PreH16 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH17 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH18 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH19 : (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < grid_rows)) (PreH22 : ((0 : Int) <= sum)) (PreH23 : (sum <= j)) (PreH24 : ((0 : Int) <= out)) (PreH25 : (out <= (i * grid_cols))) ,
  (intArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (i) (rows) ((@List.nil Int))))
  ** (intPtrArray2.missing_i grid grid_rows i row_ptr rows)
  ** (((grid + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  EX row_ptr_2 : Int,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= grid_cols) ” &&
  “ ((0 : Int) <= grid_rows) ” &&
  “ (grid_rows <= 100) ” &&
  “ ((0 : Int) <= grid_cols) ” &&
  “ (grid_cols <= 100) ” &&
  “ (1 <= capacity) ” &&
  “ (capacity <= 10) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < grid_rows) ” &&
  “ ((0 : Int) <= (sum + (Znth j ((@Znth (List Int)) (i) (rows) ((@List.nil Int))) (0 : Int)))) ” &&
  “ ((sum + (Znth j ((@Znth (List Int)) (i) (rows) ((@List.nil Int))) (0 : Int))) <= grid_cols) ” &&
  “ ((0 : Int) <= out) ” &&
  “ (out <= (i * grid_cols)) ” &&
  “ (((@Zlength (List Int)) (rows)) = grid_rows) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols)) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1))) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < grid_rows) ” &&
  “ ((0 : Int) <= (sum + (Znth j ((@Znth (List Int)) (i) (rows) ((@List.nil Int))) (0 : Int)))) ” &&
  “ ((sum + (Znth j ((@Znth (List Int)) (i) (rows) ((@List.nil Int))) (0 : Int))) <= (j + 1)) ” &&
  “ ((0 : Int) <= out) ” &&
  “ (out <= (i * grid_cols)) ”
  &&  (intPtrArray2.missing_i grid grid_rows i row_ptr_2 rows)
  ** (((grid + (i * sizeof(PTR)))) # Ptr |-> (row_ptr_2))
  ** (intArray.full row_ptr_2 ((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (i) (rows) ((@List.nil Int))))
) ∨
(
forall (rows : (List (List Int))) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (j : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j < grid_cols)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= grid_cols)) (PreH4 : ((0 : Int) <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : ((0 : Int) <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < grid_rows)) (PreH12 : ((0 : Int) <= sum)) (PreH13 : (sum <= grid_cols)) (PreH14 : ((0 : Int) <= out)) (PreH15 : (out <= (i * grid_cols))) (PreH16 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH17 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH18 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH19 : (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < grid_rows)) (PreH22 : ((0 : Int) <= sum)) (PreH23 : (sum <= j)) (PreH24 : ((0 : Int) <= out)) (PreH25 : (out <= (i * grid_cols))) ,
  TT && emp 
|--
  “ ((sum + (Znth j ((@Znth (List Int)) (i) (rows) ((@List.nil Int))) (0 : Int))) <= (j + 1)) ” &&
  “ ((0 : Int) <= (sum + (Znth j ((@Znth (List Int)) (i) (rows) ((@List.nil Int))) (0 : Int)))) ” &&
  “ ((sum + (Znth j ((@Znth (List Int)) (i) (rows) ((@List.nil Int))) (0 : Int))) <= grid_cols) ” &&
  “ ((0 : Int) <= (sum + (Znth j ((@Znth (List Int)) (i) (rows) ((@List.nil Int))) (0 : Int)))) ”
  &&  emp
)

noncomputable def max_fill_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (j : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j < grid_cols)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= grid_cols)) (PreH4 : ((0 : Int) <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : ((0 : Int) <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < grid_rows)) (PreH12 : ((0 : Int) <= sum)) (PreH13 : (sum <= grid_cols)) (PreH14 : ((0 : Int) <= out)) (PreH15 : (out <= (i * grid_cols))) (PreH16 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH17 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH18 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH19 : (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < grid_rows)) (PreH22 : ((0 : Int) <= sum)) (PreH23 : (sum <= j)) (PreH24 : ((0 : Int) <= out)) (PreH25 : (out <= (i * grid_cols))) ,
  ((sum + (Znth j ((@Znth (List Int)) (i) (rows) ((@List.nil Int))) (0 : Int))) <= (j + 1))

noncomputable def max_fill_entail_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (j : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j < grid_cols)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= grid_cols)) (PreH4 : ((0 : Int) <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : ((0 : Int) <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < grid_rows)) (PreH12 : ((0 : Int) <= sum)) (PreH13 : (sum <= grid_cols)) (PreH14 : ((0 : Int) <= out)) (PreH15 : (out <= (i * grid_cols))) (PreH16 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH17 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH18 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH19 : (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < grid_rows)) (PreH22 : ((0 : Int) <= sum)) (PreH23 : (sum <= j)) (PreH24 : ((0 : Int) <= out)) (PreH25 : (out <= (i * grid_cols))) ,
  ((0 : Int) <= (sum + (Znth j ((@Znth (List Int)) (i) (rows) ((@List.nil Int))) (0 : Int))))

noncomputable def max_fill_entail_wit_4_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (j : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j < grid_cols)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= grid_cols)) (PreH4 : ((0 : Int) <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : ((0 : Int) <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < grid_rows)) (PreH12 : ((0 : Int) <= sum)) (PreH13 : (sum <= grid_cols)) (PreH14 : ((0 : Int) <= out)) (PreH15 : (out <= (i * grid_cols))) (PreH16 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH17 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH18 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH19 : (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < grid_rows)) (PreH22 : ((0 : Int) <= sum)) (PreH23 : (sum <= j)) (PreH24 : ((0 : Int) <= out)) (PreH25 : (out <= (i * grid_cols))) ,
  ((sum + (Znth j ((@Znth (List Int)) (i) (rows) ((@List.nil Int))) (0 : Int))) <= grid_cols)

noncomputable def max_fill_entail_wit_4_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (j : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j < grid_cols)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= grid_cols)) (PreH4 : ((0 : Int) <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : ((0 : Int) <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < grid_rows)) (PreH12 : ((0 : Int) <= sum)) (PreH13 : (sum <= grid_cols)) (PreH14 : ((0 : Int) <= out)) (PreH15 : (out <= (i * grid_cols))) (PreH16 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH17 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH18 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH19 : (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < grid_rows)) (PreH22 : ((0 : Int) <= sum)) (PreH23 : (sum <= j)) (PreH24 : ((0 : Int) <= out)) (PreH25 : (out <= (i * grid_cols))) ,
  ((0 : Int) <= (sum + (Znth j ((@Znth (List Int)) (i) (rows) ((@List.nil Int))) (0 : Int))))

noncomputable def max_fill_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (row_ptr : Int) (j : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j >= grid_cols)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= grid_cols)) (PreH4 : ((0 : Int) <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : ((0 : Int) <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < grid_rows)) (PreH12 : ((0 : Int) <= sum)) (PreH13 : (sum <= grid_cols)) (PreH14 : ((0 : Int) <= out)) (PreH15 : (out <= (i * grid_cols))) (PreH16 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH17 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH18 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH19 : (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < grid_rows)) (PreH22 : ((0 : Int) <= sum)) (PreH23 : (sum <= j)) (PreH24 : ((0 : Int) <= out)) (PreH25 : (out <= (i * grid_cols))) ,
  (intPtrArray2.missing_i grid grid_rows i row_ptr rows)
  ** (((grid + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (i) (rows) ((@List.nil Int))))
|--
  “ ((0 : Int) <= grid_rows) ” &&
  “ (grid_rows <= 100) ” &&
  “ ((0 : Int) <= grid_cols) ” &&
  “ (grid_cols <= 100) ” &&
  “ (1 <= capacity) ” &&
  “ (capacity <= 10) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < grid_rows) ” &&
  “ ((0 : Int) <= sum) ” &&
  “ (sum <= grid_cols) ” &&
  “ ((0 : Int) <= out) ” &&
  “ (out <= (i * grid_cols)) ” &&
  “ (((@Zlength (List Int)) (rows)) = grid_rows) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols)) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1))) ”
  &&  (intPtrArray2.full grid grid_rows rows)
) ∨
(
forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (row_ptr : Int) (j : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j >= grid_cols)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= grid_cols)) (PreH4 : ((0 : Int) <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : ((0 : Int) <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < grid_rows)) (PreH12 : ((0 : Int) <= sum)) (PreH13 : (sum <= grid_cols)) (PreH14 : ((0 : Int) <= out)) (PreH15 : (out <= (i * grid_cols))) (PreH16 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH17 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH18 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH19 : (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < grid_rows)) (PreH22 : ((0 : Int) <= sum)) (PreH23 : (sum <= j)) (PreH24 : ((0 : Int) <= out)) (PreH25 : (out <= (i * grid_cols))) ,
  (intPtrArray2.missing_i grid grid_rows i row_ptr rows)
  ** (((grid + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (i) (rows) ((@List.nil Int))))
|--
  (intPtrArray2.full grid grid_rows rows)
)

noncomputable def max_fill_entail_wit_5_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (row_ptr : Int) (j : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j >= grid_cols)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= grid_cols)) (PreH4 : ((0 : Int) <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : ((0 : Int) <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < grid_rows)) (PreH12 : ((0 : Int) <= sum)) (PreH13 : (sum <= grid_cols)) (PreH14 : ((0 : Int) <= out)) (PreH15 : (out <= (i * grid_cols))) (PreH16 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH17 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH18 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH19 : (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < grid_rows)) (PreH22 : ((0 : Int) <= sum)) (PreH23 : (sum <= j)) (PreH24 : ((0 : Int) <= out)) (PreH25 : (out <= (i * grid_cols))) ,
  (intPtrArray2.missing_i grid grid_rows i row_ptr rows)
  ** (((grid + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (i) (rows) ((@List.nil Int))))
|--
  (intPtrArray2.full grid grid_rows rows)

noncomputable def max_fill_entail_wit_6_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (sum > (0 : Int))) (PreH2 : ((0 : Int) <= grid_rows)) (PreH3 : (grid_rows <= 100)) (PreH4 : ((0 : Int) <= grid_cols)) (PreH5 : (grid_cols <= 100)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 10)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < grid_rows)) (PreH10 : ((0 : Int) <= sum)) (PreH11 : (sum <= grid_cols)) (PreH12 : ((0 : Int) <= out)) (PreH13 : (out <= (i * grid_cols))) (PreH14 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH16 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) ,
  (intPtrArray2.full grid grid_rows rows)
|--
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= grid_rows) ” &&
  “ ((0 : Int) <= grid_rows) ” &&
  “ (grid_rows <= 100) ” &&
  “ ((0 : Int) <= grid_cols) ” &&
  “ (grid_cols <= 100) ” &&
  “ (1 <= capacity) ” &&
  “ (capacity <= 10) ” &&
  “ (((@Zlength (List Int)) (rows)) = grid_rows) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols)) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1))) ” &&
  “ ((0 : Int) <= (out + ((Z.quot (sum - 1) capacity) + 1))) ” &&
  “ ((out + ((Z.quot (sum - 1) capacity) + 1)) <= ((i + 1) * grid_cols)) ”
  &&  (intPtrArray2.full grid grid_rows rows)
) ∨
(
forall (rows : (List (List Int))) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (sum > (0 : Int))) (PreH2 : ((0 : Int) <= grid_rows)) (PreH3 : (grid_rows <= 100)) (PreH4 : ((0 : Int) <= grid_cols)) (PreH5 : (grid_cols <= 100)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 10)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < grid_rows)) (PreH10 : ((0 : Int) <= sum)) (PreH11 : (sum <= grid_cols)) (PreH12 : ((0 : Int) <= out)) (PreH13 : (out <= (i * grid_cols))) (PreH14 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH16 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) ,
  TT && emp 
|--
  “ ((out + ((Z.quot (sum - 1) capacity) + 1)) <= ((i + 1) * grid_cols)) ” &&
  “ ((0 : Int) <= (out + ((Z.quot (sum - 1) capacity) + 1))) ”
  &&  emp
)

noncomputable def max_fill_entail_wit_6_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (sum > (0 : Int))) (PreH2 : ((0 : Int) <= grid_rows)) (PreH3 : (grid_rows <= 100)) (PreH4 : ((0 : Int) <= grid_cols)) (PreH5 : (grid_cols <= 100)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 10)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < grid_rows)) (PreH10 : ((0 : Int) <= sum)) (PreH11 : (sum <= grid_cols)) (PreH12 : ((0 : Int) <= out)) (PreH13 : (out <= (i * grid_cols))) (PreH14 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH16 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) ,
  ((out + ((Z.quot (sum - 1) capacity) + 1)) <= ((i + 1) * grid_cols))

noncomputable def max_fill_entail_wit_6_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (sum > (0 : Int))) (PreH2 : ((0 : Int) <= grid_rows)) (PreH3 : (grid_rows <= 100)) (PreH4 : ((0 : Int) <= grid_cols)) (PreH5 : (grid_cols <= 100)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 10)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < grid_rows)) (PreH10 : ((0 : Int) <= sum)) (PreH11 : (sum <= grid_cols)) (PreH12 : ((0 : Int) <= out)) (PreH13 : (out <= (i * grid_cols))) (PreH14 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH16 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) ,
  ((0 : Int) <= (out + ((Z.quot (sum - 1) capacity) + 1)))

noncomputable def max_fill_entail_wit_6_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (sum <= (0 : Int))) (PreH2 : ((0 : Int) <= grid_rows)) (PreH3 : (grid_rows <= 100)) (PreH4 : ((0 : Int) <= grid_cols)) (PreH5 : (grid_cols <= 100)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 10)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < grid_rows)) (PreH10 : ((0 : Int) <= sum)) (PreH11 : (sum <= grid_cols)) (PreH12 : ((0 : Int) <= out)) (PreH13 : (out <= (i * grid_cols))) (PreH14 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH16 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) ,
  (intPtrArray2.full grid grid_rows rows)
|--
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= grid_rows) ” &&
  “ ((0 : Int) <= grid_rows) ” &&
  “ (grid_rows <= 100) ” &&
  “ ((0 : Int) <= grid_cols) ” &&
  “ (grid_cols <= 100) ” &&
  “ (1 <= capacity) ” &&
  “ (capacity <= 10) ” &&
  “ (((@Zlength (List Int)) (rows)) = grid_rows) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols)) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1))) ” &&
  “ ((0 : Int) <= out) ” &&
  “ (out <= ((i + 1) * grid_cols)) ”
  &&  (intPtrArray2.full grid grid_rows rows)
) ∨
(
forall (rows : (List (List Int))) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (sum <= (0 : Int))) (PreH2 : ((0 : Int) <= grid_rows)) (PreH3 : (grid_rows <= 100)) (PreH4 : ((0 : Int) <= grid_cols)) (PreH5 : (grid_cols <= 100)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 10)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < grid_rows)) (PreH10 : ((0 : Int) <= sum)) (PreH11 : (sum <= grid_cols)) (PreH12 : ((0 : Int) <= out)) (PreH13 : (out <= (i * grid_cols))) (PreH14 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH16 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) ,
  TT && emp 
|--
  “ (out <= ((i + 1) * grid_cols)) ”
  &&  emp
)

noncomputable def max_fill_entail_wit_6_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (sum <= (0 : Int))) (PreH2 : ((0 : Int) <= grid_rows)) (PreH3 : (grid_rows <= 100)) (PreH4 : ((0 : Int) <= grid_cols)) (PreH5 : (grid_cols <= 100)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 10)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < grid_rows)) (PreH10 : ((0 : Int) <= sum)) (PreH11 : (sum <= grid_cols)) (PreH12 : ((0 : Int) <= out)) (PreH13 : (out <= (i * grid_cols))) (PreH14 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH16 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) ,
  (out <= ((i + 1) * grid_cols))

noncomputable def max_fill_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (i : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i >= grid_rows)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= grid_rows)) (PreH4 : ((0 : Int) <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : ((0 : Int) <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH12 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH13 : ((0 : Int) <= out)) (PreH14 : (out <= (i * grid_cols))) ,
  (intPtrArray2.full grid grid_rows rows)
|--
  (intPtrArray2.full grid grid_rows rows)

noncomputable def max_fill_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (row_ptr : Int) (j : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j < grid_cols)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= grid_cols)) (PreH4 : ((0 : Int) <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : ((0 : Int) <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < grid_rows)) (PreH12 : ((0 : Int) <= sum)) (PreH13 : (sum <= grid_cols)) (PreH14 : ((0 : Int) <= out)) (PreH15 : (out <= (i * grid_cols))) (PreH16 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH17 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH18 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH19 : (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < grid_rows)) (PreH22 : ((0 : Int) <= sum)) (PreH23 : (sum <= j)) (PreH24 : ((0 : Int) <= out)) (PreH25 : (out <= (i * grid_cols))) ,
  (intPtrArray2.missing_i grid grid_rows i row_ptr rows)
  ** (((grid + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (i) (rows) ((@List.nil Int))))
|--
  “ (j < grid_cols) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= grid_cols) ” &&
  “ ((0 : Int) <= grid_rows) ” &&
  “ (grid_rows <= 100) ” &&
  “ ((0 : Int) <= grid_cols) ” &&
  “ (grid_cols <= 100) ” &&
  “ (1 <= capacity) ” &&
  “ (capacity <= 10) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < grid_rows) ” &&
  “ ((0 : Int) <= sum) ” &&
  “ (sum <= grid_cols) ” &&
  “ ((0 : Int) <= out) ” &&
  “ (out <= (i * grid_cols)) ” &&
  “ (((@Zlength (List Int)) (rows)) = grid_rows) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols)) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1))) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < grid_rows) ” &&
  “ ((0 : Int) <= sum) ” &&
  “ (sum <= j) ” &&
  “ ((0 : Int) <= out) ” &&
  “ (out <= (i * grid_cols)) ”
  &&  (((row_ptr + (j * sizeof(INT)))) # Int |-> ((Znth j ((@Znth (List Int)) (i) (rows) ((@List.nil Int))) (0 : Int))))
  ** (intArray.missing_i row_ptr j (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (i) (rows) ((@List.nil Int))))
  ** (intPtrArray2.missing_i grid grid_rows i row_ptr rows)
  ** (((grid + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_max_fill_safety_wit_1 : max_fill_safety_wit_1 (programVariables := programVariables)
  proof_of_max_fill_safety_wit_2 : max_fill_safety_wit_2 (programVariables := programVariables)
  proof_of_max_fill_safety_wit_3 : max_fill_safety_wit_3 (programVariables := programVariables)
  proof_of_max_fill_safety_wit_4 : max_fill_safety_wit_4 (programVariables := programVariables)
  proof_of_max_fill_safety_wit_5 : max_fill_safety_wit_5 (programVariables := programVariables)
  proof_of_max_fill_safety_wit_6 : max_fill_safety_wit_6 (programVariables := programVariables)
  proof_of_max_fill_safety_wit_8 : max_fill_safety_wit_8 (programVariables := programVariables)
  proof_of_max_fill_safety_wit_11 : max_fill_safety_wit_11 (programVariables := programVariables)
  proof_of_max_fill_safety_wit_12 : max_fill_safety_wit_12 (programVariables := programVariables)
  proof_of_max_fill_safety_wit_13 : max_fill_safety_wit_13 (programVariables := programVariables)
  proof_of_max_fill_safety_wit_14 : max_fill_safety_wit_14 (programVariables := programVariables)
  proof_of_max_fill_safety_wit_15 : max_fill_safety_wit_15 (programVariables := programVariables)
  proof_of_max_fill_safety_wit_16 : max_fill_safety_wit_16 (programVariables := programVariables)
  proof_of_max_fill_safety_wit_17 : max_fill_safety_wit_17 (programVariables := programVariables)
  proof_of_max_fill_safety_wit_18 : max_fill_safety_wit_18 (programVariables := programVariables)
  proof_of_max_fill_entail_wit_1 : max_fill_entail_wit_1 (programVariables := programVariables)
  proof_of_max_fill_entail_wit_3 : max_fill_entail_wit_3 (programVariables := programVariables)
  proof_of_max_fill_return_wit_1 : max_fill_return_wit_1 (programVariables := programVariables)
  proof_of_max_fill_partial_solve_wit_1 : max_fill_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_max_fill_safety_wit_7 : max_fill_safety_wit_7 (programVariables := programVariables)
  proof_of_max_fill_safety_wit_9 : max_fill_safety_wit_9 (programVariables := programVariables)
  proof_of_max_fill_safety_wit_10 : max_fill_safety_wit_10 (programVariables := programVariables)
  proof_of_max_fill_entail_wit_2 : max_fill_entail_wit_2 (programVariables := programVariables)
  proof_of_max_fill_entail_wit_4 : max_fill_entail_wit_4 (programVariables := programVariables)
  proof_of_max_fill_entail_wit_5 : max_fill_entail_wit_5 (programVariables := programVariables)
  proof_of_max_fill_entail_wit_6_1 : max_fill_entail_wit_6_1 (programVariables := programVariables)
  proof_of_max_fill_entail_wit_6_2 : max_fill_entail_wit_6_2 (programVariables := programVariables)

end SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_goal
