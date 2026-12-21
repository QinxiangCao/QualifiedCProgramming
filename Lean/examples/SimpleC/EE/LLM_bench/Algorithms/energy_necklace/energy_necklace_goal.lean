import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program
import SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program_spec
import SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program
open SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance energy_necklace_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def energyNecklace_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) ,
forall (PreH1 : (4 <= n)) (PreH2 : (n <= 100)) (PreH3 : (((@Zlength Int) (beads_l)) = n)) (PreH4 : (((@Zlength Int) (beads_l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH7 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  ((( &( "total" ) )) # Int |->_)
  ** (intArray.undef_full ( &( "dp" ) ) 40000)
  ** (intArray.undef_full ( &( "vals" ) ) 200)
  ** ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full beads n beads_l)
|--
  “ ((2 * n) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * n)) ”

noncomputable def energyNecklace_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) ,
forall (PreH1 : (4 <= n)) (PreH2 : (n <= 100)) (PreH3 : (((@Zlength Int) (beads_l)) = n)) (PreH4 : (((@Zlength Int) (beads_l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH7 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  ((( &( "total" ) )) # Int |->_)
  ** (intArray.undef_full ( &( "dp" ) ) 40000)
  ** (intArray.undef_full ( &( "vals" ) ) 200)
  ** ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full beads n beads_l)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def energyNecklace_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) ,
forall (PreH1 : (4 <= n)) (PreH2 : (n <= 100)) (PreH3 : (((@Zlength Int) (beads_l)) = n)) (PreH4 : (((@Zlength Int) (beads_l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH7 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "width" ) )) # Int |-> ((2 * n)))
  ** ((( &( "total" ) )) # Int |-> ((2 * n)))
  ** (intArray.undef_full ( &( "dp" ) ) 40000)
  ** (intArray.undef_full ( &( "vals" ) ) 200)
  ** ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full beads n beads_l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def energyNecklace_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (total : Int) (width : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Int) (beads_l)) = n)) (PreH9 : (((@Zlength Int) (vals_l)) = i)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) ((0 : Int)) (i) (vals_l)) ((@sublist Int) ((0 : Int)) (i) (beads_l)))) (PreH13 : (((@Zlength Int) (beads_l)) = n)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH16 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.seg ( &( "vals" ) ) (0 : Int) (i + 1) (vals_l ++ ((Znth i beads_l (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "vals" ) ) (i + 1) total)
  ** (intArray.full beads n beads_l)
  ** ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_full ( &( "dp" ) ) (total * width))
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def energyNecklace_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (total : Int) (width : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Int) (beads_l)) = n)) (PreH9 : (((@Zlength Int) (vals_l)) = i)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) ((0 : Int)) (i) (vals_l)) ((@sublist Int) ((0 : Int)) (i) (beads_l)))) (PreH13 : (((@Zlength Int) (beads_l)) = n)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH16 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.seg ( &( "vals" ) ) (0 : Int) (i + 1) (vals_l ++ ((Znth i beads_l (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "vals" ) ) (i + 1) total)
  ** (intArray.full beads n beads_l)
  ** ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_full ( &( "dp" ) ) (total * width))
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def energyNecklace_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (total : Int) (width : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Int) (beads_l)) = n)) (PreH9 : (((@Zlength Int) (vals_l)) = i)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) ((0 : Int)) (i) (vals_l)) ((@sublist Int) ((0 : Int)) (i) (beads_l)))) (PreH13 : (((@Zlength Int) (beads_l)) = n)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH16 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** (intArray.full beads n beads_l)
  ** (intArray.seg ( &( "vals" ) ) (0 : Int) i vals_l)
  ** (intArray.undef_seg ( &( "vals" ) ) i total)
  ** (intArray.undef_full ( &( "dp" ) ) (total * width))
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def energyNecklace_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (total : Int) (width : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Int) (beads_l)) = n)) (PreH9 : (((@Zlength Int) (vals_l)) = (n + i))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) ((0 : Int)) (n) (vals_l)) ((@sublist Int) ((0 : Int)) (n) (beads_l)))) (PreH13 : ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) (n) ((n + i)) (vals_l)) ((@sublist Int) ((0 : Int)) (i) (beads_l)))) (PreH14 : (((@Zlength Int) (beads_l)) = n)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH17 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full beads n beads_l)
  ** (intArray.seg ( &( "vals" ) ) (0 : Int) (n + i) vals_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (n + i) total)
  ** (intArray.undef_full ( &( "dp" ) ) (total * width))
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ ((n + i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n + i)) ”

noncomputable def energyNecklace_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (total : Int) (width : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Int) (beads_l)) = n)) (PreH9 : (((@Zlength Int) (vals_l)) = (n + i))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) ((0 : Int)) (n) (vals_l)) ((@sublist Int) ((0 : Int)) (n) (beads_l)))) (PreH13 : ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) (n) ((n + i)) (vals_l)) ((@sublist Int) ((0 : Int)) (i) (beads_l)))) (PreH14 : (((@Zlength Int) (beads_l)) = n)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH17 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.seg ( &( "vals" ) ) (0 : Int) ((n + i) + 1) (vals_l ++ ((Znth i beads_l (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "vals" ) ) ((n + i) + 1) total)
  ** (intArray.full beads n beads_l)
  ** ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_full ( &( "dp" ) ) (total * width))
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def energyNecklace_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (total : Int) (width : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Int) (beads_l)) = n)) (PreH9 : (((@Zlength Int) (vals_l)) = (n + i))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) ((0 : Int)) (n) (vals_l)) ((@sublist Int) ((0 : Int)) (n) (beads_l)))) (PreH13 : ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) (n) ((n + i)) (vals_l)) ((@sublist Int) ((0 : Int)) (i) (beads_l)))) (PreH14 : (((@Zlength Int) (beads_l)) = n)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH17 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.seg ( &( "vals" ) ) (0 : Int) ((n + i) + 1) (vals_l ++ ((Znth i beads_l (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "vals" ) ) ((n + i) + 1) total)
  ** (intArray.full beads n beads_l)
  ** ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_full ( &( "dp" ) ) (total * width))
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def energyNecklace_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (total : Int) (width : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Int) (beads_l)) = n)) (PreH9 : (((@Zlength Int) (vals_l)) = (n + i))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) ((0 : Int)) (n) (vals_l)) ((@sublist Int) ((0 : Int)) (n) (beads_l)))) (PreH13 : ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) (n) ((n + i)) (vals_l)) ((@sublist Int) ((0 : Int)) (i) (beads_l)))) (PreH14 : (((@Zlength Int) (beads_l)) = n)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH17 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** (intArray.full beads n beads_l)
  ** (intArray.seg ( &( "vals" ) ) (0 : Int) (n + i) vals_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (n + i) total)
  ** (intArray.undef_full ( &( "dp" ) ) (total * width))
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def energyNecklace_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (i : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (((@Zlength Int) (beads_l)) = n)) (PreH8 : (((@Zlength Int) (dp_l)) = i)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (total * width))) (PreH11 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH12 : (EnergyValsDuplicated beads_l vals_l n)) (PreH13 : (((@Zlength Int) (beads_l)) = n)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH16 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) i dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) i (total * width))
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ ((total * width) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (total * width)) ”

noncomputable def energyNecklace_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (i : Int) ,
forall (PreH1 : (i < (total * width))) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Int) (beads_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = i)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= (total * width))) (PreH12 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH13 : (EnergyValsDuplicated beads_l vals_l n)) (PreH14 : (((@Zlength Int) (beads_l)) = n)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH17 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) i dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) i (total * width))
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def energyNecklace_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (i : Int) ,
forall (PreH1 : (i < (total * width))) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Int) (beads_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = i)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= (total * width))) (PreH12 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH13 : (EnergyValsDuplicated beads_l vals_l n)) (PreH14 : (((@Zlength Int) (beads_l)) = n)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH17 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) (dp_l ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) (total * width))
  ** ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def energyNecklace_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (i : Int) ,
forall (PreH1 : (i < (total * width))) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Int) (beads_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = i)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= (total * width))) (PreH12 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH13 : (EnergyValsDuplicated beads_l vals_l n)) (PreH14 : (((@Zlength Int) (beads_l)) = n)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH17 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) (dp_l ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) (total * width))
  ** ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def energyNecklace_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (i : Int) ,
forall (PreH1 : (i >= (total * width))) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Int) (beads_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = i)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= (total * width))) (PreH12 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH13 : (EnergyValsDuplicated beads_l vals_l n)) (PreH14 : (((@Zlength Int) (beads_l)) = n)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH17 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  ((( &( "len" ) )) # Int |->_)
  ** ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) i dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) i (total * width))
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def energyNecklace_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) ,
forall (PreH1 : (len <= n)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= (n + 1))) (PreH10 : (((@Zlength Int) (beads_l)) = n)) (PreH11 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH12 : (EnergyValsDuplicated beads_l vals_l n)) (PreH13 : ((0 : Int) <= total)) (PreH14 : (width = total)) (PreH15 : (((@Zlength Int) (vals_l)) = total)) (PreH16 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH17 : (1 <= len)) (PreH18 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH19 : (((@Zlength Int) (beads_l)) = n)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH22 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  ((( &( "left" ) )) # Int |->_)
  ** ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def energyNecklace_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left <= (total - len))) (PreH11 : (((@Zlength Int) (beads_l)) = n)) (PreH12 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH13 : (EnergyValsDuplicated beads_l vals_l n)) (PreH14 : ((0 : Int) <= total)) (PreH15 : (width = total)) (PreH16 : (((@Zlength Int) (vals_l)) = total)) (PreH17 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH18 : (1 <= len)) (PreH19 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH20 : (2 <= len)) (PreH21 : ((0 : Int) <= left)) (PreH22 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH23 : (((@Zlength Int) (beads_l)) = n)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH26 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ ((total - len) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (total - len)) ”

noncomputable def energyNecklace_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) ,
forall (PreH1 : (left < (total - len))) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= (total - len))) (PreH12 : (((@Zlength Int) (beads_l)) = n)) (PreH13 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH14 : (EnergyValsDuplicated beads_l vals_l n)) (PreH15 : ((0 : Int) <= total)) (PreH16 : (width = total)) (PreH17 : (((@Zlength Int) (vals_l)) = total)) (PreH18 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH19 : (1 <= len)) (PreH20 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH21 : (2 <= len)) (PreH22 : ((0 : Int) <= left)) (PreH23 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH24 : (((@Zlength Int) (beads_l)) = n)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH27 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  ((( &( "right" ) )) # Int |->_)
  ** ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ (((left + len) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((left + len) - 1)) ”

noncomputable def energyNecklace_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) ,
forall (PreH1 : (left < (total - len))) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= (total - len))) (PreH12 : (((@Zlength Int) (beads_l)) = n)) (PreH13 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH14 : (EnergyValsDuplicated beads_l vals_l n)) (PreH15 : ((0 : Int) <= total)) (PreH16 : (width = total)) (PreH17 : (((@Zlength Int) (vals_l)) = total)) (PreH18 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH19 : (1 <= len)) (PreH20 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH21 : (2 <= len)) (PreH22 : ((0 : Int) <= left)) (PreH23 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH24 : (((@Zlength Int) (beads_l)) = n)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH27 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  ((( &( "right" ) )) # Int |->_)
  ** ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ ((left + len) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (left + len)) ”

noncomputable def energyNecklace_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) ,
forall (PreH1 : (left < (total - len))) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= (total - len))) (PreH12 : (((@Zlength Int) (beads_l)) = n)) (PreH13 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH14 : (EnergyValsDuplicated beads_l vals_l n)) (PreH15 : ((0 : Int) <= total)) (PreH16 : (width = total)) (PreH17 : (((@Zlength Int) (vals_l)) = total)) (PreH18 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH19 : (1 <= len)) (PreH20 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH21 : (2 <= len)) (PreH22 : ((0 : Int) <= left)) (PreH23 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH24 : (((@Zlength Int) (beads_l)) = n)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH27 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  ((( &( "right" ) )) # Int |->_)
  ** ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def energyNecklace_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) ,
forall (PreH1 : (left < (total - len))) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= (total - len))) (PreH12 : (((@Zlength Int) (beads_l)) = n)) (PreH13 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH14 : (EnergyValsDuplicated beads_l vals_l n)) (PreH15 : ((0 : Int) <= total)) (PreH16 : (width = total)) (PreH17 : (((@Zlength Int) (vals_l)) = total)) (PreH18 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH19 : (1 <= len)) (PreH20 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH21 : (2 <= len)) (PreH22 : ((0 : Int) <= left)) (PreH23 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH24 : (((@Zlength Int) (beads_l)) = n)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH27 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  ((( &( "best" ) )) # Int |->_)
  ** ((( &( "right" ) )) # Int |-> (((left + len) - 1)))
  ** ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def energyNecklace_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left < (total - len))) (PreH11 : (right = ((left + len) - 1))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : ((0 : Int) <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1) < total)) (PreH17 : ((0 : Int) <= ((left * width) + split))) (PreH18 : (((left * width) + split) < (total * width))) (PreH19 : ((0 : Int) <= (((split + 1) * width) + right))) (PreH20 : ((((split + 1) * width) + right) < (total * width))) (PreH21 : ((0 : Int) <= left)) (PreH22 : (left < total)) (PreH23 : ((0 : Int) <= (split + 1))) (PreH24 : ((split + 1) < total)) (PreH25 : ((0 : Int) <= (right + 1))) (PreH26 : ((right + 1) < total)) (PreH27 : (((@Zlength Int) (beads_l)) = n)) (PreH28 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n)) (PreH30 : ((0 : Int) <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Int) (vals_l)) = total)) (PreH33 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH36 : (2 <= len)) (PreH37 : ((0 : Int) <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH39 : ((left + len) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len) - 1))) (PreH42 : ((0 : Int) <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best)) (PreH45 : (((@Zlength Int) (beads_l)) = n)) (PreH46 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH47 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH48 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  ((( &( "left_value" ) )) # Int |->_)
  ** ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ (((left * width) + split) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((left * width) + split)) ”

noncomputable def energyNecklace_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left < (total - len))) (PreH11 : (right = ((left + len) - 1))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : ((0 : Int) <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1) < total)) (PreH17 : ((0 : Int) <= ((left * width) + split))) (PreH18 : (((left * width) + split) < (total * width))) (PreH19 : ((0 : Int) <= (((split + 1) * width) + right))) (PreH20 : ((((split + 1) * width) + right) < (total * width))) (PreH21 : ((0 : Int) <= left)) (PreH22 : (left < total)) (PreH23 : ((0 : Int) <= (split + 1))) (PreH24 : ((split + 1) < total)) (PreH25 : ((0 : Int) <= (right + 1))) (PreH26 : ((right + 1) < total)) (PreH27 : (((@Zlength Int) (beads_l)) = n)) (PreH28 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n)) (PreH30 : ((0 : Int) <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Int) (vals_l)) = total)) (PreH33 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH36 : (2 <= len)) (PreH37 : ((0 : Int) <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH39 : ((left + len) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len) - 1))) (PreH42 : ((0 : Int) <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best)) (PreH45 : (((@Zlength Int) (beads_l)) = n)) (PreH46 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH47 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH48 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  ((( &( "left_value" ) )) # Int |->_)
  ** ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ ((left * width) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (left * width)) ”

noncomputable def energyNecklace_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left < (total - len))) (PreH11 : (right = ((left + len) - 1))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : ((0 : Int) <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1) < total)) (PreH17 : ((0 : Int) <= ((left * width) + split))) (PreH18 : (((left * width) + split) < (total * width))) (PreH19 : ((0 : Int) <= (((split + 1) * width) + right))) (PreH20 : ((((split + 1) * width) + right) < (total * width))) (PreH21 : ((0 : Int) <= left)) (PreH22 : (left < total)) (PreH23 : ((0 : Int) <= (split + 1))) (PreH24 : ((split + 1) < total)) (PreH25 : ((0 : Int) <= (right + 1))) (PreH26 : ((right + 1) < total)) (PreH27 : (((@Zlength Int) (beads_l)) = n)) (PreH28 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n)) (PreH30 : ((0 : Int) <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Int) (vals_l)) = total)) (PreH33 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH36 : (2 <= len)) (PreH37 : ((0 : Int) <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH39 : ((left + len) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len) - 1))) (PreH42 : ((0 : Int) <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best)) (PreH45 : (((@Zlength Int) (beads_l)) = n)) (PreH46 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH47 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH48 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  ((( &( "right_value" ) )) # Int |->_)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** ((( &( "left_value" ) )) # Int |-> ((Znth ((left * width) + split) dp_l (0 : Int))))
  ** ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ ((((split + 1) * width) + right) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((split + 1) * width) + right)) ”

noncomputable def energyNecklace_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left < (total - len))) (PreH11 : (right = ((left + len) - 1))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : ((0 : Int) <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1) < total)) (PreH17 : ((0 : Int) <= ((left * width) + split))) (PreH18 : (((left * width) + split) < (total * width))) (PreH19 : ((0 : Int) <= (((split + 1) * width) + right))) (PreH20 : ((((split + 1) * width) + right) < (total * width))) (PreH21 : ((0 : Int) <= left)) (PreH22 : (left < total)) (PreH23 : ((0 : Int) <= (split + 1))) (PreH24 : ((split + 1) < total)) (PreH25 : ((0 : Int) <= (right + 1))) (PreH26 : ((right + 1) < total)) (PreH27 : (((@Zlength Int) (beads_l)) = n)) (PreH28 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n)) (PreH30 : ((0 : Int) <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Int) (vals_l)) = total)) (PreH33 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH36 : (2 <= len)) (PreH37 : ((0 : Int) <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH39 : ((left + len) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len) - 1))) (PreH42 : ((0 : Int) <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best)) (PreH45 : (((@Zlength Int) (beads_l)) = n)) (PreH46 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH47 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH48 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  ((( &( "right_value" ) )) # Int |->_)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** ((( &( "left_value" ) )) # Int |-> ((Znth ((left * width) + split) dp_l (0 : Int))))
  ** ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ (((split + 1) * width) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((split + 1) * width)) ”

noncomputable def energyNecklace_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left < (total - len))) (PreH11 : (right = ((left + len) - 1))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : ((0 : Int) <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1) < total)) (PreH17 : ((0 : Int) <= ((left * width) + split))) (PreH18 : (((left * width) + split) < (total * width))) (PreH19 : ((0 : Int) <= (((split + 1) * width) + right))) (PreH20 : ((((split + 1) * width) + right) < (total * width))) (PreH21 : ((0 : Int) <= left)) (PreH22 : (left < total)) (PreH23 : ((0 : Int) <= (split + 1))) (PreH24 : ((split + 1) < total)) (PreH25 : ((0 : Int) <= (right + 1))) (PreH26 : ((right + 1) < total)) (PreH27 : (((@Zlength Int) (beads_l)) = n)) (PreH28 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n)) (PreH30 : ((0 : Int) <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Int) (vals_l)) = total)) (PreH33 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH36 : (2 <= len)) (PreH37 : ((0 : Int) <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH39 : ((left + len) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len) - 1))) (PreH42 : ((0 : Int) <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best)) (PreH45 : (((@Zlength Int) (beads_l)) = n)) (PreH46 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH47 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH48 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  ((( &( "right_value" ) )) # Int |->_)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** ((( &( "left_value" ) )) # Int |-> ((Znth ((left * width) + split) dp_l (0 : Int))))
  ** ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ ((split + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (split + 1)) ”

noncomputable def energyNecklace_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left < (total - len))) (PreH11 : (right = ((left + len) - 1))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : ((0 : Int) <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1) < total)) (PreH17 : ((0 : Int) <= ((left * width) + split))) (PreH18 : (((left * width) + split) < (total * width))) (PreH19 : ((0 : Int) <= (((split + 1) * width) + right))) (PreH20 : ((((split + 1) * width) + right) < (total * width))) (PreH21 : ((0 : Int) <= left)) (PreH22 : (left < total)) (PreH23 : ((0 : Int) <= (split + 1))) (PreH24 : ((split + 1) < total)) (PreH25 : ((0 : Int) <= (right + 1))) (PreH26 : ((right + 1) < total)) (PreH27 : (((@Zlength Int) (beads_l)) = n)) (PreH28 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n)) (PreH30 : ((0 : Int) <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Int) (vals_l)) = total)) (PreH33 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH36 : (2 <= len)) (PreH37 : ((0 : Int) <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH39 : ((left + len) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len) - 1))) (PreH42 : ((0 : Int) <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best)) (PreH45 : (((@Zlength Int) (beads_l)) = n)) (PreH46 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH47 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH48 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  ((( &( "right_value" ) )) # Int |->_)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** ((( &( "left_value" ) )) # Int |-> ((Znth ((left * width) + split) dp_l (0 : Int))))
  ** ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def energyNecklace_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left < (total - len))) (PreH11 : (right = ((left + len) - 1))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : ((0 : Int) <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1) < total)) (PreH17 : ((0 : Int) <= ((left * width) + split))) (PreH18 : (((left * width) + split) < (total * width))) (PreH19 : ((0 : Int) <= (((split + 1) * width) + right))) (PreH20 : ((((split + 1) * width) + right) < (total * width))) (PreH21 : ((0 : Int) <= left)) (PreH22 : (left < total)) (PreH23 : ((0 : Int) <= (split + 1))) (PreH24 : ((split + 1) < total)) (PreH25 : ((0 : Int) <= (right + 1))) (PreH26 : ((right + 1) < total)) (PreH27 : (((@Zlength Int) (beads_l)) = n)) (PreH28 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n)) (PreH30 : ((0 : Int) <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Int) (vals_l)) = total)) (PreH33 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH36 : (2 <= len)) (PreH37 : ((0 : Int) <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH39 : ((left + len) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len) - 1))) (PreH42 : ((0 : Int) <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best)) (PreH45 : (((@Zlength Int) (beads_l)) = n)) (PreH46 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH47 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH48 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.full ( &( "vals" ) ) total vals_l)
  ** ((( &( "gain" ) )) # Int |->_)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** ((( &( "right_value" ) )) # Int |-> ((Znth (((split + 1) * width) + right) dp_l (0 : Int))))
  ** ((( &( "left_value" ) )) # Int |-> ((Znth ((left * width) + split) dp_l (0 : Int))))
  ** ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full beads n beads_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ ((((Znth left vals_l (0 : Int)) * (Znth (split + 1) vals_l (0 : Int))) * (Znth (right + 1) vals_l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((Znth left vals_l (0 : Int)) * (Znth (split + 1) vals_l (0 : Int))) * (Znth (right + 1) vals_l (0 : Int)))) ”
) ∨
(
forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left < (total - len))) (PreH11 : (right = ((left + len) - 1))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : ((0 : Int) <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1) < total)) (PreH17 : ((0 : Int) <= ((left * width) + split))) (PreH18 : (((left * width) + split) < (total * width))) (PreH19 : ((0 : Int) <= (((split + 1) * width) + right))) (PreH20 : ((((split + 1) * width) + right) < (total * width))) (PreH21 : ((0 : Int) <= left)) (PreH22 : (left < total)) (PreH23 : ((0 : Int) <= (split + 1))) (PreH24 : ((split + 1) < total)) (PreH25 : ((0 : Int) <= (right + 1))) (PreH26 : ((right + 1) < total)) (PreH27 : (((@Zlength Int) (beads_l)) = n)) (PreH28 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n)) (PreH30 : ((0 : Int) <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Int) (vals_l)) = total)) (PreH33 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH36 : (2 <= len)) (PreH37 : ((0 : Int) <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH39 : ((left + len) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len) - 1))) (PreH42 : ((0 : Int) <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best)) (PreH45 : (((@Zlength Int) (beads_l)) = n)) (PreH46 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH47 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH48 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.full ( &( "vals" ) ) total vals_l)
  ** ((( &( "gain" ) )) # Int |->_)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** ((( &( "right_value" ) )) # Int |-> ((Znth (((split + 1) * width) + right) dp_l (0 : Int))))
  ** ((( &( "left_value" ) )) # Int |-> ((Znth ((left * width) + split) dp_l (0 : Int))))
  ** ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full beads n beads_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ ((((Znth left vals_l (0 : Int)) * (Znth (split + 1) vals_l (0 : Int))) * (Znth (right + 1) vals_l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((Znth left vals_l (0 : Int)) * (Znth (split + 1) vals_l (0 : Int))) * (Znth (right + 1) vals_l (0 : Int)))) ”
)

noncomputable def energyNecklace_safety_wit_28_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left < (total - len))) (PreH11 : (right = ((left + len) - 1))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : ((0 : Int) <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1) < total)) (PreH17 : ((0 : Int) <= ((left * width) + split))) (PreH18 : (((left * width) + split) < (total * width))) (PreH19 : ((0 : Int) <= (((split + 1) * width) + right))) (PreH20 : ((((split + 1) * width) + right) < (total * width))) (PreH21 : ((0 : Int) <= left)) (PreH22 : (left < total)) (PreH23 : ((0 : Int) <= (split + 1))) (PreH24 : ((split + 1) < total)) (PreH25 : ((0 : Int) <= (right + 1))) (PreH26 : ((right + 1) < total)) (PreH27 : (((@Zlength Int) (beads_l)) = n)) (PreH28 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n)) (PreH30 : ((0 : Int) <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Int) (vals_l)) = total)) (PreH33 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH36 : (2 <= len)) (PreH37 : ((0 : Int) <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH39 : ((left + len) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len) - 1))) (PreH42 : ((0 : Int) <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best)) (PreH45 : (((@Zlength Int) (beads_l)) = n)) (PreH46 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH47 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH48 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.full ( &( "vals" ) ) total vals_l)
  ** ((( &( "gain" ) )) # Int |->_)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** ((( &( "right_value" ) )) # Int |-> ((Znth (((split + 1) * width) + right) dp_l (0 : Int))))
  ** ((( &( "left_value" ) )) # Int |-> ((Znth ((left * width) + split) dp_l (0 : Int))))
  ** ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full beads n beads_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ ((((Znth left vals_l (0 : Int)) * (Znth (split + 1) vals_l (0 : Int))) * (Znth (right + 1) vals_l (0 : Int))) <= INT_MAX) ”

noncomputable def energyNecklace_safety_wit_28_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left < (total - len))) (PreH11 : (right = ((left + len) - 1))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : ((0 : Int) <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1) < total)) (PreH17 : ((0 : Int) <= ((left * width) + split))) (PreH18 : (((left * width) + split) < (total * width))) (PreH19 : ((0 : Int) <= (((split + 1) * width) + right))) (PreH20 : ((((split + 1) * width) + right) < (total * width))) (PreH21 : ((0 : Int) <= left)) (PreH22 : (left < total)) (PreH23 : ((0 : Int) <= (split + 1))) (PreH24 : ((split + 1) < total)) (PreH25 : ((0 : Int) <= (right + 1))) (PreH26 : ((right + 1) < total)) (PreH27 : (((@Zlength Int) (beads_l)) = n)) (PreH28 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n)) (PreH30 : ((0 : Int) <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Int) (vals_l)) = total)) (PreH33 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH36 : (2 <= len)) (PreH37 : ((0 : Int) <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH39 : ((left + len) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len) - 1))) (PreH42 : ((0 : Int) <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best)) (PreH45 : (((@Zlength Int) (beads_l)) = n)) (PreH46 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH47 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH48 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.full ( &( "vals" ) ) total vals_l)
  ** ((( &( "gain" ) )) # Int |->_)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** ((( &( "right_value" ) )) # Int |-> ((Znth (((split + 1) * width) + right) dp_l (0 : Int))))
  ** ((( &( "left_value" ) )) # Int |-> ((Znth ((left * width) + split) dp_l (0 : Int))))
  ** ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full beads n beads_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ ((INT_MIN) <= (((Znth left vals_l (0 : Int)) * (Znth (split + 1) vals_l (0 : Int))) * (Znth (right + 1) vals_l (0 : Int)))) ”

noncomputable def energyNecklace_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left < (total - len))) (PreH11 : (right = ((left + len) - 1))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : ((0 : Int) <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1) < total)) (PreH17 : ((0 : Int) <= ((left * width) + split))) (PreH18 : (((left * width) + split) < (total * width))) (PreH19 : ((0 : Int) <= (((split + 1) * width) + right))) (PreH20 : ((((split + 1) * width) + right) < (total * width))) (PreH21 : ((0 : Int) <= left)) (PreH22 : (left < total)) (PreH23 : ((0 : Int) <= (split + 1))) (PreH24 : ((split + 1) < total)) (PreH25 : ((0 : Int) <= (right + 1))) (PreH26 : ((right + 1) < total)) (PreH27 : (((@Zlength Int) (beads_l)) = n)) (PreH28 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n)) (PreH30 : ((0 : Int) <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Int) (vals_l)) = total)) (PreH33 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH36 : (2 <= len)) (PreH37 : ((0 : Int) <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH39 : ((left + len) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len) - 1))) (PreH42 : ((0 : Int) <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best)) (PreH45 : (((@Zlength Int) (beads_l)) = n)) (PreH46 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH47 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH48 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.full ( &( "vals" ) ) total vals_l)
  ** ((( &( "gain" ) )) # Int |->_)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** ((( &( "right_value" ) )) # Int |-> ((Znth (((split + 1) * width) + right) dp_l (0 : Int))))
  ** ((( &( "left_value" ) )) # Int |-> ((Znth ((left * width) + split) dp_l (0 : Int))))
  ** ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full beads n beads_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ ((right + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (right + 1)) ”

noncomputable def energyNecklace_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left < (total - len))) (PreH11 : (right = ((left + len) - 1))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : ((0 : Int) <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1) < total)) (PreH17 : ((0 : Int) <= ((left * width) + split))) (PreH18 : (((left * width) + split) < (total * width))) (PreH19 : ((0 : Int) <= (((split + 1) * width) + right))) (PreH20 : ((((split + 1) * width) + right) < (total * width))) (PreH21 : ((0 : Int) <= left)) (PreH22 : (left < total)) (PreH23 : ((0 : Int) <= (split + 1))) (PreH24 : ((split + 1) < total)) (PreH25 : ((0 : Int) <= (right + 1))) (PreH26 : ((right + 1) < total)) (PreH27 : (((@Zlength Int) (beads_l)) = n)) (PreH28 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n)) (PreH30 : ((0 : Int) <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Int) (vals_l)) = total)) (PreH33 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH36 : (2 <= len)) (PreH37 : ((0 : Int) <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH39 : ((left + len) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len) - 1))) (PreH42 : ((0 : Int) <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best)) (PreH45 : (((@Zlength Int) (beads_l)) = n)) (PreH46 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH47 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH48 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.full ( &( "vals" ) ) total vals_l)
  ** ((( &( "gain" ) )) # Int |->_)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** ((( &( "right_value" ) )) # Int |-> ((Znth (((split + 1) * width) + right) dp_l (0 : Int))))
  ** ((( &( "left_value" ) )) # Int |-> ((Znth ((left * width) + split) dp_l (0 : Int))))
  ** ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full beads n beads_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ (((Znth left vals_l (0 : Int)) * (Znth (split + 1) vals_l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth left vals_l (0 : Int)) * (Znth (split + 1) vals_l (0 : Int)))) ”
) ∨
(
forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left < (total - len))) (PreH11 : (right = ((left + len) - 1))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : ((0 : Int) <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1) < total)) (PreH17 : ((0 : Int) <= ((left * width) + split))) (PreH18 : (((left * width) + split) < (total * width))) (PreH19 : ((0 : Int) <= (((split + 1) * width) + right))) (PreH20 : ((((split + 1) * width) + right) < (total * width))) (PreH21 : ((0 : Int) <= left)) (PreH22 : (left < total)) (PreH23 : ((0 : Int) <= (split + 1))) (PreH24 : ((split + 1) < total)) (PreH25 : ((0 : Int) <= (right + 1))) (PreH26 : ((right + 1) < total)) (PreH27 : (((@Zlength Int) (beads_l)) = n)) (PreH28 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n)) (PreH30 : ((0 : Int) <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Int) (vals_l)) = total)) (PreH33 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH36 : (2 <= len)) (PreH37 : ((0 : Int) <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH39 : ((left + len) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len) - 1))) (PreH42 : ((0 : Int) <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best)) (PreH45 : (((@Zlength Int) (beads_l)) = n)) (PreH46 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH47 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH48 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.full ( &( "vals" ) ) total vals_l)
  ** ((( &( "gain" ) )) # Int |->_)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** ((( &( "right_value" ) )) # Int |-> ((Znth (((split + 1) * width) + right) dp_l (0 : Int))))
  ** ((( &( "left_value" ) )) # Int |-> ((Znth ((left * width) + split) dp_l (0 : Int))))
  ** ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full beads n beads_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ (((Znth left vals_l (0 : Int)) * (Znth (split + 1) vals_l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth left vals_l (0 : Int)) * (Znth (split + 1) vals_l (0 : Int)))) ”
)

noncomputable def energyNecklace_safety_wit_30_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left < (total - len))) (PreH11 : (right = ((left + len) - 1))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : ((0 : Int) <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1) < total)) (PreH17 : ((0 : Int) <= ((left * width) + split))) (PreH18 : (((left * width) + split) < (total * width))) (PreH19 : ((0 : Int) <= (((split + 1) * width) + right))) (PreH20 : ((((split + 1) * width) + right) < (total * width))) (PreH21 : ((0 : Int) <= left)) (PreH22 : (left < total)) (PreH23 : ((0 : Int) <= (split + 1))) (PreH24 : ((split + 1) < total)) (PreH25 : ((0 : Int) <= (right + 1))) (PreH26 : ((right + 1) < total)) (PreH27 : (((@Zlength Int) (beads_l)) = n)) (PreH28 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n)) (PreH30 : ((0 : Int) <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Int) (vals_l)) = total)) (PreH33 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH36 : (2 <= len)) (PreH37 : ((0 : Int) <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH39 : ((left + len) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len) - 1))) (PreH42 : ((0 : Int) <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best)) (PreH45 : (((@Zlength Int) (beads_l)) = n)) (PreH46 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH47 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH48 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.full ( &( "vals" ) ) total vals_l)
  ** ((( &( "gain" ) )) # Int |->_)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** ((( &( "right_value" ) )) # Int |-> ((Znth (((split + 1) * width) + right) dp_l (0 : Int))))
  ** ((( &( "left_value" ) )) # Int |-> ((Znth ((left * width) + split) dp_l (0 : Int))))
  ** ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full beads n beads_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ (((Znth left vals_l (0 : Int)) * (Znth (split + 1) vals_l (0 : Int))) <= INT_MAX) ”

noncomputable def energyNecklace_safety_wit_30_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left < (total - len))) (PreH11 : (right = ((left + len) - 1))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : ((0 : Int) <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1) < total)) (PreH17 : ((0 : Int) <= ((left * width) + split))) (PreH18 : (((left * width) + split) < (total * width))) (PreH19 : ((0 : Int) <= (((split + 1) * width) + right))) (PreH20 : ((((split + 1) * width) + right) < (total * width))) (PreH21 : ((0 : Int) <= left)) (PreH22 : (left < total)) (PreH23 : ((0 : Int) <= (split + 1))) (PreH24 : ((split + 1) < total)) (PreH25 : ((0 : Int) <= (right + 1))) (PreH26 : ((right + 1) < total)) (PreH27 : (((@Zlength Int) (beads_l)) = n)) (PreH28 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n)) (PreH30 : ((0 : Int) <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Int) (vals_l)) = total)) (PreH33 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH36 : (2 <= len)) (PreH37 : ((0 : Int) <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH39 : ((left + len) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len) - 1))) (PreH42 : ((0 : Int) <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best)) (PreH45 : (((@Zlength Int) (beads_l)) = n)) (PreH46 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH47 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH48 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.full ( &( "vals" ) ) total vals_l)
  ** ((( &( "gain" ) )) # Int |->_)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** ((( &( "right_value" ) )) # Int |-> ((Znth (((split + 1) * width) + right) dp_l (0 : Int))))
  ** ((( &( "left_value" ) )) # Int |-> ((Znth ((left * width) + split) dp_l (0 : Int))))
  ** ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full beads n beads_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ ((INT_MIN) <= ((Znth left vals_l (0 : Int)) * (Znth (split + 1) vals_l (0 : Int)))) ”

noncomputable def energyNecklace_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left < (total - len))) (PreH11 : (right = ((left + len) - 1))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : ((0 : Int) <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1) < total)) (PreH17 : ((0 : Int) <= ((left * width) + split))) (PreH18 : (((left * width) + split) < (total * width))) (PreH19 : ((0 : Int) <= (((split + 1) * width) + right))) (PreH20 : ((((split + 1) * width) + right) < (total * width))) (PreH21 : ((0 : Int) <= left)) (PreH22 : (left < total)) (PreH23 : ((0 : Int) <= (split + 1))) (PreH24 : ((split + 1) < total)) (PreH25 : ((0 : Int) <= (right + 1))) (PreH26 : ((right + 1) < total)) (PreH27 : (((@Zlength Int) (beads_l)) = n)) (PreH28 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n)) (PreH30 : ((0 : Int) <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Int) (vals_l)) = total)) (PreH33 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH36 : (2 <= len)) (PreH37 : ((0 : Int) <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH39 : ((left + len) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len) - 1))) (PreH42 : ((0 : Int) <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best)) (PreH45 : (((@Zlength Int) (beads_l)) = n)) (PreH46 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH47 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH48 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.full ( &( "vals" ) ) total vals_l)
  ** ((( &( "gain" ) )) # Int |->_)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** ((( &( "right_value" ) )) # Int |-> ((Znth (((split + 1) * width) + right) dp_l (0 : Int))))
  ** ((( &( "left_value" ) )) # Int |-> ((Znth ((left * width) + split) dp_l (0 : Int))))
  ** ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full beads n beads_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ ((split + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (split + 1)) ”

noncomputable def energyNecklace_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left < (total - len))) (PreH11 : (right = ((left + len) - 1))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : ((0 : Int) <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1) < total)) (PreH17 : ((0 : Int) <= ((left * width) + split))) (PreH18 : (((left * width) + split) < (total * width))) (PreH19 : ((0 : Int) <= (((split + 1) * width) + right))) (PreH20 : ((((split + 1) * width) + right) < (total * width))) (PreH21 : ((0 : Int) <= left)) (PreH22 : (left < total)) (PreH23 : ((0 : Int) <= (split + 1))) (PreH24 : ((split + 1) < total)) (PreH25 : ((0 : Int) <= (right + 1))) (PreH26 : ((right + 1) < total)) (PreH27 : (((@Zlength Int) (beads_l)) = n)) (PreH28 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n)) (PreH30 : ((0 : Int) <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Int) (vals_l)) = total)) (PreH33 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH36 : (2 <= len)) (PreH37 : ((0 : Int) <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH39 : ((left + len) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len) - 1))) (PreH42 : ((0 : Int) <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best)) (PreH45 : (((@Zlength Int) (beads_l)) = n)) (PreH46 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH47 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH48 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.full ( &( "vals" ) ) total vals_l)
  ** ((( &( "gain" ) )) # Int |->_)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** ((( &( "right_value" ) )) # Int |-> ((Znth (((split + 1) * width) + right) dp_l (0 : Int))))
  ** ((( &( "left_value" ) )) # Int |-> ((Znth ((left * width) + split) dp_l (0 : Int))))
  ** ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full beads n beads_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def energyNecklace_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left < (total - len))) (PreH11 : (right = ((left + len) - 1))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : ((0 : Int) <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1) < total)) (PreH17 : ((0 : Int) <= ((left * width) + split))) (PreH18 : (((left * width) + split) < (total * width))) (PreH19 : ((0 : Int) <= (((split + 1) * width) + right))) (PreH20 : ((((split + 1) * width) + right) < (total * width))) (PreH21 : ((0 : Int) <= left)) (PreH22 : (left < total)) (PreH23 : ((0 : Int) <= (split + 1))) (PreH24 : ((split + 1) < total)) (PreH25 : ((0 : Int) <= (right + 1))) (PreH26 : ((right + 1) < total)) (PreH27 : (((@Zlength Int) (beads_l)) = n)) (PreH28 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n)) (PreH30 : ((0 : Int) <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Int) (vals_l)) = total)) (PreH33 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH36 : (2 <= len)) (PreH37 : ((0 : Int) <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH39 : ((left + len) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len) - 1))) (PreH42 : ((0 : Int) <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best)) (PreH45 : (((@Zlength Int) (beads_l)) = n)) (PreH46 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH47 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH48 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.full ( &( "vals" ) ) total vals_l)
  ** ((( &( "gain" ) )) # Int |->_)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** ((( &( "right_value" ) )) # Int |-> ((Znth (((split + 1) * width) + right) dp_l (0 : Int))))
  ** ((( &( "left_value" ) )) # Int |-> ((Znth ((left * width) + split) dp_l (0 : Int))))
  ** ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full beads n beads_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def energyNecklace_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left < (total - len))) (PreH11 : (right = ((left + len) - 1))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : ((0 : Int) <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1) < total)) (PreH17 : ((0 : Int) <= ((left * width) + split))) (PreH18 : (((left * width) + split) < (total * width))) (PreH19 : ((0 : Int) <= (((split + 1) * width) + right))) (PreH20 : ((((split + 1) * width) + right) < (total * width))) (PreH21 : ((0 : Int) <= left)) (PreH22 : (left < total)) (PreH23 : ((0 : Int) <= (split + 1))) (PreH24 : ((split + 1) < total)) (PreH25 : ((0 : Int) <= (right + 1))) (PreH26 : ((right + 1) < total)) (PreH27 : (((@Zlength Int) (beads_l)) = n)) (PreH28 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n)) (PreH30 : ((0 : Int) <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Int) (vals_l)) = total)) (PreH33 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH36 : (2 <= len)) (PreH37 : ((0 : Int) <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH39 : ((left + len) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len) - 1))) (PreH42 : ((0 : Int) <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best)) (PreH45 : (((@Zlength Int) (beads_l)) = n)) (PreH46 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH47 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH48 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  ((( &( "candidate" ) )) # Int |->_)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** ((( &( "gain" ) )) # Int |-> ((((Znth left vals_l (0 : Int)) * (Znth (split + 1) vals_l (0 : Int))) * (Znth (right + 1) vals_l (0 : Int)))))
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** ((( &( "right_value" ) )) # Int |-> ((Znth (((split + 1) * width) + right) dp_l (0 : Int))))
  ** ((( &( "left_value" ) )) # Int |-> ((Znth ((left * width) + split) dp_l (0 : Int))))
  ** ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full beads n beads_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ ((((Znth ((left * width) + split) dp_l (0 : Int)) + (Znth (((split + 1) * width) + right) dp_l (0 : Int))) + (((Znth left vals_l (0 : Int)) * (Znth (split + 1) vals_l (0 : Int))) * (Znth (right + 1) vals_l (0 : Int)))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((Znth ((left * width) + split) dp_l (0 : Int)) + (Znth (((split + 1) * width) + right) dp_l (0 : Int))) + (((Znth left vals_l (0 : Int)) * (Znth (split + 1) vals_l (0 : Int))) * (Znth (right + 1) vals_l (0 : Int))))) ”
) ∨
(
forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left < (total - len))) (PreH11 : (right = ((left + len) - 1))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : ((0 : Int) <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1) < total)) (PreH17 : ((0 : Int) <= ((left * width) + split))) (PreH18 : (((left * width) + split) < (total * width))) (PreH19 : ((0 : Int) <= (((split + 1) * width) + right))) (PreH20 : ((((split + 1) * width) + right) < (total * width))) (PreH21 : ((0 : Int) <= left)) (PreH22 : (left < total)) (PreH23 : ((0 : Int) <= (split + 1))) (PreH24 : ((split + 1) < total)) (PreH25 : ((0 : Int) <= (right + 1))) (PreH26 : ((right + 1) < total)) (PreH27 : (((@Zlength Int) (beads_l)) = n)) (PreH28 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n)) (PreH30 : ((0 : Int) <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Int) (vals_l)) = total)) (PreH33 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH36 : (2 <= len)) (PreH37 : ((0 : Int) <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH39 : ((left + len) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len) - 1))) (PreH42 : ((0 : Int) <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best)) (PreH45 : (((@Zlength Int) (beads_l)) = n)) (PreH46 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH47 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH48 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  ((( &( "candidate" ) )) # Int |->_)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** ((( &( "gain" ) )) # Int |-> ((((Znth left vals_l (0 : Int)) * (Znth (split + 1) vals_l (0 : Int))) * (Znth (right + 1) vals_l (0 : Int)))))
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** ((( &( "right_value" ) )) # Int |-> ((Znth (((split + 1) * width) + right) dp_l (0 : Int))))
  ** ((( &( "left_value" ) )) # Int |-> ((Znth ((left * width) + split) dp_l (0 : Int))))
  ** ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full beads n beads_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ ((((Znth ((left * width) + split) dp_l (0 : Int)) + (Znth (((split + 1) * width) + right) dp_l (0 : Int))) + (((Znth left vals_l (0 : Int)) * (Znth (split + 1) vals_l (0 : Int))) * (Znth (right + 1) vals_l (0 : Int)))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((Znth ((left * width) + split) dp_l (0 : Int)) + (Znth (((split + 1) * width) + right) dp_l (0 : Int))) + (((Znth left vals_l (0 : Int)) * (Znth (split + 1) vals_l (0 : Int))) * (Znth (right + 1) vals_l (0 : Int))))) ”
)

noncomputable def energyNecklace_safety_wit_34_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left < (total - len))) (PreH11 : (right = ((left + len) - 1))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : ((0 : Int) <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1) < total)) (PreH17 : ((0 : Int) <= ((left * width) + split))) (PreH18 : (((left * width) + split) < (total * width))) (PreH19 : ((0 : Int) <= (((split + 1) * width) + right))) (PreH20 : ((((split + 1) * width) + right) < (total * width))) (PreH21 : ((0 : Int) <= left)) (PreH22 : (left < total)) (PreH23 : ((0 : Int) <= (split + 1))) (PreH24 : ((split + 1) < total)) (PreH25 : ((0 : Int) <= (right + 1))) (PreH26 : ((right + 1) < total)) (PreH27 : (((@Zlength Int) (beads_l)) = n)) (PreH28 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n)) (PreH30 : ((0 : Int) <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Int) (vals_l)) = total)) (PreH33 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH36 : (2 <= len)) (PreH37 : ((0 : Int) <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH39 : ((left + len) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len) - 1))) (PreH42 : ((0 : Int) <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best)) (PreH45 : (((@Zlength Int) (beads_l)) = n)) (PreH46 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH47 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH48 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  ((( &( "candidate" ) )) # Int |->_)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** ((( &( "gain" ) )) # Int |-> ((((Znth left vals_l (0 : Int)) * (Znth (split + 1) vals_l (0 : Int))) * (Znth (right + 1) vals_l (0 : Int)))))
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** ((( &( "right_value" ) )) # Int |-> ((Znth (((split + 1) * width) + right) dp_l (0 : Int))))
  ** ((( &( "left_value" ) )) # Int |-> ((Znth ((left * width) + split) dp_l (0 : Int))))
  ** ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full beads n beads_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ ((((Znth ((left * width) + split) dp_l (0 : Int)) + (Znth (((split + 1) * width) + right) dp_l (0 : Int))) + (((Znth left vals_l (0 : Int)) * (Znth (split + 1) vals_l (0 : Int))) * (Znth (right + 1) vals_l (0 : Int)))) <= INT_MAX) ”

noncomputable def energyNecklace_safety_wit_34_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left < (total - len))) (PreH11 : (right = ((left + len) - 1))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : ((0 : Int) <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1) < total)) (PreH17 : ((0 : Int) <= ((left * width) + split))) (PreH18 : (((left * width) + split) < (total * width))) (PreH19 : ((0 : Int) <= (((split + 1) * width) + right))) (PreH20 : ((((split + 1) * width) + right) < (total * width))) (PreH21 : ((0 : Int) <= left)) (PreH22 : (left < total)) (PreH23 : ((0 : Int) <= (split + 1))) (PreH24 : ((split + 1) < total)) (PreH25 : ((0 : Int) <= (right + 1))) (PreH26 : ((right + 1) < total)) (PreH27 : (((@Zlength Int) (beads_l)) = n)) (PreH28 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n)) (PreH30 : ((0 : Int) <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Int) (vals_l)) = total)) (PreH33 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH36 : (2 <= len)) (PreH37 : ((0 : Int) <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH39 : ((left + len) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len) - 1))) (PreH42 : ((0 : Int) <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best)) (PreH45 : (((@Zlength Int) (beads_l)) = n)) (PreH46 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH47 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH48 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  ((( &( "candidate" ) )) # Int |->_)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** ((( &( "gain" ) )) # Int |-> ((((Znth left vals_l (0 : Int)) * (Znth (split + 1) vals_l (0 : Int))) * (Znth (right + 1) vals_l (0 : Int)))))
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** ((( &( "right_value" ) )) # Int |-> ((Znth (((split + 1) * width) + right) dp_l (0 : Int))))
  ** ((( &( "left_value" ) )) # Int |-> ((Znth ((left * width) + split) dp_l (0 : Int))))
  ** ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full beads n beads_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ ((INT_MIN) <= (((Znth ((left * width) + split) dp_l (0 : Int)) + (Znth (((split + 1) * width) + right) dp_l (0 : Int))) + (((Znth left vals_l (0 : Int)) * (Znth (split + 1) vals_l (0 : Int))) * (Znth (right + 1) vals_l (0 : Int))))) ”

noncomputable def energyNecklace_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left < (total - len))) (PreH11 : (right = ((left + len) - 1))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : ((0 : Int) <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1) < total)) (PreH17 : ((0 : Int) <= ((left * width) + split))) (PreH18 : (((left * width) + split) < (total * width))) (PreH19 : ((0 : Int) <= (((split + 1) * width) + right))) (PreH20 : ((((split + 1) * width) + right) < (total * width))) (PreH21 : ((0 : Int) <= left)) (PreH22 : (left < total)) (PreH23 : ((0 : Int) <= (split + 1))) (PreH24 : ((split + 1) < total)) (PreH25 : ((0 : Int) <= (right + 1))) (PreH26 : ((right + 1) < total)) (PreH27 : (((@Zlength Int) (beads_l)) = n)) (PreH28 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n)) (PreH30 : ((0 : Int) <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Int) (vals_l)) = total)) (PreH33 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH36 : (2 <= len)) (PreH37 : ((0 : Int) <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH39 : ((left + len) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len) - 1))) (PreH42 : ((0 : Int) <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best)) (PreH45 : (((@Zlength Int) (beads_l)) = n)) (PreH46 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH47 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH48 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  ((( &( "candidate" ) )) # Int |->_)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** ((( &( "gain" ) )) # Int |-> ((((Znth left vals_l (0 : Int)) * (Znth (split + 1) vals_l (0 : Int))) * (Znth (right + 1) vals_l (0 : Int)))))
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** ((( &( "right_value" ) )) # Int |-> ((Znth (((split + 1) * width) + right) dp_l (0 : Int))))
  ** ((( &( "left_value" ) )) # Int |-> ((Znth ((left * width) + split) dp_l (0 : Int))))
  ** ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full beads n beads_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ (((Znth ((left * width) + split) dp_l (0 : Int)) + (Znth (((split + 1) * width) + right) dp_l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth ((left * width) + split) dp_l (0 : Int)) + (Znth (((split + 1) * width) + right) dp_l (0 : Int)))) ”
) ∨
(
forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left < (total - len))) (PreH11 : (right = ((left + len) - 1))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : ((0 : Int) <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1) < total)) (PreH17 : ((0 : Int) <= ((left * width) + split))) (PreH18 : (((left * width) + split) < (total * width))) (PreH19 : ((0 : Int) <= (((split + 1) * width) + right))) (PreH20 : ((((split + 1) * width) + right) < (total * width))) (PreH21 : ((0 : Int) <= left)) (PreH22 : (left < total)) (PreH23 : ((0 : Int) <= (split + 1))) (PreH24 : ((split + 1) < total)) (PreH25 : ((0 : Int) <= (right + 1))) (PreH26 : ((right + 1) < total)) (PreH27 : (((@Zlength Int) (beads_l)) = n)) (PreH28 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n)) (PreH30 : ((0 : Int) <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Int) (vals_l)) = total)) (PreH33 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH36 : (2 <= len)) (PreH37 : ((0 : Int) <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH39 : ((left + len) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len) - 1))) (PreH42 : ((0 : Int) <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best)) (PreH45 : (((@Zlength Int) (beads_l)) = n)) (PreH46 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH47 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH48 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  ((( &( "candidate" ) )) # Int |->_)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** ((( &( "gain" ) )) # Int |-> ((((Znth left vals_l (0 : Int)) * (Znth (split + 1) vals_l (0 : Int))) * (Znth (right + 1) vals_l (0 : Int)))))
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** ((( &( "right_value" ) )) # Int |-> ((Znth (((split + 1) * width) + right) dp_l (0 : Int))))
  ** ((( &( "left_value" ) )) # Int |-> ((Znth ((left * width) + split) dp_l (0 : Int))))
  ** ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full beads n beads_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ (((Znth ((left * width) + split) dp_l (0 : Int)) + (Znth (((split + 1) * width) + right) dp_l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth ((left * width) + split) dp_l (0 : Int)) + (Znth (((split + 1) * width) + right) dp_l (0 : Int)))) ”
)

noncomputable def energyNecklace_safety_wit_35_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left < (total - len))) (PreH11 : (right = ((left + len) - 1))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : ((0 : Int) <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1) < total)) (PreH17 : ((0 : Int) <= ((left * width) + split))) (PreH18 : (((left * width) + split) < (total * width))) (PreH19 : ((0 : Int) <= (((split + 1) * width) + right))) (PreH20 : ((((split + 1) * width) + right) < (total * width))) (PreH21 : ((0 : Int) <= left)) (PreH22 : (left < total)) (PreH23 : ((0 : Int) <= (split + 1))) (PreH24 : ((split + 1) < total)) (PreH25 : ((0 : Int) <= (right + 1))) (PreH26 : ((right + 1) < total)) (PreH27 : (((@Zlength Int) (beads_l)) = n)) (PreH28 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n)) (PreH30 : ((0 : Int) <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Int) (vals_l)) = total)) (PreH33 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH36 : (2 <= len)) (PreH37 : ((0 : Int) <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH39 : ((left + len) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len) - 1))) (PreH42 : ((0 : Int) <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best)) (PreH45 : (((@Zlength Int) (beads_l)) = n)) (PreH46 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH47 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH48 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  ((( &( "candidate" ) )) # Int |->_)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** ((( &( "gain" ) )) # Int |-> ((((Znth left vals_l (0 : Int)) * (Znth (split + 1) vals_l (0 : Int))) * (Znth (right + 1) vals_l (0 : Int)))))
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** ((( &( "right_value" ) )) # Int |-> ((Znth (((split + 1) * width) + right) dp_l (0 : Int))))
  ** ((( &( "left_value" ) )) # Int |-> ((Znth ((left * width) + split) dp_l (0 : Int))))
  ** ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full beads n beads_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ (((Znth ((left * width) + split) dp_l (0 : Int)) + (Znth (((split + 1) * width) + right) dp_l (0 : Int))) <= INT_MAX) ”

noncomputable def energyNecklace_safety_wit_35_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left < (total - len))) (PreH11 : (right = ((left + len) - 1))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : ((0 : Int) <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1) < total)) (PreH17 : ((0 : Int) <= ((left * width) + split))) (PreH18 : (((left * width) + split) < (total * width))) (PreH19 : ((0 : Int) <= (((split + 1) * width) + right))) (PreH20 : ((((split + 1) * width) + right) < (total * width))) (PreH21 : ((0 : Int) <= left)) (PreH22 : (left < total)) (PreH23 : ((0 : Int) <= (split + 1))) (PreH24 : ((split + 1) < total)) (PreH25 : ((0 : Int) <= (right + 1))) (PreH26 : ((right + 1) < total)) (PreH27 : (((@Zlength Int) (beads_l)) = n)) (PreH28 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n)) (PreH30 : ((0 : Int) <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Int) (vals_l)) = total)) (PreH33 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH36 : (2 <= len)) (PreH37 : ((0 : Int) <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH39 : ((left + len) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len) - 1))) (PreH42 : ((0 : Int) <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best)) (PreH45 : (((@Zlength Int) (beads_l)) = n)) (PreH46 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH47 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH48 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  ((( &( "candidate" ) )) # Int |->_)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** ((( &( "gain" ) )) # Int |-> ((((Znth left vals_l (0 : Int)) * (Znth (split + 1) vals_l (0 : Int))) * (Znth (right + 1) vals_l (0 : Int)))))
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** ((( &( "right_value" ) )) # Int |-> ((Znth (((split + 1) * width) + right) dp_l (0 : Int))))
  ** ((( &( "left_value" ) )) # Int |-> ((Znth ((left * width) + split) dp_l (0 : Int))))
  ** ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full beads n beads_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ ((INT_MIN) <= ((Znth ((left * width) + split) dp_l (0 : Int)) + (Znth (((split + 1) * width) + right) dp_l (0 : Int)))) ”

noncomputable def energyNecklace_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (split : Int) (left_value : Int) (right_value : Int) (gain : Int) (candidate : Int) (best : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left < (total - len))) (PreH11 : (right = ((left + len) - 1))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : ((right + 1) < total)) (PreH15 : (left_value = (Znth ((left * width) + split) dp_l (0 : Int)))) (PreH16 : (right_value = (Znth (((split + 1) * width) + right) dp_l (0 : Int)))) (PreH17 : (gain = (((Znth left vals_l (0 : Int)) * (Znth (split + 1) vals_l (0 : Int))) * (Znth (right + 1) vals_l (0 : Int))))) (PreH18 : (candidate = ((left_value + right_value) + gain))) (PreH19 : ((0 : Int) <= candidate)) (PreH20 : (candidate <= 2100000000)) (PreH21 : ((0 : Int) <= best)) (PreH22 : (best <= 2100000000)) (PreH23 : (((@Zlength Int) (beads_l)) = n)) (PreH24 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH25 : (EnergyValsDuplicated beads_l vals_l n)) (PreH26 : ((0 : Int) <= total)) (PreH27 : (width = total)) (PreH28 : (((@Zlength Int) (vals_l)) = total)) (PreH29 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH30 : (1 <= len)) (PreH31 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH32 : (2 <= len)) (PreH33 : ((0 : Int) <= left)) (PreH34 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH35 : ((left + len) <= total)) (PreH36 : (left <= (split + 1))) (PreH37 : ((split + 1) <= ((left + len) - 1))) (PreH38 : ((0 : Int) <= best)) (PreH39 : (best <= 2100000000)) (PreH40 : (EnergySplitBest vals_l dp_l width len left (split + 1) best)) (PreH41 : (((@Zlength Int) (beads_l)) = n)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH44 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ ((split + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (split + 1)) ”

noncomputable def energyNecklace_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (split : Int) (left_value : Int) (right_value : Int) (gain : Int) (candidate : Int) (best : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left < (total - len))) (PreH11 : (right = ((left + len) - 1))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : ((right + 1) < total)) (PreH15 : (left_value = (Znth ((left * width) + split) dp_l (0 : Int)))) (PreH16 : (right_value = (Znth (((split + 1) * width) + right) dp_l (0 : Int)))) (PreH17 : (gain = (((Znth left vals_l (0 : Int)) * (Znth (split + 1) vals_l (0 : Int))) * (Znth (right + 1) vals_l (0 : Int))))) (PreH18 : (candidate = ((left_value + right_value) + gain))) (PreH19 : ((0 : Int) <= candidate)) (PreH20 : (candidate <= 2100000000)) (PreH21 : ((0 : Int) <= best)) (PreH22 : (best <= 2100000000)) (PreH23 : (((@Zlength Int) (beads_l)) = n)) (PreH24 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH25 : (EnergyValsDuplicated beads_l vals_l n)) (PreH26 : ((0 : Int) <= total)) (PreH27 : (width = total)) (PreH28 : (((@Zlength Int) (vals_l)) = total)) (PreH29 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH30 : (1 <= len)) (PreH31 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH32 : (2 <= len)) (PreH33 : ((0 : Int) <= left)) (PreH34 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH35 : ((left + len) <= total)) (PreH36 : (left <= (split + 1))) (PreH37 : ((split + 1) <= ((left + len) - 1))) (PreH38 : ((0 : Int) <= best)) (PreH39 : (best <= 2100000000)) (PreH40 : (EnergySplitBest vals_l dp_l width len left (split + 1) best)) (PreH41 : (((@Zlength Int) (beads_l)) = n)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH44 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def energyNecklace_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (best : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left < (total - len))) (PreH11 : (right = ((left + len) - 1))) (PreH12 : ((right + 1) < total)) (PreH13 : ((0 : Int) <= ((left * width) + right))) (PreH14 : (((left * width) + right) < (total * width))) (PreH15 : ((0 : Int) <= best)) (PreH16 : (best <= 2100000000)) (PreH17 : (((@Zlength Int) (beads_l)) = n)) (PreH18 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH19 : (EnergyValsDuplicated beads_l vals_l n)) (PreH20 : ((0 : Int) <= total)) (PreH21 : (width = total)) (PreH22 : (((@Zlength Int) (vals_l)) = total)) (PreH23 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH24 : (1 <= len)) (PreH25 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH26 : (2 <= len)) (PreH27 : ((0 : Int) <= left)) (PreH28 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH29 : ((left + len) <= total)) (PreH30 : (left <= right)) (PreH31 : (right <= ((left + len) - 1))) (PreH32 : ((0 : Int) <= best)) (PreH33 : (best <= 2100000000)) (PreH34 : (EnergySplitBest vals_l dp_l width len left right best)) (PreH35 : (EnergyIntervalBest vals_l left right best)) (PreH36 : (((@Zlength Int) (beads_l)) = n)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH39 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ (((left * width) + right) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((left * width) + right)) ”

noncomputable def energyNecklace_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (best : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left < (total - len))) (PreH11 : (right = ((left + len) - 1))) (PreH12 : ((right + 1) < total)) (PreH13 : ((0 : Int) <= ((left * width) + right))) (PreH14 : (((left * width) + right) < (total * width))) (PreH15 : ((0 : Int) <= best)) (PreH16 : (best <= 2100000000)) (PreH17 : (((@Zlength Int) (beads_l)) = n)) (PreH18 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH19 : (EnergyValsDuplicated beads_l vals_l n)) (PreH20 : ((0 : Int) <= total)) (PreH21 : (width = total)) (PreH22 : (((@Zlength Int) (vals_l)) = total)) (PreH23 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH24 : (1 <= len)) (PreH25 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH26 : (2 <= len)) (PreH27 : ((0 : Int) <= left)) (PreH28 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH29 : ((left + len) <= total)) (PreH30 : (left <= right)) (PreH31 : (right <= ((left + len) - 1))) (PreH32 : ((0 : Int) <= best)) (PreH33 : (best <= 2100000000)) (PreH34 : (EnergySplitBest vals_l dp_l width len left right best)) (PreH35 : (EnergyIntervalBest vals_l left right best)) (PreH36 : (((@Zlength Int) (beads_l)) = n)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH39 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ ((left * width) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (left * width)) ”

noncomputable def energyNecklace_safety_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (best : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left < (total - len))) (PreH11 : (right = ((left + len) - 1))) (PreH12 : ((right + 1) < total)) (PreH13 : ((0 : Int) <= ((left * width) + right))) (PreH14 : (((left * width) + right) < (total * width))) (PreH15 : ((0 : Int) <= best)) (PreH16 : (best <= 2100000000)) (PreH17 : (((@Zlength Int) (beads_l)) = n)) (PreH18 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH19 : (EnergyValsDuplicated beads_l vals_l n)) (PreH20 : ((0 : Int) <= total)) (PreH21 : (width = total)) (PreH22 : (((@Zlength Int) (vals_l)) = total)) (PreH23 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH24 : (1 <= len)) (PreH25 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH26 : (2 <= len)) (PreH27 : ((0 : Int) <= left)) (PreH28 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH29 : ((left + len) <= total)) (PreH30 : (left <= right)) (PreH31 : (right <= ((left + len) - 1))) (PreH32 : ((0 : Int) <= best)) (PreH33 : (best <= 2100000000)) (PreH34 : (EnergySplitBest vals_l dp_l width len left right best)) (PreH35 : (EnergyIntervalBest vals_l left right best)) (PreH36 : (((@Zlength Int) (beads_l)) = n)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH39 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.full ( &( "dp" ) ) (total * width) ((@replace_Znth Int) (((left * width) + right)) (best) (dp_l)))
  ** ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ ((left + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (left + 1)) ”

noncomputable def energyNecklace_safety_wit_41 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (best : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left < (total - len))) (PreH11 : (right = ((left + len) - 1))) (PreH12 : ((right + 1) < total)) (PreH13 : ((0 : Int) <= ((left * width) + right))) (PreH14 : (((left * width) + right) < (total * width))) (PreH15 : ((0 : Int) <= best)) (PreH16 : (best <= 2100000000)) (PreH17 : (((@Zlength Int) (beads_l)) = n)) (PreH18 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH19 : (EnergyValsDuplicated beads_l vals_l n)) (PreH20 : ((0 : Int) <= total)) (PreH21 : (width = total)) (PreH22 : (((@Zlength Int) (vals_l)) = total)) (PreH23 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH24 : (1 <= len)) (PreH25 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH26 : (2 <= len)) (PreH27 : ((0 : Int) <= left)) (PreH28 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH29 : ((left + len) <= total)) (PreH30 : (left <= right)) (PreH31 : (right <= ((left + len) - 1))) (PreH32 : ((0 : Int) <= best)) (PreH33 : (best <= 2100000000)) (PreH34 : (EnergySplitBest vals_l dp_l width len left right best)) (PreH35 : (EnergyIntervalBest vals_l left right best)) (PreH36 : (((@Zlength Int) (beads_l)) = n)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH39 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.full ( &( "dp" ) ) (total * width) ((@replace_Znth Int) (((left * width) + right)) (best) (dp_l)))
  ** ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def energyNecklace_safety_wit_42 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) ,
forall (PreH1 : (left >= (total - len))) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= (total - len))) (PreH12 : (((@Zlength Int) (beads_l)) = n)) (PreH13 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH14 : (EnergyValsDuplicated beads_l vals_l n)) (PreH15 : ((0 : Int) <= total)) (PreH16 : (width = total)) (PreH17 : (((@Zlength Int) (vals_l)) = total)) (PreH18 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH19 : (1 <= len)) (PreH20 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH21 : (2 <= len)) (PreH22 : ((0 : Int) <= left)) (PreH23 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH24 : (((@Zlength Int) (beads_l)) = n)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH27 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ ((len + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (len + 1)) ”

noncomputable def energyNecklace_safety_wit_43 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) ,
forall (PreH1 : (left >= (total - len))) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= (total - len))) (PreH12 : (((@Zlength Int) (beads_l)) = n)) (PreH13 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH14 : (EnergyValsDuplicated beads_l vals_l n)) (PreH15 : ((0 : Int) <= total)) (PreH16 : (width = total)) (PreH17 : (((@Zlength Int) (vals_l)) = total)) (PreH18 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH19 : (1 <= len)) (PreH20 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH21 : (2 <= len)) (PreH22 : ((0 : Int) <= left)) (PreH23 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH24 : (((@Zlength Int) (beads_l)) = n)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH27 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def energyNecklace_safety_wit_44 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) ,
forall (PreH1 : (len > n)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= (n + 1))) (PreH10 : (((@Zlength Int) (beads_l)) = n)) (PreH11 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH12 : (EnergyValsDuplicated beads_l vals_l n)) (PreH13 : ((0 : Int) <= total)) (PreH14 : (width = total)) (PreH15 : (((@Zlength Int) (vals_l)) = total)) (PreH16 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH17 : (1 <= len)) (PreH18 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH19 : (((@Zlength Int) (beads_l)) = n)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH22 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  ((( &( "answer" ) )) # Int |->_)
  ** ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def energyNecklace_safety_wit_45 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) ,
forall (PreH1 : (len > n)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= (n + 1))) (PreH10 : (((@Zlength Int) (beads_l)) = n)) (PreH11 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH12 : (EnergyValsDuplicated beads_l vals_l n)) (PreH13 : ((0 : Int) <= total)) (PreH14 : (width = total)) (PreH15 : (((@Zlength Int) (vals_l)) = total)) (PreH16 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH17 : (1 <= len)) (PreH18 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH19 : (((@Zlength Int) (beads_l)) = n)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH22 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  ((( &( "start" ) )) # Int |->_)
  ** ((( &( "answer" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def energyNecklace_safety_wit_46 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (start : Int) (answer : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start < n)) (PreH9 : ((0 : Int) <= ((((start * width) + start) + n) - 1))) (PreH10 : (((((start * width) + start) + n) - 1) < (total * width))) (PreH11 : (((@Zlength Int) (beads_l)) = n)) (PreH12 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH13 : (EnergyValsDuplicated beads_l vals_l n)) (PreH14 : ((0 : Int) <= total)) (PreH15 : (width = total)) (PreH16 : (((@Zlength Int) (vals_l)) = total)) (PreH17 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH18 : (1 <= (n + 1))) (PreH19 : (EnergyLengthsComplete vals_l dp_l width (n + 1))) (PreH20 : (EnergyValsDuplicated beads_l vals_l n)) (PreH21 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH22 : (width = total)) (PreH23 : ((0 : Int) <= start)) (PreH24 : (start <= n)) (PreH25 : ((0 : Int) <= answer)) (PreH26 : (answer <= 2100000000)) (PreH27 : (EnergyAnswerBest vals_l n start answer)) (PreH28 : (EnergyIntervalBest vals_l start ((start + n) - 1) (Znth ((((start * width) + start) + n) - 1) dp_l (0 : Int)))) (PreH29 : (((@Zlength Int) (beads_l)) = n)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH32 : forall (ev : (List Int)), forall (start_2 : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start_2)) ∧ (start_2 < n)) ∧ (EnergyIntervalPlan ev start_2 ((start_2 + n) - 1) energy)) -> (energy <= 2100000000))) ,
  ((( &( "value" ) )) # Int |->_)
  ** ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "start" ) )) # Int |-> (start))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ (((((start * width) + start) + n) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((((start * width) + start) + n) - 1)) ”

noncomputable def energyNecklace_safety_wit_47 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (start : Int) (answer : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start < n)) (PreH9 : ((0 : Int) <= ((((start * width) + start) + n) - 1))) (PreH10 : (((((start * width) + start) + n) - 1) < (total * width))) (PreH11 : (((@Zlength Int) (beads_l)) = n)) (PreH12 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH13 : (EnergyValsDuplicated beads_l vals_l n)) (PreH14 : ((0 : Int) <= total)) (PreH15 : (width = total)) (PreH16 : (((@Zlength Int) (vals_l)) = total)) (PreH17 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH18 : (1 <= (n + 1))) (PreH19 : (EnergyLengthsComplete vals_l dp_l width (n + 1))) (PreH20 : (EnergyValsDuplicated beads_l vals_l n)) (PreH21 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH22 : (width = total)) (PreH23 : ((0 : Int) <= start)) (PreH24 : (start <= n)) (PreH25 : ((0 : Int) <= answer)) (PreH26 : (answer <= 2100000000)) (PreH27 : (EnergyAnswerBest vals_l n start answer)) (PreH28 : (EnergyIntervalBest vals_l start ((start + n) - 1) (Znth ((((start * width) + start) + n) - 1) dp_l (0 : Int)))) (PreH29 : (((@Zlength Int) (beads_l)) = n)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH32 : forall (ev : (List Int)), forall (start_2 : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start_2)) ∧ (start_2 < n)) ∧ (EnergyIntervalPlan ev start_2 ((start_2 + n) - 1) energy)) -> (energy <= 2100000000))) ,
  ((( &( "value" ) )) # Int |->_)
  ** ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "start" ) )) # Int |-> (start))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ ((((start * width) + start) + n) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((start * width) + start) + n)) ”

noncomputable def energyNecklace_safety_wit_48 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (start : Int) (answer : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start < n)) (PreH9 : ((0 : Int) <= ((((start * width) + start) + n) - 1))) (PreH10 : (((((start * width) + start) + n) - 1) < (total * width))) (PreH11 : (((@Zlength Int) (beads_l)) = n)) (PreH12 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH13 : (EnergyValsDuplicated beads_l vals_l n)) (PreH14 : ((0 : Int) <= total)) (PreH15 : (width = total)) (PreH16 : (((@Zlength Int) (vals_l)) = total)) (PreH17 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH18 : (1 <= (n + 1))) (PreH19 : (EnergyLengthsComplete vals_l dp_l width (n + 1))) (PreH20 : (EnergyValsDuplicated beads_l vals_l n)) (PreH21 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH22 : (width = total)) (PreH23 : ((0 : Int) <= start)) (PreH24 : (start <= n)) (PreH25 : ((0 : Int) <= answer)) (PreH26 : (answer <= 2100000000)) (PreH27 : (EnergyAnswerBest vals_l n start answer)) (PreH28 : (EnergyIntervalBest vals_l start ((start + n) - 1) (Znth ((((start * width) + start) + n) - 1) dp_l (0 : Int)))) (PreH29 : (((@Zlength Int) (beads_l)) = n)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH32 : forall (ev : (List Int)), forall (start_2 : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start_2)) ∧ (start_2 < n)) ∧ (EnergyIntervalPlan ev start_2 ((start_2 + n) - 1) energy)) -> (energy <= 2100000000))) ,
  ((( &( "value" ) )) # Int |->_)
  ** ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "start" ) )) # Int |-> (start))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ (((start * width) + start) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((start * width) + start)) ”

noncomputable def energyNecklace_safety_wit_49 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (start : Int) (answer : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start < n)) (PreH9 : ((0 : Int) <= ((((start * width) + start) + n) - 1))) (PreH10 : (((((start * width) + start) + n) - 1) < (total * width))) (PreH11 : (((@Zlength Int) (beads_l)) = n)) (PreH12 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH13 : (EnergyValsDuplicated beads_l vals_l n)) (PreH14 : ((0 : Int) <= total)) (PreH15 : (width = total)) (PreH16 : (((@Zlength Int) (vals_l)) = total)) (PreH17 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH18 : (1 <= (n + 1))) (PreH19 : (EnergyLengthsComplete vals_l dp_l width (n + 1))) (PreH20 : (EnergyValsDuplicated beads_l vals_l n)) (PreH21 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH22 : (width = total)) (PreH23 : ((0 : Int) <= start)) (PreH24 : (start <= n)) (PreH25 : ((0 : Int) <= answer)) (PreH26 : (answer <= 2100000000)) (PreH27 : (EnergyAnswerBest vals_l n start answer)) (PreH28 : (EnergyIntervalBest vals_l start ((start + n) - 1) (Znth ((((start * width) + start) + n) - 1) dp_l (0 : Int)))) (PreH29 : (((@Zlength Int) (beads_l)) = n)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH32 : forall (ev : (List Int)), forall (start_2 : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start_2)) ∧ (start_2 < n)) ∧ (EnergyIntervalPlan ev start_2 ((start_2 + n) - 1) energy)) -> (energy <= 2100000000))) ,
  ((( &( "value" ) )) # Int |->_)
  ** ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "start" ) )) # Int |-> (start))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ ((start * width) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (start * width)) ”

noncomputable def energyNecklace_safety_wit_50 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (start : Int) (answer : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start < n)) (PreH9 : ((0 : Int) <= ((((start * width) + start) + n) - 1))) (PreH10 : (((((start * width) + start) + n) - 1) < (total * width))) (PreH11 : (((@Zlength Int) (beads_l)) = n)) (PreH12 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH13 : (EnergyValsDuplicated beads_l vals_l n)) (PreH14 : ((0 : Int) <= total)) (PreH15 : (width = total)) (PreH16 : (((@Zlength Int) (vals_l)) = total)) (PreH17 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH18 : (1 <= (n + 1))) (PreH19 : (EnergyLengthsComplete vals_l dp_l width (n + 1))) (PreH20 : (EnergyValsDuplicated beads_l vals_l n)) (PreH21 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH22 : (width = total)) (PreH23 : ((0 : Int) <= start)) (PreH24 : (start <= n)) (PreH25 : ((0 : Int) <= answer)) (PreH26 : (answer <= 2100000000)) (PreH27 : (EnergyAnswerBest vals_l n start answer)) (PreH28 : (EnergyIntervalBest vals_l start ((start + n) - 1) (Znth ((((start * width) + start) + n) - 1) dp_l (0 : Int)))) (PreH29 : (((@Zlength Int) (beads_l)) = n)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH32 : forall (ev : (List Int)), forall (start_2 : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start_2)) ∧ (start_2 < n)) ∧ (EnergyIntervalPlan ev start_2 ((start_2 + n) - 1) energy)) -> (energy <= 2100000000))) ,
  ((( &( "value" ) )) # Int |->_)
  ** ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "start" ) )) # Int |-> (start))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def energyNecklace_safety_wit_51 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (start : Int) (value : Int) (answer : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start < n)) (PreH9 : (value = (Znth ((((start * width) + start) + n) - 1) dp_l (0 : Int)))) (PreH10 : ((0 : Int) <= value)) (PreH11 : (value <= 2100000000)) (PreH12 : ((0 : Int) <= answer)) (PreH13 : (answer <= 2100000000)) (PreH14 : (((@Zlength Int) (beads_l)) = n)) (PreH15 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH16 : (EnergyValsDuplicated beads_l vals_l n)) (PreH17 : ((0 : Int) <= total)) (PreH18 : (width = total)) (PreH19 : (((@Zlength Int) (vals_l)) = total)) (PreH20 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH21 : (1 <= (n + 1))) (PreH22 : (EnergyLengthsComplete vals_l dp_l width (n + 1))) (PreH23 : (EnergyIntervalBest vals_l start ((start + n) - 1) value)) (PreH24 : (EnergyValsDuplicated beads_l vals_l n)) (PreH25 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH26 : (width = total)) (PreH27 : ((0 : Int) <= (start + 1))) (PreH28 : ((start + 1) <= n)) (PreH29 : ((0 : Int) <= answer)) (PreH30 : (answer <= 2100000000)) (PreH31 : (EnergyAnswerBest vals_l n (start + 1) answer)) (PreH32 : (((@Zlength Int) (beads_l)) = n)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH35 : forall (ev : (List Int)), forall (start_2 : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start_2)) ∧ (start_2 < n)) ∧ (EnergyIntervalPlan ev start_2 ((start_2 + n) - 1) energy)) -> (energy <= 2100000000))) ,
  ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "start" ) )) # Int |-> (start))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ ((start + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (start + 1)) ”

noncomputable def energyNecklace_safety_wit_52 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (start : Int) (value : Int) (answer : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start < n)) (PreH9 : (value = (Znth ((((start * width) + start) + n) - 1) dp_l (0 : Int)))) (PreH10 : ((0 : Int) <= value)) (PreH11 : (value <= 2100000000)) (PreH12 : ((0 : Int) <= answer)) (PreH13 : (answer <= 2100000000)) (PreH14 : (((@Zlength Int) (beads_l)) = n)) (PreH15 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH16 : (EnergyValsDuplicated beads_l vals_l n)) (PreH17 : ((0 : Int) <= total)) (PreH18 : (width = total)) (PreH19 : (((@Zlength Int) (vals_l)) = total)) (PreH20 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH21 : (1 <= (n + 1))) (PreH22 : (EnergyLengthsComplete vals_l dp_l width (n + 1))) (PreH23 : (EnergyIntervalBest vals_l start ((start + n) - 1) value)) (PreH24 : (EnergyValsDuplicated beads_l vals_l n)) (PreH25 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH26 : (width = total)) (PreH27 : ((0 : Int) <= (start + 1))) (PreH28 : ((start + 1) <= n)) (PreH29 : ((0 : Int) <= answer)) (PreH30 : (answer <= 2100000000)) (PreH31 : (EnergyAnswerBest vals_l n (start + 1) answer)) (PreH32 : (((@Zlength Int) (beads_l)) = n)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH35 : forall (ev : (List Int)), forall (start_2 : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start_2)) ∧ (start_2 < n)) ∧ (EnergyIntervalPlan ev start_2 ((start_2 + n) - 1) energy)) -> (energy <= 2100000000))) ,
  ((( &( "beads" ) )) # Ptr |-> (beads))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "start" ) )) # Int |-> (start))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def energyNecklace_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (beads_l : (List Int)) (beads : Int) (n : Int) ,
forall (PreH1 : (4 <= n)) (PreH2 : (n <= 100)) (PreH3 : (((@Zlength Int) (beads_l)) = n)) (PreH4 : (((@Zlength Int) (beads_l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH7 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.undef_full ( &( "dp" ) ) 40000)
  ** (intArray.undef_full ( &( "vals" ) ) 200)
  ** (intArray.full beads n beads_l)
|--
  EX vals_l : (List Int),
  “ ((2 * n) = (2 * n)) ” &&
  “ ((2 * n) = (2 * n)) ” &&
  “ (4 <= n) ” &&
  “ (n <= 100) ” &&
  “ (8 <= (2 * n)) ” &&
  “ ((2 * n) <= 200) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ (((@Zlength Int) (vals_l)) = (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) ((0 : Int)) ((0 : Int)) (vals_l)) ((@sublist Int) ((0 : Int)) ((0 : Int)) (beads_l))) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l) ” &&
  “ forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000)) ”
  &&  (intArray.full beads n beads_l)
  ** (intArray.seg ( &( "vals" ) ) (0 : Int) (0 : Int) vals_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (0 : Int) (2 * n))
  ** (intArray.undef_full ( &( "dp" ) ) ((2 * n) * (2 * n)))
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
) ∨
(
forall (beads_l : (List Int)) (n : Int) ,
forall (PreH1 : (4 <= n)) (PreH2 : (n <= 100)) (PreH3 : (((@Zlength Int) (beads_l)) = n)) (PreH4 : (((@Zlength Int) (beads_l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH7 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.undef_full ( &( "dp" ) ) 40000)
  ** (intArray.undef_full ( &( "vals" ) ) 200)
|--
  “ ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) ((0 : Int)) ((0 : Int)) ((@List.nil Int))) ((@sublist Int) ((0 : Int)) ((0 : Int)) (beads_l))) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ”
  &&  (intArray.undef_seg ( &( "vals" ) ) (0 : Int) (2 * n))
  ** (intArray.undef_full ( &( "dp" ) ) ((2 * n) * (2 * n)))
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
)

noncomputable def energyNecklace_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (n : Int) ,
forall (PreH1 : (4 <= n)) (PreH2 : (n <= 100)) (PreH3 : (((@Zlength Int) (beads_l)) = n)) (PreH4 : (((@Zlength Int) (beads_l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH7 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.undef_full ( &( "dp" ) ) 40000)
  ** (intArray.undef_full ( &( "vals" ) ) 200)
|--
  “ ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) ((0 : Int)) ((0 : Int)) ((@List.nil Int))) ((@sublist Int) ((0 : Int)) ((0 : Int)) (beads_l))) ”

noncomputable def energyNecklace_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (n : Int) ,
forall (PreH1 : (4 <= n)) (PreH2 : (n <= 100)) (PreH3 : (((@Zlength Int) (beads_l)) = n)) (PreH4 : (((@Zlength Int) (beads_l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH7 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.undef_full ( &( "dp" ) ) 40000)
  ** (intArray.undef_full ( &( "vals" ) ) 200)
|--
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ”

noncomputable def energyNecklace_entail_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (n : Int) ,
forall (PreH1 : (4 <= n)) (PreH2 : (n <= 100)) (PreH3 : (((@Zlength Int) (beads_l)) = n)) (PreH4 : (((@Zlength Int) (beads_l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH7 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.undef_full ( &( "dp" ) ) 40000)
  ** (intArray.undef_full ( &( "vals" ) ) 200)
|--
  (intArray.undef_seg ( &( "vals" ) ) (0 : Int) (2 * n))
  ** (intArray.undef_full ( &( "dp" ) ) ((2 * n) * (2 * n)))
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)

noncomputable def energyNecklace_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (total : Int) (width : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Int) (beads_l)) = n)) (PreH9 : (((@Zlength Int) (vals_l)) = i)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) ((0 : Int)) (i) (vals_l)) ((@sublist Int) ((0 : Int)) (i) (beads_l)))) (PreH13 : (((@Zlength Int) (beads_l)) = n)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH16 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.seg ( &( "vals" ) ) (0 : Int) (i + 1) (vals_l ++ ((Znth i beads_l (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "vals" ) ) (i + 1) total)
  ** (intArray.full beads n beads_l)
  ** (intArray.undef_full ( &( "dp" ) ) (total * width))
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  EX vals_l_2 : (List Int),
  “ (total = (2 * n)) ” &&
  “ (width = total) ” &&
  “ (4 <= n) ” &&
  “ (n <= 100) ” &&
  “ (8 <= total) ” &&
  “ (total <= 200) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ (((@Zlength Int) (vals_l_2)) = (i + 1)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) ((0 : Int)) ((i + 1)) (vals_l_2)) ((@sublist Int) ((0 : Int)) ((i + 1)) (beads_l))) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l) ” &&
  “ forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000)) ”
  &&  (intArray.full beads n beads_l)
  ** (intArray.seg ( &( "vals" ) ) (0 : Int) (i + 1) vals_l_2)
  ** (intArray.undef_seg ( &( "vals" ) ) (i + 1) total)
  ** (intArray.undef_full ( &( "dp" ) ) (total * width))
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
) ∨
(
forall (beads_l : (List Int)) (n : Int) (vals_l : (List Int)) (total : Int) (width : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Int) (beads_l)) = n)) (PreH9 : (((@Zlength Int) (vals_l)) = i)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) ((0 : Int)) (i) (vals_l)) ((@sublist Int) ((0 : Int)) (i) (beads_l)))) (PreH13 : (((@Zlength Int) (beads_l)) = n)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH16 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  TT && emp 
|--
  “ ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) ((0 : Int)) ((i + 1)) ((vals_l ++ ((Znth i beads_l (0 : Int)) :: (@List.nil Int))))) ((@sublist Int) ((0 : Int)) ((i + 1)) (beads_l))) ” &&
  “ (((@Zlength Int) ((vals_l ++ ((Znth i beads_l (0 : Int)) :: (@List.nil Int))))) = (i + 1)) ”
  &&  emp
)

noncomputable def energyNecklace_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (n : Int) (vals_l : (List Int)) (total : Int) (width : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Int) (beads_l)) = n)) (PreH9 : (((@Zlength Int) (vals_l)) = i)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) ((0 : Int)) (i) (vals_l)) ((@sublist Int) ((0 : Int)) (i) (beads_l)))) (PreH13 : (((@Zlength Int) (beads_l)) = n)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH16 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) ((0 : Int)) ((i + 1)) ((vals_l ++ ((Znth i beads_l (0 : Int)) :: (@List.nil Int))))) ((@sublist Int) ((0 : Int)) ((i + 1)) (beads_l)))

noncomputable def energyNecklace_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (n : Int) (vals_l : (List Int)) (total : Int) (width : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Int) (beads_l)) = n)) (PreH9 : (((@Zlength Int) (vals_l)) = i)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) ((0 : Int)) (i) (vals_l)) ((@sublist Int) ((0 : Int)) (i) (beads_l)))) (PreH13 : (((@Zlength Int) (beads_l)) = n)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH16 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (((@Zlength Int) ((vals_l ++ ((Znth i beads_l (0 : Int)) :: (@List.nil Int))))) = (i + 1))

noncomputable def energyNecklace_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (total : Int) (width : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Int) (beads_l)) = n)) (PreH9 : (((@Zlength Int) (vals_l)) = i)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) ((0 : Int)) (i) (vals_l)) ((@sublist Int) ((0 : Int)) (i) (beads_l)))) (PreH13 : (((@Zlength Int) (beads_l)) = n)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH16 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.full beads n beads_l)
  ** (intArray.seg ( &( "vals" ) ) (0 : Int) i vals_l)
  ** (intArray.undef_seg ( &( "vals" ) ) i total)
  ** (intArray.undef_full ( &( "dp" ) ) (total * width))
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  EX vals_l_2 : (List Int),
  “ (total = (2 * n)) ” &&
  “ (width = total) ” &&
  “ (4 <= n) ” &&
  “ (n <= 100) ” &&
  “ (8 <= total) ” &&
  “ (total <= 200) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ (((@Zlength Int) (vals_l_2)) = (n + (0 : Int))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) ((0 : Int)) (n) (vals_l_2)) ((@sublist Int) ((0 : Int)) (n) (beads_l))) ” &&
  “ ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) (n) ((n + (0 : Int))) (vals_l_2)) ((@sublist Int) ((0 : Int)) ((0 : Int)) (beads_l))) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l) ” &&
  “ forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000)) ”
  &&  (intArray.full beads n beads_l)
  ** (intArray.seg ( &( "vals" ) ) (0 : Int) (n + (0 : Int)) vals_l_2)
  ** (intArray.undef_seg ( &( "vals" ) ) (n + (0 : Int)) total)
  ** (intArray.undef_full ( &( "dp" ) ) (total * width))
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
) ∨
(
forall (beads_l : (List Int)) (n : Int) (vals_l : (List Int)) (total : Int) (width : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Int) (beads_l)) = n)) (PreH9 : (((@Zlength Int) (vals_l)) = i)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) ((0 : Int)) (i) (vals_l)) ((@sublist Int) ((0 : Int)) (i) (beads_l)))) (PreH13 : (((@Zlength Int) (beads_l)) = n)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH16 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.seg ( &( "vals" ) ) (0 : Int) i vals_l)
|--
  EX vals_l_2 : (List Int),
  “ (total = (2 * n)) ” &&
  “ (width = total) ” &&
  “ (4 <= n) ” &&
  “ (n <= 100) ” &&
  “ (8 <= total) ” &&
  “ (total <= 200) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ (((@Zlength Int) (vals_l_2)) = (n + (0 : Int))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) ((0 : Int)) (n) (vals_l_2)) ((@sublist Int) ((0 : Int)) (n) (beads_l))) ” &&
  “ ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) (n) ((n + (0 : Int))) (vals_l_2)) ((@sublist Int) ((0 : Int)) ((0 : Int)) (beads_l))) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l) ” &&
  “ forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000)) ”
  &&  (intArray.seg ( &( "vals" ) ) (0 : Int) (n + (0 : Int)) vals_l_2)
)

noncomputable def energyNecklace_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (total : Int) (width : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Int) (beads_l)) = n)) (PreH9 : (((@Zlength Int) (vals_l)) = (n + i))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) ((0 : Int)) (n) (vals_l)) ((@sublist Int) ((0 : Int)) (n) (beads_l)))) (PreH13 : ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) (n) ((n + i)) (vals_l)) ((@sublist Int) ((0 : Int)) (i) (beads_l)))) (PreH14 : (((@Zlength Int) (beads_l)) = n)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH17 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.seg ( &( "vals" ) ) (0 : Int) ((n + i) + 1) (vals_l ++ ((Znth i beads_l (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "vals" ) ) ((n + i) + 1) total)
  ** (intArray.full beads n beads_l)
  ** (intArray.undef_full ( &( "dp" ) ) (total * width))
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  EX vals_l_2 : (List Int),
  “ (total = (2 * n)) ” &&
  “ (width = total) ” &&
  “ (4 <= n) ” &&
  “ (n <= 100) ” &&
  “ (8 <= total) ” &&
  “ (total <= 200) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ (((@Zlength Int) (vals_l_2)) = (n + (i + 1))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) ((0 : Int)) (n) (vals_l_2)) ((@sublist Int) ((0 : Int)) (n) (beads_l))) ” &&
  “ ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) (n) ((n + (i + 1))) (vals_l_2)) ((@sublist Int) ((0 : Int)) ((i + 1)) (beads_l))) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l) ” &&
  “ forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000)) ”
  &&  (intArray.full beads n beads_l)
  ** (intArray.seg ( &( "vals" ) ) (0 : Int) (n + (i + 1)) vals_l_2)
  ** (intArray.undef_seg ( &( "vals" ) ) (n + (i + 1)) total)
  ** (intArray.undef_full ( &( "dp" ) ) (total * width))
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
) ∨
(
forall (beads_l : (List Int)) (n : Int) (vals_l : (List Int)) (total : Int) (width : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Int) (beads_l)) = n)) (PreH9 : (((@Zlength Int) (vals_l)) = (n + i))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) ((0 : Int)) (n) (vals_l)) ((@sublist Int) ((0 : Int)) (n) (beads_l)))) (PreH13 : ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) (n) ((n + i)) (vals_l)) ((@sublist Int) ((0 : Int)) (i) (beads_l)))) (PreH14 : (((@Zlength Int) (beads_l)) = n)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH17 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.seg ( &( "vals" ) ) (0 : Int) ((n + i) + 1) (vals_l ++ ((Znth i beads_l (0 : Int)) :: (@List.nil Int))))
|--
  EX vals_l_2 : (List Int),
  “ (total = (2 * n)) ” &&
  “ (width = total) ” &&
  “ (4 <= n) ” &&
  “ (n <= 100) ” &&
  “ (8 <= total) ” &&
  “ (total <= 200) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ (((@Zlength Int) (vals_l_2)) = (n + (i + 1))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) ((0 : Int)) (n) (vals_l_2)) ((@sublist Int) ((0 : Int)) (n) (beads_l))) ” &&
  “ ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) (n) ((n + (i + 1))) (vals_l_2)) ((@sublist Int) ((0 : Int)) ((i + 1)) (beads_l))) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l) ” &&
  “ forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000)) ”
  &&  (intArray.seg ( &( "vals" ) ) (0 : Int) (n + (i + 1)) vals_l_2)
)

noncomputable def energyNecklace_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (total : Int) (width : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Int) (beads_l)) = n)) (PreH9 : (((@Zlength Int) (vals_l)) = (n + i))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) ((0 : Int)) (n) (vals_l)) ((@sublist Int) ((0 : Int)) (n) (beads_l)))) (PreH13 : ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) (n) ((n + i)) (vals_l)) ((@sublist Int) ((0 : Int)) (i) (beads_l)))) (PreH14 : (((@Zlength Int) (beads_l)) = n)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH17 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.full beads n beads_l)
  ** (intArray.seg ( &( "vals" ) ) (0 : Int) (n + i) vals_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (n + i) total)
  ** (intArray.undef_full ( &( "dp" ) ) (total * width))
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  EX vals_l_2 : (List Int), EX dp_l : (List Int),
  “ (total = (2 * n)) ” &&
  “ (width = total) ” &&
  “ (4 <= n) ” &&
  “ (n <= 100) ” &&
  “ (8 <= total) ” &&
  “ (total <= 200) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l)) = (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (total * width)) ” &&
  “ ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l) ” &&
  “ (EnergyValsDuplicated beads_l vals_l_2 n) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l) ” &&
  “ forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000)) ”
  &&  (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l_2)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (0 : Int) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (0 : Int) (total * width))
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
) ∨
(
forall (beads_l : (List Int)) (n : Int) (vals_l : (List Int)) (total : Int) (width : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Int) (beads_l)) = n)) (PreH9 : (((@Zlength Int) (vals_l)) = (n + i))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) ((0 : Int)) (n) (vals_l)) ((@sublist Int) ((0 : Int)) (n) (beads_l)))) (PreH13 : ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) (n) ((n + i)) (vals_l)) ((@sublist Int) ((0 : Int)) (i) (beads_l)))) (PreH14 : (((@Zlength Int) (beads_l)) = n)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH17 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  TT && emp 
|--
  “ (EnergyValsDuplicated beads_l vals_l n) ” &&
  “ ((@Forall Int) ((@Eq Int) ((0 : Int))) (@List.nil Int)) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ”
  &&  emp
)

noncomputable def energyNecklace_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (n : Int) (vals_l : (List Int)) (total : Int) (width : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Int) (beads_l)) = n)) (PreH9 : (((@Zlength Int) (vals_l)) = (n + i))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) ((0 : Int)) (n) (vals_l)) ((@sublist Int) ((0 : Int)) (n) (beads_l)))) (PreH13 : ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) (n) ((n + i)) (vals_l)) ((@sublist Int) ((0 : Int)) (i) (beads_l)))) (PreH14 : (((@Zlength Int) (beads_l)) = n)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH17 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (EnergyValsDuplicated beads_l vals_l n)

noncomputable def energyNecklace_entail_wit_5_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (n : Int) (vals_l : (List Int)) (total : Int) (width : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Int) (beads_l)) = n)) (PreH9 : (((@Zlength Int) (vals_l)) = (n + i))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) ((0 : Int)) (n) (vals_l)) ((@sublist Int) ((0 : Int)) (n) (beads_l)))) (PreH13 : ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) (n) ((n + i)) (vals_l)) ((@sublist Int) ((0 : Int)) (i) (beads_l)))) (PreH14 : (((@Zlength Int) (beads_l)) = n)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH17 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  ((@Forall Int) ((@Eq Int) ((0 : Int))) (@List.nil Int))

noncomputable def energyNecklace_entail_wit_5_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (n : Int) (vals_l : (List Int)) (total : Int) (width : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Int) (beads_l)) = n)) (PreH9 : (((@Zlength Int) (vals_l)) = (n + i))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) ((0 : Int)) (n) (vals_l)) ((@sublist Int) ((0 : Int)) (n) (beads_l)))) (PreH13 : ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) (n) ((n + i)) (vals_l)) ((@sublist Int) ((0 : Int)) (i) (beads_l)))) (PreH14 : (((@Zlength Int) (beads_l)) = n)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH17 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (((@Zlength Int) ((@List.nil Int))) = (0 : Int))

noncomputable def energyNecklace_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (i : Int) ,
forall (PreH1 : (i < (total * width))) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Int) (beads_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = i)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= (total * width))) (PreH12 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH13 : (EnergyValsDuplicated beads_l vals_l n)) (PreH14 : (((@Zlength Int) (beads_l)) = n)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH17 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) (dp_l ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) (total * width))
  ** (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  EX vals_l_2 : (List Int), EX dp_l_2 : (List Int),
  “ (total = (2 * n)) ” &&
  “ (width = total) ” &&
  “ (4 <= n) ” &&
  “ (n <= 100) ” &&
  “ (8 <= total) ” &&
  “ (total <= 200) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l_2)) = (i + 1)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (total * width)) ” &&
  “ ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l_2) ” &&
  “ (EnergyValsDuplicated beads_l vals_l_2 n) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l) ” &&
  “ forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000)) ”
  &&  (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l_2)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) dp_l_2)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) (total * width))
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
) ∨
(
forall (beads_l : (List Int)) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (i : Int) ,
forall (PreH1 : (i < (total * width))) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Int) (beads_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = i)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= (total * width))) (PreH12 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH13 : (EnergyValsDuplicated beads_l vals_l n)) (PreH14 : (((@Zlength Int) (beads_l)) = n)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH17 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  TT && emp 
|--
  “ ((@Forall Int) ((@Eq Int) ((0 : Int))) (dp_l ++ ((0 : Int) :: (@List.nil Int)))) ” &&
  “ (((@Zlength Int) ((dp_l ++ ((0 : Int) :: (@List.nil Int))))) = (i + 1)) ”
  &&  emp
)

noncomputable def energyNecklace_entail_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (i : Int) ,
forall (PreH1 : (i < (total * width))) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Int) (beads_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = i)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= (total * width))) (PreH12 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH13 : (EnergyValsDuplicated beads_l vals_l n)) (PreH14 : (((@Zlength Int) (beads_l)) = n)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH17 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  ((@Forall Int) ((@Eq Int) ((0 : Int))) (dp_l ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def energyNecklace_entail_wit_6_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (i : Int) ,
forall (PreH1 : (i < (total * width))) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Int) (beads_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = i)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= (total * width))) (PreH12 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH13 : (EnergyValsDuplicated beads_l vals_l n)) (PreH14 : (((@Zlength Int) (beads_l)) = n)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH17 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (((@Zlength Int) ((dp_l ++ ((0 : Int) :: (@List.nil Int))))) = (i + 1))

noncomputable def energyNecklace_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (i : Int) ,
forall (PreH1 : (i >= (total * width))) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Int) (beads_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = i)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= (total * width))) (PreH12 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH13 : (EnergyValsDuplicated beads_l vals_l n)) (PreH14 : (((@Zlength Int) (beads_l)) = n)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH17 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) i dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) i (total * width))
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  EX vals_l_2 : (List Int), EX dp_l_2 : (List Int),
  “ (total = (2 * n)) ” &&
  “ (width = total) ” &&
  “ (4 <= n) ” &&
  “ (n <= 100) ” &&
  “ (8 <= total) ” &&
  “ (total <= 200) ” &&
  “ (2 <= 2) ” &&
  “ (2 <= (n + 1)) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l_2)) = (total * width)) ” &&
  “ (EnergyValsDuplicated beads_l vals_l_2 n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (width = total) ” &&
  “ (((@Zlength Int) (vals_l_2)) = total) ” &&
  “ (((@Zlength Int) (dp_l_2)) = (total * width)) ” &&
  “ (1 <= 2) ” &&
  “ (EnergyLengthsComplete vals_l_2 dp_l_2 width 2) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l) ” &&
  “ forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000)) ”
  &&  (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l_2)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l_2)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
) ∨
(
forall (beads_l : (List Int)) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (i : Int) ,
forall (PreH1 : (i >= (total * width))) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Int) (beads_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = i)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= (total * width))) (PreH12 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH13 : (EnergyValsDuplicated beads_l vals_l n)) (PreH14 : (((@Zlength Int) (beads_l)) = n)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH17 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  TT && emp 
|--
  “ (EnergyLengthsComplete vals_l dp_l total 2) ” &&
  “ (((@Zlength Int) (vals_l)) = (2 * n)) ”
  &&  emp
)

noncomputable def energyNecklace_entail_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (i : Int) ,
forall (PreH1 : (i >= (total * width))) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Int) (beads_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = i)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= (total * width))) (PreH12 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH13 : (EnergyValsDuplicated beads_l vals_l n)) (PreH14 : (((@Zlength Int) (beads_l)) = n)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH17 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (EnergyLengthsComplete vals_l dp_l total 2)

noncomputable def energyNecklace_entail_wit_7_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (i : Int) ,
forall (PreH1 : (i >= (total * width))) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Int) (beads_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = i)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= (total * width))) (PreH12 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH13 : (EnergyValsDuplicated beads_l vals_l n)) (PreH14 : (((@Zlength Int) (beads_l)) = n)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH17 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (((@Zlength Int) (vals_l)) = (2 * n))

noncomputable def energyNecklace_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) ,
forall (PreH1 : (len <= n)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= (n + 1))) (PreH10 : (((@Zlength Int) (beads_l)) = n)) (PreH11 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH12 : (EnergyValsDuplicated beads_l vals_l n)) (PreH13 : ((0 : Int) <= total)) (PreH14 : (width = total)) (PreH15 : (((@Zlength Int) (vals_l)) = total)) (PreH16 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH17 : (1 <= len)) (PreH18 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH19 : (((@Zlength Int) (beads_l)) = n)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH22 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  EX vals_l_2 : (List Int), EX dp_l_2 : (List Int),
  “ (total = (2 * n)) ” &&
  “ (width = total) ” &&
  “ (4 <= n) ” &&
  “ (n <= 100) ” &&
  “ (8 <= total) ” &&
  “ (total <= 200) ” &&
  “ (2 <= len) ” &&
  “ (len <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (total - len)) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l_2)) = (total * width)) ” &&
  “ (EnergyValsDuplicated beads_l vals_l_2 n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (width = total) ” &&
  “ (((@Zlength Int) (vals_l_2)) = total) ” &&
  “ (((@Zlength Int) (dp_l_2)) = (total * width)) ” &&
  “ (1 <= len) ” &&
  “ (EnergyLengthsComplete vals_l_2 dp_l_2 width len) ” &&
  “ (2 <= len) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ (EnergyLeftComplete vals_l_2 dp_l_2 width len (0 : Int)) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l) ” &&
  “ forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000)) ”
  &&  (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l_2)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l_2)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
) ∨
(
forall (beads_l : (List Int)) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) ,
forall (PreH1 : (len <= n)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= (n + 1))) (PreH10 : (((@Zlength Int) (beads_l)) = n)) (PreH11 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH12 : (EnergyValsDuplicated beads_l vals_l n)) (PreH13 : ((0 : Int) <= total)) (PreH14 : (width = total)) (PreH15 : (((@Zlength Int) (vals_l)) = total)) (PreH16 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH17 : (1 <= len)) (PreH18 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH19 : (((@Zlength Int) (beads_l)) = n)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH22 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  TT && emp 
|--
  “ (EnergyLeftComplete vals_l dp_l total len (0 : Int)) ”
  &&  emp
)

noncomputable def energyNecklace_entail_wit_8_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) ,
forall (PreH1 : (len <= n)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= (n + 1))) (PreH10 : (((@Zlength Int) (beads_l)) = n)) (PreH11 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH12 : (EnergyValsDuplicated beads_l vals_l n)) (PreH13 : ((0 : Int) <= total)) (PreH14 : (width = total)) (PreH15 : (((@Zlength Int) (vals_l)) = total)) (PreH16 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH17 : (1 <= len)) (PreH18 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH19 : (((@Zlength Int) (beads_l)) = n)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH22 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (EnergyLeftComplete vals_l dp_l total len (0 : Int))

noncomputable def energyNecklace_entail_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) ,
forall (PreH1 : (left < (total - len))) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= (total - len))) (PreH12 : (((@Zlength Int) (beads_l)) = n)) (PreH13 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH14 : (EnergyValsDuplicated beads_l vals_l n)) (PreH15 : ((0 : Int) <= total)) (PreH16 : (width = total)) (PreH17 : (((@Zlength Int) (vals_l)) = total)) (PreH18 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH19 : (1 <= len)) (PreH20 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH21 : (2 <= len)) (PreH22 : ((0 : Int) <= left)) (PreH23 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH24 : (((@Zlength Int) (beads_l)) = n)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH27 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  EX vals_l_2 : (List Int), EX dp_l_2 : (List Int),
  “ (total = (2 * n)) ” &&
  “ (width = total) ” &&
  “ (4 <= n) ” &&
  “ (n <= 100) ” &&
  “ (8 <= total) ” &&
  “ (total <= 200) ” &&
  “ (2 <= len) ” &&
  “ (len <= n) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < (total - len)) ” &&
  “ (((left + len) - 1) = ((left + len) - 1)) ” &&
  “ (left < ((left + len) - 1)) ” &&
  “ ((0 : Int) <= ((left + len) - 1)) ” &&
  “ (((left + len) - 1) < total) ” &&
  “ ((((left + len) - 1) + 1) < total) ” &&
  “ (left <= left) ” &&
  “ (left <= ((left + len) - 1)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 2100000000) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l_2)) = (total * width)) ” &&
  “ (EnergyValsDuplicated beads_l vals_l_2 n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (width = total) ” &&
  “ (((@Zlength Int) (vals_l_2)) = total) ” &&
  “ (((@Zlength Int) (dp_l_2)) = (total * width)) ” &&
  “ (1 <= len) ” &&
  “ (EnergyLengthsComplete vals_l_2 dp_l_2 width len) ” &&
  “ (2 <= len) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (EnergyLeftComplete vals_l_2 dp_l_2 width len left) ” &&
  “ ((left + len) <= total) ” &&
  “ (left <= left) ” &&
  “ (left <= ((left + len) - 1)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 2100000000) ” &&
  “ (EnergySplitBest vals_l_2 dp_l_2 width len left left (0 : Int)) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l) ” &&
  “ forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000)) ”
  &&  (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l_2)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l_2)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
) ∨
(
forall (beads_l : (List Int)) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) ,
forall (PreH1 : (left < (total - len))) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= (total - len))) (PreH12 : (((@Zlength Int) (beads_l)) = n)) (PreH13 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH14 : (EnergyValsDuplicated beads_l vals_l n)) (PreH15 : ((0 : Int) <= total)) (PreH16 : (width = total)) (PreH17 : (((@Zlength Int) (vals_l)) = total)) (PreH18 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH19 : (1 <= len)) (PreH20 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH21 : (2 <= len)) (PreH22 : ((0 : Int) <= left)) (PreH23 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH24 : (((@Zlength Int) (beads_l)) = n)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH27 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  TT && emp 
|--
  “ (EnergySplitBest vals_l dp_l total len left left (0 : Int)) ”
  &&  emp
)

noncomputable def energyNecklace_entail_wit_9_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) ,
forall (PreH1 : (left < (total - len))) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= (total - len))) (PreH12 : (((@Zlength Int) (beads_l)) = n)) (PreH13 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH14 : (EnergyValsDuplicated beads_l vals_l n)) (PreH15 : ((0 : Int) <= total)) (PreH16 : (width = total)) (PreH17 : (((@Zlength Int) (vals_l)) = total)) (PreH18 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH19 : (1 <= len)) (PreH20 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH21 : (2 <= len)) (PreH22 : ((0 : Int) <= left)) (PreH23 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH24 : (((@Zlength Int) (beads_l)) = n)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH27 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (EnergySplitBest vals_l dp_l total len left left (0 : Int))

noncomputable def energyNecklace_entail_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (split < right)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left < (total - len))) (PreH12 : (right = ((left + len) - 1))) (PreH13 : (left < right)) (PreH14 : ((0 : Int) <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1) < total)) (PreH17 : (left <= split)) (PreH18 : (split <= right)) (PreH19 : ((0 : Int) <= best)) (PreH20 : (best <= 2100000000)) (PreH21 : (((@Zlength Int) (beads_l)) = n)) (PreH22 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH23 : (EnergyValsDuplicated beads_l vals_l n)) (PreH24 : ((0 : Int) <= total)) (PreH25 : (width = total)) (PreH26 : (((@Zlength Int) (vals_l)) = total)) (PreH27 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH28 : (1 <= len)) (PreH29 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH30 : (2 <= len)) (PreH31 : ((0 : Int) <= left)) (PreH32 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH33 : ((left + len) <= total)) (PreH34 : (left <= split)) (PreH35 : (split <= ((left + len) - 1))) (PreH36 : ((0 : Int) <= best)) (PreH37 : (best <= 2100000000)) (PreH38 : (EnergySplitBest vals_l dp_l width len left split best)) (PreH39 : (((@Zlength Int) (beads_l)) = n)) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH41 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH42 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  EX vals_l_2 : (List Int), EX dp_l_2 : (List Int),
  “ (total = (2 * n)) ” &&
  “ (width = total) ” &&
  “ (4 <= n) ” &&
  “ (n <= 100) ” &&
  “ (8 <= total) ” &&
  “ (total <= 200) ” &&
  “ (2 <= len) ” &&
  “ (len <= n) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < (total - len)) ” &&
  “ (right = ((left + len) - 1)) ” &&
  “ (left <= split) ” &&
  “ (split < right) ” &&
  “ ((0 : Int) <= right) ” &&
  “ (right < total) ” &&
  “ ((right + 1) < total) ” &&
  “ ((0 : Int) <= ((left * width) + split)) ” &&
  “ (((left * width) + split) < (total * width)) ” &&
  “ ((0 : Int) <= (((split + 1) * width) + right)) ” &&
  “ ((((split + 1) * width) + right) < (total * width)) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < total) ” &&
  “ ((0 : Int) <= (split + 1)) ” &&
  “ ((split + 1) < total) ” &&
  “ ((0 : Int) <= (right + 1)) ” &&
  “ ((right + 1) < total) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l_2)) = (total * width)) ” &&
  “ (EnergyValsDuplicated beads_l vals_l_2 n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (width = total) ” &&
  “ (((@Zlength Int) (vals_l_2)) = total) ” &&
  “ (((@Zlength Int) (dp_l_2)) = (total * width)) ” &&
  “ (1 <= len) ” &&
  “ (EnergyLengthsComplete vals_l_2 dp_l_2 width len) ” &&
  “ (2 <= len) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (EnergyLeftComplete vals_l_2 dp_l_2 width len left) ” &&
  “ ((left + len) <= total) ” &&
  “ (left <= split) ” &&
  “ (split <= ((left + len) - 1)) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 2100000000) ” &&
  “ (EnergySplitBest vals_l_2 dp_l_2 width len left split best) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l) ” &&
  “ forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000)) ”
  &&  (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l_2)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l_2)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
) ∨
(
forall (beads_l : (List Int)) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (split < right)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left < (total - len))) (PreH12 : (right = ((left + len) - 1))) (PreH13 : (left < right)) (PreH14 : ((0 : Int) <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1) < total)) (PreH17 : (left <= split)) (PreH18 : (split <= right)) (PreH19 : ((0 : Int) <= best)) (PreH20 : (best <= 2100000000)) (PreH21 : (((@Zlength Int) (beads_l)) = n)) (PreH22 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH23 : (EnergyValsDuplicated beads_l vals_l n)) (PreH24 : ((0 : Int) <= total)) (PreH25 : (width = total)) (PreH26 : (((@Zlength Int) (vals_l)) = total)) (PreH27 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH28 : (1 <= len)) (PreH29 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH30 : (2 <= len)) (PreH31 : ((0 : Int) <= left)) (PreH32 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH33 : ((left + len) <= total)) (PreH34 : (left <= split)) (PreH35 : (split <= ((left + len) - 1))) (PreH36 : ((0 : Int) <= best)) (PreH37 : (best <= 2100000000)) (PreH38 : (EnergySplitBest vals_l dp_l width len left split best)) (PreH39 : (((@Zlength Int) (beads_l)) = n)) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH41 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH42 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  TT && emp 
|--
  “ ((((split + 1) * total) + ((left + len) - 1)) < ((2 * n) * total)) ” &&
  “ (((left * total) + split) < ((2 * n) * total)) ”
  &&  emp
)

noncomputable def energyNecklace_entail_wit_10_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (split < right)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left < (total - len))) (PreH12 : (right = ((left + len) - 1))) (PreH13 : (left < right)) (PreH14 : ((0 : Int) <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1) < total)) (PreH17 : (left <= split)) (PreH18 : (split <= right)) (PreH19 : ((0 : Int) <= best)) (PreH20 : (best <= 2100000000)) (PreH21 : (((@Zlength Int) (beads_l)) = n)) (PreH22 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH23 : (EnergyValsDuplicated beads_l vals_l n)) (PreH24 : ((0 : Int) <= total)) (PreH25 : (width = total)) (PreH26 : (((@Zlength Int) (vals_l)) = total)) (PreH27 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH28 : (1 <= len)) (PreH29 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH30 : (2 <= len)) (PreH31 : ((0 : Int) <= left)) (PreH32 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH33 : ((left + len) <= total)) (PreH34 : (left <= split)) (PreH35 : (split <= ((left + len) - 1))) (PreH36 : ((0 : Int) <= best)) (PreH37 : (best <= 2100000000)) (PreH38 : (EnergySplitBest vals_l dp_l width len left split best)) (PreH39 : (((@Zlength Int) (beads_l)) = n)) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH41 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH42 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  ((((split + 1) * total) + ((left + len) - 1)) < ((2 * n) * total))

noncomputable def energyNecklace_entail_wit_10_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (split < right)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left < (total - len))) (PreH12 : (right = ((left + len) - 1))) (PreH13 : (left < right)) (PreH14 : ((0 : Int) <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1) < total)) (PreH17 : (left <= split)) (PreH18 : (split <= right)) (PreH19 : ((0 : Int) <= best)) (PreH20 : (best <= 2100000000)) (PreH21 : (((@Zlength Int) (beads_l)) = n)) (PreH22 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH23 : (EnergyValsDuplicated beads_l vals_l n)) (PreH24 : ((0 : Int) <= total)) (PreH25 : (width = total)) (PreH26 : (((@Zlength Int) (vals_l)) = total)) (PreH27 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH28 : (1 <= len)) (PreH29 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH30 : (2 <= len)) (PreH31 : ((0 : Int) <= left)) (PreH32 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH33 : ((left + len) <= total)) (PreH34 : (left <= split)) (PreH35 : (split <= ((left + len) - 1))) (PreH36 : ((0 : Int) <= best)) (PreH37 : (best <= 2100000000)) (PreH38 : (EnergySplitBest vals_l dp_l width len left split best)) (PreH39 : (((@Zlength Int) (beads_l)) = n)) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH41 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH42 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (((left * total) + split) < ((2 * n) * total))

noncomputable def energyNecklace_entail_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left < (total - len))) (PreH11 : (right = ((left + len) - 1))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : ((0 : Int) <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1) < total)) (PreH17 : ((0 : Int) <= ((left * width) + split))) (PreH18 : (((left * width) + split) < (total * width))) (PreH19 : ((0 : Int) <= (((split + 1) * width) + right))) (PreH20 : ((((split + 1) * width) + right) < (total * width))) (PreH21 : ((0 : Int) <= left)) (PreH22 : (left < total)) (PreH23 : ((0 : Int) <= (split + 1))) (PreH24 : ((split + 1) < total)) (PreH25 : ((0 : Int) <= (right + 1))) (PreH26 : ((right + 1) < total)) (PreH27 : (((@Zlength Int) (beads_l)) = n)) (PreH28 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n)) (PreH30 : ((0 : Int) <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Int) (vals_l)) = total)) (PreH33 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH36 : (2 <= len)) (PreH37 : ((0 : Int) <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH39 : ((left + len) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len) - 1))) (PreH42 : ((0 : Int) <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best)) (PreH45 : (((@Zlength Int) (beads_l)) = n)) (PreH46 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH47 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH48 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** (intArray.full beads n beads_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  EX vals_l_2 : (List Int), EX dp_l_2 : (List Int),
  “ (total = (2 * n)) ” &&
  “ (width = total) ” &&
  “ (4 <= n) ” &&
  “ (n <= 100) ” &&
  “ (8 <= total) ” &&
  “ (total <= 200) ” &&
  “ (2 <= len) ” &&
  “ (len <= n) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < (total - len)) ” &&
  “ (right = ((left + len) - 1)) ” &&
  “ (left <= split) ” &&
  “ (split < right) ” &&
  “ ((0 : Int) <= right) ” &&
  “ (right < total) ” &&
  “ ((right + 1) < total) ” &&
  “ ((Znth ((left * width) + split) dp_l (0 : Int)) = (Znth ((left * width) + split) dp_l_2 (0 : Int))) ” &&
  “ ((Znth (((split + 1) * width) + right) dp_l (0 : Int)) = (Znth (((split + 1) * width) + right) dp_l_2 (0 : Int))) ” &&
  “ ((((Znth left vals_l (0 : Int)) * (Znth (split + 1) vals_l (0 : Int))) * (Znth (right + 1) vals_l (0 : Int))) = (((Znth left vals_l_2 (0 : Int)) * (Znth (split + 1) vals_l_2 (0 : Int))) * (Znth (right + 1) vals_l_2 (0 : Int)))) ” &&
  “ ((((Znth ((left * width) + split) dp_l (0 : Int)) + (Znth (((split + 1) * width) + right) dp_l (0 : Int))) + (((Znth left vals_l (0 : Int)) * (Znth (split + 1) vals_l (0 : Int))) * (Znth (right + 1) vals_l (0 : Int)))) = (((Znth ((left * width) + split) dp_l (0 : Int)) + (Znth (((split + 1) * width) + right) dp_l (0 : Int))) + (((Znth left vals_l (0 : Int)) * (Znth (split + 1) vals_l (0 : Int))) * (Znth (right + 1) vals_l (0 : Int))))) ” &&
  “ ((0 : Int) <= (((Znth ((left * width) + split) dp_l (0 : Int)) + (Znth (((split + 1) * width) + right) dp_l (0 : Int))) + (((Znth left vals_l (0 : Int)) * (Znth (split + 1) vals_l (0 : Int))) * (Znth (right + 1) vals_l (0 : Int))))) ” &&
  “ ((((Znth ((left * width) + split) dp_l (0 : Int)) + (Znth (((split + 1) * width) + right) dp_l (0 : Int))) + (((Znth left vals_l (0 : Int)) * (Znth (split + 1) vals_l (0 : Int))) * (Znth (right + 1) vals_l (0 : Int)))) <= 2100000000) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l_2)) = (total * width)) ” &&
  “ (EnergyValsDuplicated beads_l vals_l_2 n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (width = total) ” &&
  “ (((@Zlength Int) (vals_l_2)) = total) ” &&
  “ (((@Zlength Int) (dp_l_2)) = (total * width)) ” &&
  “ (1 <= len) ” &&
  “ (EnergyLengthsComplete vals_l_2 dp_l_2 width len) ” &&
  “ (2 <= len) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (EnergyLeftComplete vals_l_2 dp_l_2 width len left) ” &&
  “ ((left + len) <= total) ” &&
  “ (left <= split) ” &&
  “ (split <= ((left + len) - 1)) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 2100000000) ” &&
  “ (EnergySplitBest vals_l_2 dp_l_2 width len left split best) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l) ” &&
  “ forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000)) ”
  &&  (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l_2)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l_2)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
) ∨
(
forall (beads_l : (List Int)) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left < (total - len))) (PreH11 : (right = ((left + len) - 1))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : ((0 : Int) <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1) < total)) (PreH17 : ((0 : Int) <= ((left * width) + split))) (PreH18 : (((left * width) + split) < (total * width))) (PreH19 : ((0 : Int) <= (((split + 1) * width) + right))) (PreH20 : ((((split + 1) * width) + right) < (total * width))) (PreH21 : ((0 : Int) <= left)) (PreH22 : (left < total)) (PreH23 : ((0 : Int) <= (split + 1))) (PreH24 : ((split + 1) < total)) (PreH25 : ((0 : Int) <= (right + 1))) (PreH26 : ((right + 1) < total)) (PreH27 : (((@Zlength Int) (beads_l)) = n)) (PreH28 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n)) (PreH30 : ((0 : Int) <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Int) (vals_l)) = total)) (PreH33 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH36 : (2 <= len)) (PreH37 : ((0 : Int) <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH39 : ((left + len) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len) - 1))) (PreH42 : ((0 : Int) <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best)) (PreH45 : (((@Zlength Int) (beads_l)) = n)) (PreH46 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH47 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH48 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  TT && emp 
|--
  “ ((((Znth ((left * total) + split) dp_l (0 : Int)) + (Znth (((split + 1) * total) + ((left + len) - 1)) dp_l (0 : Int))) + (((Znth left vals_l (0 : Int)) * (Znth (split + 1) vals_l (0 : Int))) * (Znth (((left + len) - 1) + 1) vals_l (0 : Int)))) <= 2100000000) ” &&
  “ ((0 : Int) <= (((Znth ((left * total) + split) dp_l (0 : Int)) + (Znth (((split + 1) * total) + ((left + len) - 1)) dp_l (0 : Int))) + (((Znth left vals_l (0 : Int)) * (Znth (split + 1) vals_l (0 : Int))) * (Znth (((left + len) - 1) + 1) vals_l (0 : Int))))) ”
  &&  emp
)

noncomputable def energyNecklace_entail_wit_11_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left < (total - len))) (PreH11 : (right = ((left + len) - 1))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : ((0 : Int) <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1) < total)) (PreH17 : ((0 : Int) <= ((left * width) + split))) (PreH18 : (((left * width) + split) < (total * width))) (PreH19 : ((0 : Int) <= (((split + 1) * width) + right))) (PreH20 : ((((split + 1) * width) + right) < (total * width))) (PreH21 : ((0 : Int) <= left)) (PreH22 : (left < total)) (PreH23 : ((0 : Int) <= (split + 1))) (PreH24 : ((split + 1) < total)) (PreH25 : ((0 : Int) <= (right + 1))) (PreH26 : ((right + 1) < total)) (PreH27 : (((@Zlength Int) (beads_l)) = n)) (PreH28 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n)) (PreH30 : ((0 : Int) <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Int) (vals_l)) = total)) (PreH33 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH36 : (2 <= len)) (PreH37 : ((0 : Int) <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH39 : ((left + len) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len) - 1))) (PreH42 : ((0 : Int) <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best)) (PreH45 : (((@Zlength Int) (beads_l)) = n)) (PreH46 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH47 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH48 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  ((((Znth ((left * total) + split) dp_l (0 : Int)) + (Znth (((split + 1) * total) + ((left + len) - 1)) dp_l (0 : Int))) + (((Znth left vals_l (0 : Int)) * (Znth (split + 1) vals_l (0 : Int))) * (Znth (((left + len) - 1) + 1) vals_l (0 : Int)))) <= 2100000000)

noncomputable def energyNecklace_entail_wit_11_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left < (total - len))) (PreH11 : (right = ((left + len) - 1))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : ((0 : Int) <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1) < total)) (PreH17 : ((0 : Int) <= ((left * width) + split))) (PreH18 : (((left * width) + split) < (total * width))) (PreH19 : ((0 : Int) <= (((split + 1) * width) + right))) (PreH20 : ((((split + 1) * width) + right) < (total * width))) (PreH21 : ((0 : Int) <= left)) (PreH22 : (left < total)) (PreH23 : ((0 : Int) <= (split + 1))) (PreH24 : ((split + 1) < total)) (PreH25 : ((0 : Int) <= (right + 1))) (PreH26 : ((right + 1) < total)) (PreH27 : (((@Zlength Int) (beads_l)) = n)) (PreH28 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n)) (PreH30 : ((0 : Int) <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Int) (vals_l)) = total)) (PreH33 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH36 : (2 <= len)) (PreH37 : ((0 : Int) <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH39 : ((left + len) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len) - 1))) (PreH42 : ((0 : Int) <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best)) (PreH45 : (((@Zlength Int) (beads_l)) = n)) (PreH46 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH47 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH48 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  ((0 : Int) <= (((Znth ((left * total) + split) dp_l (0 : Int)) + (Znth (((split + 1) * total) + ((left + len) - 1)) dp_l (0 : Int))) + (((Znth left vals_l (0 : Int)) * (Znth (split + 1) vals_l (0 : Int))) * (Znth (((left + len) - 1) + 1) vals_l (0 : Int)))))

noncomputable def energyNecklace_entail_wit_12_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (split : Int) (left_value : Int) (right_value : Int) (gain : Int) (candidate : Int) (best : Int) ,
forall (PreH1 : (candidate > best)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left < (total - len))) (PreH12 : (right = ((left + len) - 1))) (PreH13 : (left <= split)) (PreH14 : (split < right)) (PreH15 : ((0 : Int) <= right)) (PreH16 : (right < total)) (PreH17 : ((right + 1) < total)) (PreH18 : (left_value = (Znth ((left * width) + split) dp_l (0 : Int)))) (PreH19 : (right_value = (Znth (((split + 1) * width) + right) dp_l (0 : Int)))) (PreH20 : (gain = (((Znth left vals_l (0 : Int)) * (Znth (split + 1) vals_l (0 : Int))) * (Znth (right + 1) vals_l (0 : Int))))) (PreH21 : (candidate = ((left_value + right_value) + gain))) (PreH22 : ((0 : Int) <= candidate)) (PreH23 : (candidate <= 2100000000)) (PreH24 : (((@Zlength Int) (beads_l)) = n)) (PreH25 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH26 : (EnergyValsDuplicated beads_l vals_l n)) (PreH27 : ((0 : Int) <= total)) (PreH28 : (width = total)) (PreH29 : (((@Zlength Int) (vals_l)) = total)) (PreH30 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH31 : (1 <= len)) (PreH32 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH33 : (2 <= len)) (PreH34 : ((0 : Int) <= left)) (PreH35 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH36 : ((left + len) <= total)) (PreH37 : (left <= split)) (PreH38 : (split <= ((left + len) - 1))) (PreH39 : ((0 : Int) <= best)) (PreH40 : (best <= 2100000000)) (PreH41 : (EnergySplitBest vals_l dp_l width len left split best)) (PreH42 : (((@Zlength Int) (beads_l)) = n)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH45 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  EX vals_l_2 : (List Int), EX dp_l_2 : (List Int),
  “ (total = (2 * n)) ” &&
  “ (width = total) ” &&
  “ (4 <= n) ” &&
  “ (n <= 100) ” &&
  “ (8 <= total) ” &&
  “ (total <= 200) ” &&
  “ (2 <= len) ” &&
  “ (len <= n) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < (total - len)) ” &&
  “ (right = ((left + len) - 1)) ” &&
  “ (left <= split) ” &&
  “ (split < right) ” &&
  “ ((right + 1) < total) ” &&
  “ (left_value = (Znth ((left * width) + split) dp_l_2 (0 : Int))) ” &&
  “ (right_value = (Znth (((split + 1) * width) + right) dp_l_2 (0 : Int))) ” &&
  “ (gain = (((Znth left vals_l_2 (0 : Int)) * (Znth (split + 1) vals_l_2 (0 : Int))) * (Znth (right + 1) vals_l_2 (0 : Int)))) ” &&
  “ (candidate = ((left_value + right_value) + gain)) ” &&
  “ ((0 : Int) <= candidate) ” &&
  “ (candidate <= 2100000000) ” &&
  “ ((0 : Int) <= candidate) ” &&
  “ (candidate <= 2100000000) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l_2)) = (total * width)) ” &&
  “ (EnergyValsDuplicated beads_l vals_l_2 n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (width = total) ” &&
  “ (((@Zlength Int) (vals_l_2)) = total) ” &&
  “ (((@Zlength Int) (dp_l_2)) = (total * width)) ” &&
  “ (1 <= len) ” &&
  “ (EnergyLengthsComplete vals_l_2 dp_l_2 width len) ” &&
  “ (2 <= len) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (EnergyLeftComplete vals_l_2 dp_l_2 width len left) ” &&
  “ ((left + len) <= total) ” &&
  “ (left <= (split + 1)) ” &&
  “ ((split + 1) <= ((left + len) - 1)) ” &&
  “ ((0 : Int) <= candidate) ” &&
  “ (candidate <= 2100000000) ” &&
  “ (EnergySplitBest vals_l_2 dp_l_2 width len left (split + 1) candidate) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l) ” &&
  “ forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000)) ”
  &&  (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l_2)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l_2)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
) ∨
(
forall (beads_l : (List Int)) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (split : Int) (left_value : Int) (right_value : Int) (gain : Int) (candidate : Int) (best : Int) ,
forall (PreH1 : (candidate > best)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left < (total - len))) (PreH12 : (right = ((left + len) - 1))) (PreH13 : (left <= split)) (PreH14 : (split < right)) (PreH15 : ((0 : Int) <= right)) (PreH16 : (right < total)) (PreH17 : ((right + 1) < total)) (PreH18 : (left_value = (Znth ((left * width) + split) dp_l (0 : Int)))) (PreH19 : (right_value = (Znth (((split + 1) * width) + right) dp_l (0 : Int)))) (PreH20 : (gain = (((Znth left vals_l (0 : Int)) * (Znth (split + 1) vals_l (0 : Int))) * (Znth (right + 1) vals_l (0 : Int))))) (PreH21 : (candidate = ((left_value + right_value) + gain))) (PreH22 : ((0 : Int) <= candidate)) (PreH23 : (candidate <= 2100000000)) (PreH24 : (((@Zlength Int) (beads_l)) = n)) (PreH25 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH26 : (EnergyValsDuplicated beads_l vals_l n)) (PreH27 : ((0 : Int) <= total)) (PreH28 : (width = total)) (PreH29 : (((@Zlength Int) (vals_l)) = total)) (PreH30 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH31 : (1 <= len)) (PreH32 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH33 : (2 <= len)) (PreH34 : ((0 : Int) <= left)) (PreH35 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH36 : ((left + len) <= total)) (PreH37 : (left <= split)) (PreH38 : (split <= ((left + len) - 1))) (PreH39 : ((0 : Int) <= best)) (PreH40 : (best <= 2100000000)) (PreH41 : (EnergySplitBest vals_l dp_l width len left split best)) (PreH42 : (((@Zlength Int) (beads_l)) = n)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH45 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  TT && emp 
|--
  “ (EnergySplitBest vals_l dp_l total len left (split + 1) ((left_value + right_value) + gain)) ”
  &&  emp
)

noncomputable def energyNecklace_entail_wit_12_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (split : Int) (left_value : Int) (right_value : Int) (gain : Int) (candidate : Int) (best : Int) ,
forall (PreH1 : (candidate > best)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left < (total - len))) (PreH12 : (right = ((left + len) - 1))) (PreH13 : (left <= split)) (PreH14 : (split < right)) (PreH15 : ((0 : Int) <= right)) (PreH16 : (right < total)) (PreH17 : ((right + 1) < total)) (PreH18 : (left_value = (Znth ((left * width) + split) dp_l (0 : Int)))) (PreH19 : (right_value = (Znth (((split + 1) * width) + right) dp_l (0 : Int)))) (PreH20 : (gain = (((Znth left vals_l (0 : Int)) * (Znth (split + 1) vals_l (0 : Int))) * (Znth (right + 1) vals_l (0 : Int))))) (PreH21 : (candidate = ((left_value + right_value) + gain))) (PreH22 : ((0 : Int) <= candidate)) (PreH23 : (candidate <= 2100000000)) (PreH24 : (((@Zlength Int) (beads_l)) = n)) (PreH25 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH26 : (EnergyValsDuplicated beads_l vals_l n)) (PreH27 : ((0 : Int) <= total)) (PreH28 : (width = total)) (PreH29 : (((@Zlength Int) (vals_l)) = total)) (PreH30 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH31 : (1 <= len)) (PreH32 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH33 : (2 <= len)) (PreH34 : ((0 : Int) <= left)) (PreH35 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH36 : ((left + len) <= total)) (PreH37 : (left <= split)) (PreH38 : (split <= ((left + len) - 1))) (PreH39 : ((0 : Int) <= best)) (PreH40 : (best <= 2100000000)) (PreH41 : (EnergySplitBest vals_l dp_l width len left split best)) (PreH42 : (((@Zlength Int) (beads_l)) = n)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH45 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (EnergySplitBest vals_l dp_l total len left (split + 1) ((left_value + right_value) + gain))

noncomputable def energyNecklace_entail_wit_12_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (split : Int) (left_value : Int) (right_value : Int) (gain : Int) (candidate : Int) (best : Int) ,
forall (PreH1 : (candidate <= best)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left < (total - len))) (PreH12 : (right = ((left + len) - 1))) (PreH13 : (left <= split)) (PreH14 : (split < right)) (PreH15 : ((0 : Int) <= right)) (PreH16 : (right < total)) (PreH17 : ((right + 1) < total)) (PreH18 : (left_value = (Znth ((left * width) + split) dp_l (0 : Int)))) (PreH19 : (right_value = (Znth (((split + 1) * width) + right) dp_l (0 : Int)))) (PreH20 : (gain = (((Znth left vals_l (0 : Int)) * (Znth (split + 1) vals_l (0 : Int))) * (Znth (right + 1) vals_l (0 : Int))))) (PreH21 : (candidate = ((left_value + right_value) + gain))) (PreH22 : ((0 : Int) <= candidate)) (PreH23 : (candidate <= 2100000000)) (PreH24 : (((@Zlength Int) (beads_l)) = n)) (PreH25 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH26 : (EnergyValsDuplicated beads_l vals_l n)) (PreH27 : ((0 : Int) <= total)) (PreH28 : (width = total)) (PreH29 : (((@Zlength Int) (vals_l)) = total)) (PreH30 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH31 : (1 <= len)) (PreH32 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH33 : (2 <= len)) (PreH34 : ((0 : Int) <= left)) (PreH35 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH36 : ((left + len) <= total)) (PreH37 : (left <= split)) (PreH38 : (split <= ((left + len) - 1))) (PreH39 : ((0 : Int) <= best)) (PreH40 : (best <= 2100000000)) (PreH41 : (EnergySplitBest vals_l dp_l width len left split best)) (PreH42 : (((@Zlength Int) (beads_l)) = n)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH45 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  EX vals_l_2 : (List Int), EX dp_l_2 : (List Int),
  “ (total = (2 * n)) ” &&
  “ (width = total) ” &&
  “ (4 <= n) ” &&
  “ (n <= 100) ” &&
  “ (8 <= total) ” &&
  “ (total <= 200) ” &&
  “ (2 <= len) ” &&
  “ (len <= n) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < (total - len)) ” &&
  “ (right = ((left + len) - 1)) ” &&
  “ (left <= split) ” &&
  “ (split < right) ” &&
  “ ((right + 1) < total) ” &&
  “ (left_value = (Znth ((left * width) + split) dp_l_2 (0 : Int))) ” &&
  “ (right_value = (Znth (((split + 1) * width) + right) dp_l_2 (0 : Int))) ” &&
  “ (gain = (((Znth left vals_l_2 (0 : Int)) * (Znth (split + 1) vals_l_2 (0 : Int))) * (Znth (right + 1) vals_l_2 (0 : Int)))) ” &&
  “ (candidate = ((left_value + right_value) + gain)) ” &&
  “ ((0 : Int) <= candidate) ” &&
  “ (candidate <= 2100000000) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 2100000000) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l_2)) = (total * width)) ” &&
  “ (EnergyValsDuplicated beads_l vals_l_2 n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (width = total) ” &&
  “ (((@Zlength Int) (vals_l_2)) = total) ” &&
  “ (((@Zlength Int) (dp_l_2)) = (total * width)) ” &&
  “ (1 <= len) ” &&
  “ (EnergyLengthsComplete vals_l_2 dp_l_2 width len) ” &&
  “ (2 <= len) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (EnergyLeftComplete vals_l_2 dp_l_2 width len left) ” &&
  “ ((left + len) <= total) ” &&
  “ (left <= (split + 1)) ” &&
  “ ((split + 1) <= ((left + len) - 1)) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 2100000000) ” &&
  “ (EnergySplitBest vals_l_2 dp_l_2 width len left (split + 1) best) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l) ” &&
  “ forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000)) ”
  &&  (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l_2)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l_2)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
) ∨
(
forall (beads_l : (List Int)) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (split : Int) (left_value : Int) (right_value : Int) (gain : Int) (candidate : Int) (best : Int) ,
forall (PreH1 : (candidate <= best)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left < (total - len))) (PreH12 : (right = ((left + len) - 1))) (PreH13 : (left <= split)) (PreH14 : (split < right)) (PreH15 : ((0 : Int) <= right)) (PreH16 : (right < total)) (PreH17 : ((right + 1) < total)) (PreH18 : (left_value = (Znth ((left * width) + split) dp_l (0 : Int)))) (PreH19 : (right_value = (Znth (((split + 1) * width) + right) dp_l (0 : Int)))) (PreH20 : (gain = (((Znth left vals_l (0 : Int)) * (Znth (split + 1) vals_l (0 : Int))) * (Znth (right + 1) vals_l (0 : Int))))) (PreH21 : (candidate = ((left_value + right_value) + gain))) (PreH22 : ((0 : Int) <= candidate)) (PreH23 : (candidate <= 2100000000)) (PreH24 : (((@Zlength Int) (beads_l)) = n)) (PreH25 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH26 : (EnergyValsDuplicated beads_l vals_l n)) (PreH27 : ((0 : Int) <= total)) (PreH28 : (width = total)) (PreH29 : (((@Zlength Int) (vals_l)) = total)) (PreH30 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH31 : (1 <= len)) (PreH32 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH33 : (2 <= len)) (PreH34 : ((0 : Int) <= left)) (PreH35 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH36 : ((left + len) <= total)) (PreH37 : (left <= split)) (PreH38 : (split <= ((left + len) - 1))) (PreH39 : ((0 : Int) <= best)) (PreH40 : (best <= 2100000000)) (PreH41 : (EnergySplitBest vals_l dp_l width len left split best)) (PreH42 : (((@Zlength Int) (beads_l)) = n)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH45 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  TT && emp 
|--
  “ (EnergySplitBest vals_l dp_l total len left (split + 1) best) ”
  &&  emp
)

noncomputable def energyNecklace_entail_wit_12_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (split : Int) (left_value : Int) (right_value : Int) (gain : Int) (candidate : Int) (best : Int) ,
forall (PreH1 : (candidate <= best)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left < (total - len))) (PreH12 : (right = ((left + len) - 1))) (PreH13 : (left <= split)) (PreH14 : (split < right)) (PreH15 : ((0 : Int) <= right)) (PreH16 : (right < total)) (PreH17 : ((right + 1) < total)) (PreH18 : (left_value = (Znth ((left * width) + split) dp_l (0 : Int)))) (PreH19 : (right_value = (Znth (((split + 1) * width) + right) dp_l (0 : Int)))) (PreH20 : (gain = (((Znth left vals_l (0 : Int)) * (Znth (split + 1) vals_l (0 : Int))) * (Znth (right + 1) vals_l (0 : Int))))) (PreH21 : (candidate = ((left_value + right_value) + gain))) (PreH22 : ((0 : Int) <= candidate)) (PreH23 : (candidate <= 2100000000)) (PreH24 : (((@Zlength Int) (beads_l)) = n)) (PreH25 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH26 : (EnergyValsDuplicated beads_l vals_l n)) (PreH27 : ((0 : Int) <= total)) (PreH28 : (width = total)) (PreH29 : (((@Zlength Int) (vals_l)) = total)) (PreH30 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH31 : (1 <= len)) (PreH32 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH33 : (2 <= len)) (PreH34 : ((0 : Int) <= left)) (PreH35 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH36 : ((left + len) <= total)) (PreH37 : (left <= split)) (PreH38 : (split <= ((left + len) - 1))) (PreH39 : ((0 : Int) <= best)) (PreH40 : (best <= 2100000000)) (PreH41 : (EnergySplitBest vals_l dp_l width len left split best)) (PreH42 : (((@Zlength Int) (beads_l)) = n)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH45 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (EnergySplitBest vals_l dp_l total len left (split + 1) best)

noncomputable def energyNecklace_entail_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (split : Int) (left_value : Int) (right_value : Int) (gain : Int) (candidate : Int) (best : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left < (total - len))) (PreH11 : (right = ((left + len) - 1))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : ((right + 1) < total)) (PreH15 : (left_value = (Znth ((left * width) + split) dp_l (0 : Int)))) (PreH16 : (right_value = (Znth (((split + 1) * width) + right) dp_l (0 : Int)))) (PreH17 : (gain = (((Znth left vals_l (0 : Int)) * (Znth (split + 1) vals_l (0 : Int))) * (Znth (right + 1) vals_l (0 : Int))))) (PreH18 : (candidate = ((left_value + right_value) + gain))) (PreH19 : ((0 : Int) <= candidate)) (PreH20 : (candidate <= 2100000000)) (PreH21 : ((0 : Int) <= best)) (PreH22 : (best <= 2100000000)) (PreH23 : (((@Zlength Int) (beads_l)) = n)) (PreH24 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH25 : (EnergyValsDuplicated beads_l vals_l n)) (PreH26 : ((0 : Int) <= total)) (PreH27 : (width = total)) (PreH28 : (((@Zlength Int) (vals_l)) = total)) (PreH29 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH30 : (1 <= len)) (PreH31 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH32 : (2 <= len)) (PreH33 : ((0 : Int) <= left)) (PreH34 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH35 : ((left + len) <= total)) (PreH36 : (left <= (split + 1))) (PreH37 : ((split + 1) <= ((left + len) - 1))) (PreH38 : ((0 : Int) <= best)) (PreH39 : (best <= 2100000000)) (PreH40 : (EnergySplitBest vals_l dp_l width len left (split + 1) best)) (PreH41 : (((@Zlength Int) (beads_l)) = n)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH44 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  EX vals_l_2 : (List Int), EX dp_l_2 : (List Int),
  “ (total = (2 * n)) ” &&
  “ (width = total) ” &&
  “ (4 <= n) ” &&
  “ (n <= 100) ” &&
  “ (8 <= total) ” &&
  “ (total <= 200) ” &&
  “ (2 <= len) ” &&
  “ (len <= n) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < (total - len)) ” &&
  “ (right = ((left + len) - 1)) ” &&
  “ (left < right) ” &&
  “ ((0 : Int) <= right) ” &&
  “ (right < total) ” &&
  “ ((right + 1) < total) ” &&
  “ (left <= (split + 1)) ” &&
  “ ((split + 1) <= right) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 2100000000) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l_2)) = (total * width)) ” &&
  “ (EnergyValsDuplicated beads_l vals_l_2 n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (width = total) ” &&
  “ (((@Zlength Int) (vals_l_2)) = total) ” &&
  “ (((@Zlength Int) (dp_l_2)) = (total * width)) ” &&
  “ (1 <= len) ” &&
  “ (EnergyLengthsComplete vals_l_2 dp_l_2 width len) ” &&
  “ (2 <= len) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (EnergyLeftComplete vals_l_2 dp_l_2 width len left) ” &&
  “ ((left + len) <= total) ” &&
  “ (left <= (split + 1)) ” &&
  “ ((split + 1) <= ((left + len) - 1)) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 2100000000) ” &&
  “ (EnergySplitBest vals_l_2 dp_l_2 width len left (split + 1) best) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l) ” &&
  “ forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000)) ”
  &&  (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l_2)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l_2)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)

noncomputable def energyNecklace_entail_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (split >= right)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left < (total - len))) (PreH12 : (right = ((left + len) - 1))) (PreH13 : (left < right)) (PreH14 : ((0 : Int) <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1) < total)) (PreH17 : (left <= split)) (PreH18 : (split <= right)) (PreH19 : ((0 : Int) <= best)) (PreH20 : (best <= 2100000000)) (PreH21 : (((@Zlength Int) (beads_l)) = n)) (PreH22 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH23 : (EnergyValsDuplicated beads_l vals_l n)) (PreH24 : ((0 : Int) <= total)) (PreH25 : (width = total)) (PreH26 : (((@Zlength Int) (vals_l)) = total)) (PreH27 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH28 : (1 <= len)) (PreH29 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH30 : (2 <= len)) (PreH31 : ((0 : Int) <= left)) (PreH32 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH33 : ((left + len) <= total)) (PreH34 : (left <= split)) (PreH35 : (split <= ((left + len) - 1))) (PreH36 : ((0 : Int) <= best)) (PreH37 : (best <= 2100000000)) (PreH38 : (EnergySplitBest vals_l dp_l width len left split best)) (PreH39 : (((@Zlength Int) (beads_l)) = n)) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH41 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH42 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  EX vals_l_2 : (List Int), EX dp_l_2 : (List Int),
  “ (total = (2 * n)) ” &&
  “ (width = total) ” &&
  “ (4 <= n) ” &&
  “ (n <= 100) ” &&
  “ (8 <= total) ” &&
  “ (total <= 200) ” &&
  “ (2 <= len) ” &&
  “ (len <= n) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < (total - len)) ” &&
  “ (right = ((left + len) - 1)) ” &&
  “ ((right + 1) < total) ” &&
  “ ((0 : Int) <= ((left * width) + right)) ” &&
  “ (((left * width) + right) < (total * width)) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 2100000000) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l_2)) = (total * width)) ” &&
  “ (EnergyValsDuplicated beads_l vals_l_2 n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (width = total) ” &&
  “ (((@Zlength Int) (vals_l_2)) = total) ” &&
  “ (((@Zlength Int) (dp_l_2)) = (total * width)) ” &&
  “ (1 <= len) ” &&
  “ (EnergyLengthsComplete vals_l_2 dp_l_2 width len) ” &&
  “ (2 <= len) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (EnergyLeftComplete vals_l_2 dp_l_2 width len left) ” &&
  “ ((left + len) <= total) ” &&
  “ (left <= right) ” &&
  “ (right <= ((left + len) - 1)) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 2100000000) ” &&
  “ (EnergySplitBest vals_l_2 dp_l_2 width len left right best) ” &&
  “ (EnergyIntervalBest vals_l_2 left right best) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l) ” &&
  “ forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000)) ”
  &&  (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l_2)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l_2)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
) ∨
(
forall (beads_l : (List Int)) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (split >= right)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left < (total - len))) (PreH12 : (right = ((left + len) - 1))) (PreH13 : (left < right)) (PreH14 : ((0 : Int) <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1) < total)) (PreH17 : (left <= split)) (PreH18 : (split <= right)) (PreH19 : ((0 : Int) <= best)) (PreH20 : (best <= 2100000000)) (PreH21 : (((@Zlength Int) (beads_l)) = n)) (PreH22 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH23 : (EnergyValsDuplicated beads_l vals_l n)) (PreH24 : ((0 : Int) <= total)) (PreH25 : (width = total)) (PreH26 : (((@Zlength Int) (vals_l)) = total)) (PreH27 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH28 : (1 <= len)) (PreH29 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH30 : (2 <= len)) (PreH31 : ((0 : Int) <= left)) (PreH32 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH33 : ((left + len) <= total)) (PreH34 : (left <= split)) (PreH35 : (split <= ((left + len) - 1))) (PreH36 : ((0 : Int) <= best)) (PreH37 : (best <= 2100000000)) (PreH38 : (EnergySplitBest vals_l dp_l width len left split best)) (PreH39 : (((@Zlength Int) (beads_l)) = n)) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH41 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH42 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  TT && emp 
|--
  “ (EnergyIntervalBest vals_l left ((left + len) - 1) best) ” &&
  “ (EnergySplitBest vals_l dp_l total len left ((left + len) - 1) best) ” &&
  “ (((left * total) + ((left + len) - 1)) < ((2 * n) * total)) ”
  &&  emp
)

noncomputable def energyNecklace_entail_wit_14_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (split >= right)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left < (total - len))) (PreH12 : (right = ((left + len) - 1))) (PreH13 : (left < right)) (PreH14 : ((0 : Int) <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1) < total)) (PreH17 : (left <= split)) (PreH18 : (split <= right)) (PreH19 : ((0 : Int) <= best)) (PreH20 : (best <= 2100000000)) (PreH21 : (((@Zlength Int) (beads_l)) = n)) (PreH22 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH23 : (EnergyValsDuplicated beads_l vals_l n)) (PreH24 : ((0 : Int) <= total)) (PreH25 : (width = total)) (PreH26 : (((@Zlength Int) (vals_l)) = total)) (PreH27 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH28 : (1 <= len)) (PreH29 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH30 : (2 <= len)) (PreH31 : ((0 : Int) <= left)) (PreH32 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH33 : ((left + len) <= total)) (PreH34 : (left <= split)) (PreH35 : (split <= ((left + len) - 1))) (PreH36 : ((0 : Int) <= best)) (PreH37 : (best <= 2100000000)) (PreH38 : (EnergySplitBest vals_l dp_l width len left split best)) (PreH39 : (((@Zlength Int) (beads_l)) = n)) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH41 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH42 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (EnergyIntervalBest vals_l left ((left + len) - 1) best)

noncomputable def energyNecklace_entail_wit_14_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (split >= right)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left < (total - len))) (PreH12 : (right = ((left + len) - 1))) (PreH13 : (left < right)) (PreH14 : ((0 : Int) <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1) < total)) (PreH17 : (left <= split)) (PreH18 : (split <= right)) (PreH19 : ((0 : Int) <= best)) (PreH20 : (best <= 2100000000)) (PreH21 : (((@Zlength Int) (beads_l)) = n)) (PreH22 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH23 : (EnergyValsDuplicated beads_l vals_l n)) (PreH24 : ((0 : Int) <= total)) (PreH25 : (width = total)) (PreH26 : (((@Zlength Int) (vals_l)) = total)) (PreH27 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH28 : (1 <= len)) (PreH29 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH30 : (2 <= len)) (PreH31 : ((0 : Int) <= left)) (PreH32 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH33 : ((left + len) <= total)) (PreH34 : (left <= split)) (PreH35 : (split <= ((left + len) - 1))) (PreH36 : ((0 : Int) <= best)) (PreH37 : (best <= 2100000000)) (PreH38 : (EnergySplitBest vals_l dp_l width len left split best)) (PreH39 : (((@Zlength Int) (beads_l)) = n)) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH41 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH42 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (EnergySplitBest vals_l dp_l total len left ((left + len) - 1) best)

noncomputable def energyNecklace_entail_wit_14_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (split >= right)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left < (total - len))) (PreH12 : (right = ((left + len) - 1))) (PreH13 : (left < right)) (PreH14 : ((0 : Int) <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1) < total)) (PreH17 : (left <= split)) (PreH18 : (split <= right)) (PreH19 : ((0 : Int) <= best)) (PreH20 : (best <= 2100000000)) (PreH21 : (((@Zlength Int) (beads_l)) = n)) (PreH22 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH23 : (EnergyValsDuplicated beads_l vals_l n)) (PreH24 : ((0 : Int) <= total)) (PreH25 : (width = total)) (PreH26 : (((@Zlength Int) (vals_l)) = total)) (PreH27 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH28 : (1 <= len)) (PreH29 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH30 : (2 <= len)) (PreH31 : ((0 : Int) <= left)) (PreH32 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH33 : ((left + len) <= total)) (PreH34 : (left <= split)) (PreH35 : (split <= ((left + len) - 1))) (PreH36 : ((0 : Int) <= best)) (PreH37 : (best <= 2100000000)) (PreH38 : (EnergySplitBest vals_l dp_l width len left split best)) (PreH39 : (((@Zlength Int) (beads_l)) = n)) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH41 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH42 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (((left * total) + ((left + len) - 1)) < ((2 * n) * total))

noncomputable def energyNecklace_entail_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (best : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left < (total - len))) (PreH11 : (right = ((left + len) - 1))) (PreH12 : ((right + 1) < total)) (PreH13 : ((0 : Int) <= ((left * width) + right))) (PreH14 : (((left * width) + right) < (total * width))) (PreH15 : ((0 : Int) <= best)) (PreH16 : (best <= 2100000000)) (PreH17 : (((@Zlength Int) (beads_l)) = n)) (PreH18 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH19 : (EnergyValsDuplicated beads_l vals_l n)) (PreH20 : ((0 : Int) <= total)) (PreH21 : (width = total)) (PreH22 : (((@Zlength Int) (vals_l)) = total)) (PreH23 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH24 : (1 <= len)) (PreH25 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH26 : (2 <= len)) (PreH27 : ((0 : Int) <= left)) (PreH28 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH29 : ((left + len) <= total)) (PreH30 : (left <= right)) (PreH31 : (right <= ((left + len) - 1))) (PreH32 : ((0 : Int) <= best)) (PreH33 : (best <= 2100000000)) (PreH34 : (EnergySplitBest vals_l dp_l width len left right best)) (PreH35 : (EnergyIntervalBest vals_l left right best)) (PreH36 : (((@Zlength Int) (beads_l)) = n)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH39 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.full ( &( "dp" ) ) (total * width) ((@replace_Znth Int) (((left * width) + right)) (best) (dp_l)))
  ** (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  EX vals_l_2 : (List Int), EX dp_l_2 : (List Int),
  “ (total = (2 * n)) ” &&
  “ (width = total) ” &&
  “ (4 <= n) ” &&
  “ (n <= 100) ” &&
  “ (8 <= total) ” &&
  “ (total <= 200) ” &&
  “ (2 <= len) ” &&
  “ (len <= n) ” &&
  “ ((0 : Int) <= (left + 1)) ” &&
  “ ((left + 1) <= (total - len)) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l_2)) = (total * width)) ” &&
  “ (EnergyValsDuplicated beads_l vals_l_2 n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (width = total) ” &&
  “ (((@Zlength Int) (vals_l_2)) = total) ” &&
  “ (((@Zlength Int) (dp_l_2)) = (total * width)) ” &&
  “ (1 <= len) ” &&
  “ (EnergyLengthsComplete vals_l_2 dp_l_2 width len) ” &&
  “ (2 <= len) ” &&
  “ ((0 : Int) <= (left + 1)) ” &&
  “ (EnergyLeftComplete vals_l_2 dp_l_2 width len (left + 1)) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l) ” &&
  “ forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000)) ”
  &&  (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l_2)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l_2)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
) ∨
(
forall (beads_l : (List Int)) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (best : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left < (total - len))) (PreH11 : (right = ((left + len) - 1))) (PreH12 : ((right + 1) < total)) (PreH13 : ((0 : Int) <= ((left * width) + right))) (PreH14 : (((left * width) + right) < (total * width))) (PreH15 : ((0 : Int) <= best)) (PreH16 : (best <= 2100000000)) (PreH17 : (((@Zlength Int) (beads_l)) = n)) (PreH18 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH19 : (EnergyValsDuplicated beads_l vals_l n)) (PreH20 : ((0 : Int) <= total)) (PreH21 : (width = total)) (PreH22 : (((@Zlength Int) (vals_l)) = total)) (PreH23 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH24 : (1 <= len)) (PreH25 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH26 : (2 <= len)) (PreH27 : ((0 : Int) <= left)) (PreH28 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH29 : ((left + len) <= total)) (PreH30 : (left <= right)) (PreH31 : (right <= ((left + len) - 1))) (PreH32 : ((0 : Int) <= best)) (PreH33 : (best <= 2100000000)) (PreH34 : (EnergySplitBest vals_l dp_l width len left right best)) (PreH35 : (EnergyIntervalBest vals_l left right best)) (PreH36 : (((@Zlength Int) (beads_l)) = n)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH39 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  TT && emp 
|--
  “ (EnergyLeftComplete vals_l ((@replace_Znth Int) (((left * total) + ((left + len) - 1))) (best) (dp_l)) total len (left + 1)) ” &&
  “ (EnergyLengthsComplete vals_l ((@replace_Znth Int) (((left * total) + ((left + len) - 1))) (best) (dp_l)) total len) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((left * total) + ((left + len) - 1))) (best) (dp_l)))) = ((2 * n) * total)) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((left * total) + ((left + len) - 1))) (best) (dp_l)))) = ((2 * n) * total)) ”
  &&  emp
)

noncomputable def energyNecklace_entail_wit_15_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (best : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left < (total - len))) (PreH11 : (right = ((left + len) - 1))) (PreH12 : ((right + 1) < total)) (PreH13 : ((0 : Int) <= ((left * width) + right))) (PreH14 : (((left * width) + right) < (total * width))) (PreH15 : ((0 : Int) <= best)) (PreH16 : (best <= 2100000000)) (PreH17 : (((@Zlength Int) (beads_l)) = n)) (PreH18 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH19 : (EnergyValsDuplicated beads_l vals_l n)) (PreH20 : ((0 : Int) <= total)) (PreH21 : (width = total)) (PreH22 : (((@Zlength Int) (vals_l)) = total)) (PreH23 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH24 : (1 <= len)) (PreH25 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH26 : (2 <= len)) (PreH27 : ((0 : Int) <= left)) (PreH28 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH29 : ((left + len) <= total)) (PreH30 : (left <= right)) (PreH31 : (right <= ((left + len) - 1))) (PreH32 : ((0 : Int) <= best)) (PreH33 : (best <= 2100000000)) (PreH34 : (EnergySplitBest vals_l dp_l width len left right best)) (PreH35 : (EnergyIntervalBest vals_l left right best)) (PreH36 : (((@Zlength Int) (beads_l)) = n)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH39 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (EnergyLeftComplete vals_l ((@replace_Znth Int) (((left * total) + ((left + len) - 1))) (best) (dp_l)) total len (left + 1))

noncomputable def energyNecklace_entail_wit_15_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (best : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left < (total - len))) (PreH11 : (right = ((left + len) - 1))) (PreH12 : ((right + 1) < total)) (PreH13 : ((0 : Int) <= ((left * width) + right))) (PreH14 : (((left * width) + right) < (total * width))) (PreH15 : ((0 : Int) <= best)) (PreH16 : (best <= 2100000000)) (PreH17 : (((@Zlength Int) (beads_l)) = n)) (PreH18 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH19 : (EnergyValsDuplicated beads_l vals_l n)) (PreH20 : ((0 : Int) <= total)) (PreH21 : (width = total)) (PreH22 : (((@Zlength Int) (vals_l)) = total)) (PreH23 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH24 : (1 <= len)) (PreH25 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH26 : (2 <= len)) (PreH27 : ((0 : Int) <= left)) (PreH28 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH29 : ((left + len) <= total)) (PreH30 : (left <= right)) (PreH31 : (right <= ((left + len) - 1))) (PreH32 : ((0 : Int) <= best)) (PreH33 : (best <= 2100000000)) (PreH34 : (EnergySplitBest vals_l dp_l width len left right best)) (PreH35 : (EnergyIntervalBest vals_l left right best)) (PreH36 : (((@Zlength Int) (beads_l)) = n)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH39 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (EnergyLengthsComplete vals_l ((@replace_Znth Int) (((left * total) + ((left + len) - 1))) (best) (dp_l)) total len)

noncomputable def energyNecklace_entail_wit_15_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (best : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left < (total - len))) (PreH11 : (right = ((left + len) - 1))) (PreH12 : ((right + 1) < total)) (PreH13 : ((0 : Int) <= ((left * width) + right))) (PreH14 : (((left * width) + right) < (total * width))) (PreH15 : ((0 : Int) <= best)) (PreH16 : (best <= 2100000000)) (PreH17 : (((@Zlength Int) (beads_l)) = n)) (PreH18 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH19 : (EnergyValsDuplicated beads_l vals_l n)) (PreH20 : ((0 : Int) <= total)) (PreH21 : (width = total)) (PreH22 : (((@Zlength Int) (vals_l)) = total)) (PreH23 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH24 : (1 <= len)) (PreH25 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH26 : (2 <= len)) (PreH27 : ((0 : Int) <= left)) (PreH28 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH29 : ((left + len) <= total)) (PreH30 : (left <= right)) (PreH31 : (right <= ((left + len) - 1))) (PreH32 : ((0 : Int) <= best)) (PreH33 : (best <= 2100000000)) (PreH34 : (EnergySplitBest vals_l dp_l width len left right best)) (PreH35 : (EnergyIntervalBest vals_l left right best)) (PreH36 : (((@Zlength Int) (beads_l)) = n)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH39 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (((@Zlength Int) (((@replace_Znth Int) (((left * total) + ((left + len) - 1))) (best) (dp_l)))) = ((2 * n) * total))

noncomputable def energyNecklace_entail_wit_15_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (best : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left < (total - len))) (PreH11 : (right = ((left + len) - 1))) (PreH12 : ((right + 1) < total)) (PreH13 : ((0 : Int) <= ((left * width) + right))) (PreH14 : (((left * width) + right) < (total * width))) (PreH15 : ((0 : Int) <= best)) (PreH16 : (best <= 2100000000)) (PreH17 : (((@Zlength Int) (beads_l)) = n)) (PreH18 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH19 : (EnergyValsDuplicated beads_l vals_l n)) (PreH20 : ((0 : Int) <= total)) (PreH21 : (width = total)) (PreH22 : (((@Zlength Int) (vals_l)) = total)) (PreH23 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH24 : (1 <= len)) (PreH25 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH26 : (2 <= len)) (PreH27 : ((0 : Int) <= left)) (PreH28 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH29 : ((left + len) <= total)) (PreH30 : (left <= right)) (PreH31 : (right <= ((left + len) - 1))) (PreH32 : ((0 : Int) <= best)) (PreH33 : (best <= 2100000000)) (PreH34 : (EnergySplitBest vals_l dp_l width len left right best)) (PreH35 : (EnergyIntervalBest vals_l left right best)) (PreH36 : (((@Zlength Int) (beads_l)) = n)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH39 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (((@Zlength Int) (((@replace_Znth Int) (((left * total) + ((left + len) - 1))) (best) (dp_l)))) = ((2 * n) * total))

noncomputable def energyNecklace_entail_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) ,
forall (PreH1 : (left >= (total - len))) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= (total - len))) (PreH12 : (((@Zlength Int) (beads_l)) = n)) (PreH13 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH14 : (EnergyValsDuplicated beads_l vals_l n)) (PreH15 : ((0 : Int) <= total)) (PreH16 : (width = total)) (PreH17 : (((@Zlength Int) (vals_l)) = total)) (PreH18 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH19 : (1 <= len)) (PreH20 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH21 : (2 <= len)) (PreH22 : ((0 : Int) <= left)) (PreH23 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH24 : (((@Zlength Int) (beads_l)) = n)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH27 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  EX vals_l_2 : (List Int), EX dp_l_2 : (List Int),
  “ (total = (2 * n)) ” &&
  “ (width = total) ” &&
  “ (4 <= n) ” &&
  “ (n <= 100) ” &&
  “ (8 <= total) ” &&
  “ (total <= 200) ” &&
  “ (2 <= (len + 1)) ” &&
  “ ((len + 1) <= (n + 1)) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l_2)) = (total * width)) ” &&
  “ (EnergyValsDuplicated beads_l vals_l_2 n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (width = total) ” &&
  “ (((@Zlength Int) (vals_l_2)) = total) ” &&
  “ (((@Zlength Int) (dp_l_2)) = (total * width)) ” &&
  “ (1 <= (len + 1)) ” &&
  “ (EnergyLengthsComplete vals_l_2 dp_l_2 width (len + 1)) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l) ” &&
  “ forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000)) ”
  &&  (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l_2)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l_2)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
) ∨
(
forall (beads_l : (List Int)) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) ,
forall (PreH1 : (left >= (total - len))) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= (total - len))) (PreH12 : (((@Zlength Int) (beads_l)) = n)) (PreH13 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH14 : (EnergyValsDuplicated beads_l vals_l n)) (PreH15 : ((0 : Int) <= total)) (PreH16 : (width = total)) (PreH17 : (((@Zlength Int) (vals_l)) = total)) (PreH18 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH19 : (1 <= len)) (PreH20 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH21 : (2 <= len)) (PreH22 : ((0 : Int) <= left)) (PreH23 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH24 : (((@Zlength Int) (beads_l)) = n)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH27 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  TT && emp 
|--
  “ (EnergyLengthsComplete vals_l dp_l total (len + 1)) ”
  &&  emp
)

noncomputable def energyNecklace_entail_wit_16_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) ,
forall (PreH1 : (left >= (total - len))) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= (total - len))) (PreH12 : (((@Zlength Int) (beads_l)) = n)) (PreH13 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH14 : (EnergyValsDuplicated beads_l vals_l n)) (PreH15 : ((0 : Int) <= total)) (PreH16 : (width = total)) (PreH17 : (((@Zlength Int) (vals_l)) = total)) (PreH18 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH19 : (1 <= len)) (PreH20 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH21 : (2 <= len)) (PreH22 : ((0 : Int) <= left)) (PreH23 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH24 : (((@Zlength Int) (beads_l)) = n)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH27 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (EnergyLengthsComplete vals_l dp_l total (len + 1))

noncomputable def energyNecklace_entail_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) ,
forall (PreH1 : (len > n)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= (n + 1))) (PreH10 : (((@Zlength Int) (beads_l)) = n)) (PreH11 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH12 : (EnergyValsDuplicated beads_l vals_l n)) (PreH13 : ((0 : Int) <= total)) (PreH14 : (width = total)) (PreH15 : (((@Zlength Int) (vals_l)) = total)) (PreH16 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH17 : (1 <= len)) (PreH18 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH19 : (((@Zlength Int) (beads_l)) = n)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH22 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  EX vals_l_2 : (List Int), EX dp_l_2 : (List Int),
  “ (total = (2 * n)) ” &&
  “ (width = total) ” &&
  “ (4 <= n) ” &&
  “ (n <= 100) ” &&
  “ (8 <= total) ” &&
  “ (total <= 200) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 2100000000) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l_2)) = (total * width)) ” &&
  “ (EnergyValsDuplicated beads_l vals_l_2 n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (width = total) ” &&
  “ (((@Zlength Int) (vals_l_2)) = total) ” &&
  “ (((@Zlength Int) (dp_l_2)) = (total * width)) ” &&
  “ (1 <= (n + 1)) ” &&
  “ (EnergyLengthsComplete vals_l_2 dp_l_2 width (n + 1)) ” &&
  “ (EnergyValsDuplicated beads_l vals_l_2 n) ” &&
  “ (((@Zlength Int) (dp_l_2)) = (total * width)) ” &&
  “ (width = total) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 2100000000) ” &&
  “ (EnergyAnswerBest vals_l_2 n (0 : Int) (0 : Int)) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l) ” &&
  “ forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000)) ”
  &&  (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l_2)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l_2)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
) ∨
(
forall (beads_l : (List Int)) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) ,
forall (PreH1 : (len > n)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= (n + 1))) (PreH10 : (((@Zlength Int) (beads_l)) = n)) (PreH11 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH12 : (EnergyValsDuplicated beads_l vals_l n)) (PreH13 : ((0 : Int) <= total)) (PreH14 : (width = total)) (PreH15 : (((@Zlength Int) (vals_l)) = total)) (PreH16 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH17 : (1 <= len)) (PreH18 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH19 : (((@Zlength Int) (beads_l)) = n)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH22 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  TT && emp 
|--
  “ (EnergyAnswerBest vals_l n (0 : Int) (0 : Int)) ” &&
  “ (EnergyLengthsComplete vals_l dp_l total (n + 1)) ”
  &&  emp
)

noncomputable def energyNecklace_entail_wit_17_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) ,
forall (PreH1 : (len > n)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= (n + 1))) (PreH10 : (((@Zlength Int) (beads_l)) = n)) (PreH11 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH12 : (EnergyValsDuplicated beads_l vals_l n)) (PreH13 : ((0 : Int) <= total)) (PreH14 : (width = total)) (PreH15 : (((@Zlength Int) (vals_l)) = total)) (PreH16 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH17 : (1 <= len)) (PreH18 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH19 : (((@Zlength Int) (beads_l)) = n)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH22 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (EnergyAnswerBest vals_l n (0 : Int) (0 : Int))

noncomputable def energyNecklace_entail_wit_17_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) ,
forall (PreH1 : (len > n)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (2 <= len)) (PreH9 : (len <= (n + 1))) (PreH10 : (((@Zlength Int) (beads_l)) = n)) (PreH11 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH12 : (EnergyValsDuplicated beads_l vals_l n)) (PreH13 : ((0 : Int) <= total)) (PreH14 : (width = total)) (PreH15 : (((@Zlength Int) (vals_l)) = total)) (PreH16 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH17 : (1 <= len)) (PreH18 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH19 : (((@Zlength Int) (beads_l)) = n)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH22 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (EnergyLengthsComplete vals_l dp_l total (n + 1))

noncomputable def energyNecklace_entail_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (start : Int) (answer : Int) ,
forall (PreH1 : (start < n)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : ((0 : Int) <= start)) (PreH9 : (start <= n)) (PreH10 : ((0 : Int) <= answer)) (PreH11 : (answer <= 2100000000)) (PreH12 : (((@Zlength Int) (beads_l)) = n)) (PreH13 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH14 : (EnergyValsDuplicated beads_l vals_l n)) (PreH15 : ((0 : Int) <= total)) (PreH16 : (width = total)) (PreH17 : (((@Zlength Int) (vals_l)) = total)) (PreH18 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH19 : (1 <= (n + 1))) (PreH20 : (EnergyLengthsComplete vals_l dp_l width (n + 1))) (PreH21 : (EnergyValsDuplicated beads_l vals_l n)) (PreH22 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH23 : (width = total)) (PreH24 : ((0 : Int) <= start)) (PreH25 : (start <= n)) (PreH26 : ((0 : Int) <= answer)) (PreH27 : (answer <= 2100000000)) (PreH28 : (EnergyAnswerBest vals_l n start answer)) (PreH29 : (((@Zlength Int) (beads_l)) = n)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH32 : forall (ev : (List Int)), forall (start_2 : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start_2)) ∧ (start_2 < n)) ∧ (EnergyIntervalPlan ev start_2 ((start_2 + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  EX vals_l_2 : (List Int), EX dp_l_2 : (List Int),
  “ (total = (2 * n)) ” &&
  “ (width = total) ” &&
  “ (4 <= n) ” &&
  “ (n <= 100) ” &&
  “ (8 <= total) ” &&
  “ (total <= 200) ” &&
  “ ((0 : Int) <= start) ” &&
  “ (start < n) ” &&
  “ ((0 : Int) <= ((((start * width) + start) + n) - 1)) ” &&
  “ (((((start * width) + start) + n) - 1) < (total * width)) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l_2)) = (total * width)) ” &&
  “ (EnergyValsDuplicated beads_l vals_l_2 n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (width = total) ” &&
  “ (((@Zlength Int) (vals_l_2)) = total) ” &&
  “ (((@Zlength Int) (dp_l_2)) = (total * width)) ” &&
  “ (1 <= (n + 1)) ” &&
  “ (EnergyLengthsComplete vals_l_2 dp_l_2 width (n + 1)) ” &&
  “ (EnergyValsDuplicated beads_l vals_l_2 n) ” &&
  “ (((@Zlength Int) (dp_l_2)) = (total * width)) ” &&
  “ (width = total) ” &&
  “ ((0 : Int) <= start) ” &&
  “ (start <= n) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= 2100000000) ” &&
  “ (EnergyAnswerBest vals_l_2 n start answer) ” &&
  “ (EnergyIntervalBest vals_l_2 start ((start + n) - 1) (Znth ((((start * width) + start) + n) - 1) dp_l_2 (0 : Int))) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l) ” &&
  “ forall (ev : (List Int)), forall (start_2 : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start_2)) ∧ (start_2 < n)) ∧ (EnergyIntervalPlan ev start_2 ((start_2 + n) - 1) energy)) -> (energy <= 2100000000)) ”
  &&  (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l_2)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l_2)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
) ∨
(
forall (beads_l : (List Int)) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (start : Int) (answer : Int) ,
forall (PreH1 : (start < n)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : ((0 : Int) <= start)) (PreH9 : (start <= n)) (PreH10 : ((0 : Int) <= answer)) (PreH11 : (answer <= 2100000000)) (PreH12 : (((@Zlength Int) (beads_l)) = n)) (PreH13 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH14 : (EnergyValsDuplicated beads_l vals_l n)) (PreH15 : ((0 : Int) <= total)) (PreH16 : (width = total)) (PreH17 : (((@Zlength Int) (vals_l)) = total)) (PreH18 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH19 : (1 <= (n + 1))) (PreH20 : (EnergyLengthsComplete vals_l dp_l width (n + 1))) (PreH21 : (EnergyValsDuplicated beads_l vals_l n)) (PreH22 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH23 : (width = total)) (PreH24 : ((0 : Int) <= start)) (PreH25 : (start <= n)) (PreH26 : ((0 : Int) <= answer)) (PreH27 : (answer <= 2100000000)) (PreH28 : (EnergyAnswerBest vals_l n start answer)) (PreH29 : (((@Zlength Int) (beads_l)) = n)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH32 : forall (ev : (List Int)), forall (start_2 : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start_2)) ∧ (start_2 < n)) ∧ (EnergyIntervalPlan ev start_2 ((start_2 + n) - 1) energy)) -> (energy <= 2100000000))) ,
  TT && emp 
|--
  “ (EnergyIntervalBest vals_l start ((start + n) - 1) (Znth ((((start * total) + start) + n) - 1) dp_l (0 : Int))) ” &&
  “ (((((start * total) + start) + n) - 1) < ((2 * n) * total)) ”
  &&  emp
)

noncomputable def energyNecklace_entail_wit_18_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (start : Int) (answer : Int) ,
forall (PreH1 : (start < n)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : ((0 : Int) <= start)) (PreH9 : (start <= n)) (PreH10 : ((0 : Int) <= answer)) (PreH11 : (answer <= 2100000000)) (PreH12 : (((@Zlength Int) (beads_l)) = n)) (PreH13 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH14 : (EnergyValsDuplicated beads_l vals_l n)) (PreH15 : ((0 : Int) <= total)) (PreH16 : (width = total)) (PreH17 : (((@Zlength Int) (vals_l)) = total)) (PreH18 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH19 : (1 <= (n + 1))) (PreH20 : (EnergyLengthsComplete vals_l dp_l width (n + 1))) (PreH21 : (EnergyValsDuplicated beads_l vals_l n)) (PreH22 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH23 : (width = total)) (PreH24 : ((0 : Int) <= start)) (PreH25 : (start <= n)) (PreH26 : ((0 : Int) <= answer)) (PreH27 : (answer <= 2100000000)) (PreH28 : (EnergyAnswerBest vals_l n start answer)) (PreH29 : (((@Zlength Int) (beads_l)) = n)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH32 : forall (ev : (List Int)), forall (start_2 : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start_2)) ∧ (start_2 < n)) ∧ (EnergyIntervalPlan ev start_2 ((start_2 + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (EnergyIntervalBest vals_l start ((start + n) - 1) (Znth ((((start * total) + start) + n) - 1) dp_l (0 : Int)))

noncomputable def energyNecklace_entail_wit_18_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (start : Int) (answer : Int) ,
forall (PreH1 : (start < n)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : ((0 : Int) <= start)) (PreH9 : (start <= n)) (PreH10 : ((0 : Int) <= answer)) (PreH11 : (answer <= 2100000000)) (PreH12 : (((@Zlength Int) (beads_l)) = n)) (PreH13 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH14 : (EnergyValsDuplicated beads_l vals_l n)) (PreH15 : ((0 : Int) <= total)) (PreH16 : (width = total)) (PreH17 : (((@Zlength Int) (vals_l)) = total)) (PreH18 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH19 : (1 <= (n + 1))) (PreH20 : (EnergyLengthsComplete vals_l dp_l width (n + 1))) (PreH21 : (EnergyValsDuplicated beads_l vals_l n)) (PreH22 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH23 : (width = total)) (PreH24 : ((0 : Int) <= start)) (PreH25 : (start <= n)) (PreH26 : ((0 : Int) <= answer)) (PreH27 : (answer <= 2100000000)) (PreH28 : (EnergyAnswerBest vals_l n start answer)) (PreH29 : (((@Zlength Int) (beads_l)) = n)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH32 : forall (ev : (List Int)), forall (start_2 : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start_2)) ∧ (start_2 < n)) ∧ (EnergyIntervalPlan ev start_2 ((start_2 + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (((((start * total) + start) + n) - 1) < ((2 * n) * total))

noncomputable def energyNecklace_entail_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (start : Int) (answer : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start < n)) (PreH9 : ((0 : Int) <= ((((start * width) + start) + n) - 1))) (PreH10 : (((((start * width) + start) + n) - 1) < (total * width))) (PreH11 : (((@Zlength Int) (beads_l)) = n)) (PreH12 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH13 : (EnergyValsDuplicated beads_l vals_l n)) (PreH14 : ((0 : Int) <= total)) (PreH15 : (width = total)) (PreH16 : (((@Zlength Int) (vals_l)) = total)) (PreH17 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH18 : (1 <= (n + 1))) (PreH19 : (EnergyLengthsComplete vals_l dp_l width (n + 1))) (PreH20 : (EnergyValsDuplicated beads_l vals_l n)) (PreH21 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH22 : (width = total)) (PreH23 : ((0 : Int) <= start)) (PreH24 : (start <= n)) (PreH25 : ((0 : Int) <= answer)) (PreH26 : (answer <= 2100000000)) (PreH27 : (EnergyAnswerBest vals_l n start answer)) (PreH28 : (EnergyIntervalBest vals_l start ((start + n) - 1) (Znth ((((start * width) + start) + n) - 1) dp_l (0 : Int)))) (PreH29 : (((@Zlength Int) (beads_l)) = n)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH32 : forall (ev : (List Int)), forall (start_2 : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start_2)) ∧ (start_2 < n)) ∧ (EnergyIntervalPlan ev start_2 ((start_2 + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  EX vals_l_2 : (List Int), EX dp_l_2 : (List Int),
  “ (total = (2 * n)) ” &&
  “ (width = total) ” &&
  “ (4 <= n) ” &&
  “ (n <= 100) ” &&
  “ (8 <= total) ” &&
  “ (total <= 200) ” &&
  “ ((0 : Int) <= start) ” &&
  “ (start < n) ” &&
  “ ((Znth ((((start * width) + start) + n) - 1) dp_l (0 : Int)) = (Znth ((((start * width) + start) + n) - 1) dp_l_2 (0 : Int))) ” &&
  “ ((0 : Int) <= (Znth ((((start * width) + start) + n) - 1) dp_l (0 : Int))) ” &&
  “ ((Znth ((((start * width) + start) + n) - 1) dp_l (0 : Int)) <= 2100000000) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l_2)) = (total * width)) ” &&
  “ (EnergyValsDuplicated beads_l vals_l_2 n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (width = total) ” &&
  “ (((@Zlength Int) (vals_l_2)) = total) ” &&
  “ (((@Zlength Int) (dp_l_2)) = (total * width)) ” &&
  “ (1 <= (n + 1)) ” &&
  “ (EnergyLengthsComplete vals_l_2 dp_l_2 width (n + 1)) ” &&
  “ (EnergyValsDuplicated beads_l vals_l_2 n) ” &&
  “ (((@Zlength Int) (dp_l_2)) = (total * width)) ” &&
  “ (width = total) ” &&
  “ ((0 : Int) <= start) ” &&
  “ (start <= n) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= 2100000000) ” &&
  “ (EnergyAnswerBest vals_l_2 n start answer) ” &&
  “ (EnergyIntervalBest vals_l_2 start ((start + n) - 1) (Znth ((((start * width) + start) + n) - 1) dp_l (0 : Int))) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l) ” &&
  “ forall (ev : (List Int)), forall (start_2 : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start_2)) ∧ (start_2 < n)) ∧ (EnergyIntervalPlan ev start_2 ((start_2 + n) - 1) energy)) -> (energy <= 2100000000)) ”
  &&  (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l_2)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l_2)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
) ∨
(
forall (beads_l : (List Int)) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (start : Int) (answer : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start < n)) (PreH9 : ((0 : Int) <= ((((start * width) + start) + n) - 1))) (PreH10 : (((((start * width) + start) + n) - 1) < (total * width))) (PreH11 : (((@Zlength Int) (beads_l)) = n)) (PreH12 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH13 : (EnergyValsDuplicated beads_l vals_l n)) (PreH14 : ((0 : Int) <= total)) (PreH15 : (width = total)) (PreH16 : (((@Zlength Int) (vals_l)) = total)) (PreH17 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH18 : (1 <= (n + 1))) (PreH19 : (EnergyLengthsComplete vals_l dp_l width (n + 1))) (PreH20 : (EnergyValsDuplicated beads_l vals_l n)) (PreH21 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH22 : (width = total)) (PreH23 : ((0 : Int) <= start)) (PreH24 : (start <= n)) (PreH25 : ((0 : Int) <= answer)) (PreH26 : (answer <= 2100000000)) (PreH27 : (EnergyAnswerBest vals_l n start answer)) (PreH28 : (EnergyIntervalBest vals_l start ((start + n) - 1) (Znth ((((start * width) + start) + n) - 1) dp_l (0 : Int)))) (PreH29 : (((@Zlength Int) (beads_l)) = n)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH32 : forall (ev : (List Int)), forall (start_2 : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start_2)) ∧ (start_2 < n)) ∧ (EnergyIntervalPlan ev start_2 ((start_2 + n) - 1) energy)) -> (energy <= 2100000000))) ,
  TT && emp 
|--
  “ ((Znth ((((start * total) + start) + n) - 1) dp_l (0 : Int)) <= 2100000000) ” &&
  “ ((0 : Int) <= (Znth ((((start * total) + start) + n) - 1) dp_l (0 : Int))) ”
  &&  emp
)

noncomputable def energyNecklace_entail_wit_19_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (start : Int) (answer : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start < n)) (PreH9 : ((0 : Int) <= ((((start * width) + start) + n) - 1))) (PreH10 : (((((start * width) + start) + n) - 1) < (total * width))) (PreH11 : (((@Zlength Int) (beads_l)) = n)) (PreH12 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH13 : (EnergyValsDuplicated beads_l vals_l n)) (PreH14 : ((0 : Int) <= total)) (PreH15 : (width = total)) (PreH16 : (((@Zlength Int) (vals_l)) = total)) (PreH17 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH18 : (1 <= (n + 1))) (PreH19 : (EnergyLengthsComplete vals_l dp_l width (n + 1))) (PreH20 : (EnergyValsDuplicated beads_l vals_l n)) (PreH21 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH22 : (width = total)) (PreH23 : ((0 : Int) <= start)) (PreH24 : (start <= n)) (PreH25 : ((0 : Int) <= answer)) (PreH26 : (answer <= 2100000000)) (PreH27 : (EnergyAnswerBest vals_l n start answer)) (PreH28 : (EnergyIntervalBest vals_l start ((start + n) - 1) (Znth ((((start * width) + start) + n) - 1) dp_l (0 : Int)))) (PreH29 : (((@Zlength Int) (beads_l)) = n)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH32 : forall (ev : (List Int)), forall (start_2 : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start_2)) ∧ (start_2 < n)) ∧ (EnergyIntervalPlan ev start_2 ((start_2 + n) - 1) energy)) -> (energy <= 2100000000))) ,
  ((Znth ((((start * total) + start) + n) - 1) dp_l (0 : Int)) <= 2100000000)

noncomputable def energyNecklace_entail_wit_19_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (start : Int) (answer : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start < n)) (PreH9 : ((0 : Int) <= ((((start * width) + start) + n) - 1))) (PreH10 : (((((start * width) + start) + n) - 1) < (total * width))) (PreH11 : (((@Zlength Int) (beads_l)) = n)) (PreH12 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH13 : (EnergyValsDuplicated beads_l vals_l n)) (PreH14 : ((0 : Int) <= total)) (PreH15 : (width = total)) (PreH16 : (((@Zlength Int) (vals_l)) = total)) (PreH17 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH18 : (1 <= (n + 1))) (PreH19 : (EnergyLengthsComplete vals_l dp_l width (n + 1))) (PreH20 : (EnergyValsDuplicated beads_l vals_l n)) (PreH21 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH22 : (width = total)) (PreH23 : ((0 : Int) <= start)) (PreH24 : (start <= n)) (PreH25 : ((0 : Int) <= answer)) (PreH26 : (answer <= 2100000000)) (PreH27 : (EnergyAnswerBest vals_l n start answer)) (PreH28 : (EnergyIntervalBest vals_l start ((start + n) - 1) (Znth ((((start * width) + start) + n) - 1) dp_l (0 : Int)))) (PreH29 : (((@Zlength Int) (beads_l)) = n)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH32 : forall (ev : (List Int)), forall (start_2 : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start_2)) ∧ (start_2 < n)) ∧ (EnergyIntervalPlan ev start_2 ((start_2 + n) - 1) energy)) -> (energy <= 2100000000))) ,
  ((0 : Int) <= (Znth ((((start * total) + start) + n) - 1) dp_l (0 : Int)))

noncomputable def energyNecklace_entail_wit_20_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (start : Int) (value : Int) (answer : Int) ,
forall (PreH1 : (value > answer)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : ((0 : Int) <= start)) (PreH9 : (start < n)) (PreH10 : (value = (Znth ((((start * width) + start) + n) - 1) dp_l (0 : Int)))) (PreH11 : ((0 : Int) <= value)) (PreH12 : (value <= 2100000000)) (PreH13 : (((@Zlength Int) (beads_l)) = n)) (PreH14 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH15 : (EnergyValsDuplicated beads_l vals_l n)) (PreH16 : ((0 : Int) <= total)) (PreH17 : (width = total)) (PreH18 : (((@Zlength Int) (vals_l)) = total)) (PreH19 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH20 : (1 <= (n + 1))) (PreH21 : (EnergyLengthsComplete vals_l dp_l width (n + 1))) (PreH22 : (EnergyValsDuplicated beads_l vals_l n)) (PreH23 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH24 : (width = total)) (PreH25 : ((0 : Int) <= start)) (PreH26 : (start <= n)) (PreH27 : ((0 : Int) <= answer)) (PreH28 : (answer <= 2100000000)) (PreH29 : (EnergyAnswerBest vals_l n start answer)) (PreH30 : (EnergyIntervalBest vals_l start ((start + n) - 1) value)) (PreH31 : (((@Zlength Int) (beads_l)) = n)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH34 : forall (ev : (List Int)), forall (start_2 : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start_2)) ∧ (start_2 < n)) ∧ (EnergyIntervalPlan ev start_2 ((start_2 + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  EX vals_l_2 : (List Int), EX dp_l_2 : (List Int),
  “ (total = (2 * n)) ” &&
  “ (width = total) ” &&
  “ (4 <= n) ” &&
  “ (n <= 100) ” &&
  “ (8 <= total) ” &&
  “ (total <= 200) ” &&
  “ ((0 : Int) <= start) ” &&
  “ (start < n) ” &&
  “ (value = (Znth ((((start * width) + start) + n) - 1) dp_l_2 (0 : Int))) ” &&
  “ ((0 : Int) <= value) ” &&
  “ (value <= 2100000000) ” &&
  “ ((0 : Int) <= value) ” &&
  “ (value <= 2100000000) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l_2)) = (total * width)) ” &&
  “ (EnergyValsDuplicated beads_l vals_l_2 n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (width = total) ” &&
  “ (((@Zlength Int) (vals_l_2)) = total) ” &&
  “ (((@Zlength Int) (dp_l_2)) = (total * width)) ” &&
  “ (1 <= (n + 1)) ” &&
  “ (EnergyLengthsComplete vals_l_2 dp_l_2 width (n + 1)) ” &&
  “ (EnergyIntervalBest vals_l_2 start ((start + n) - 1) value) ” &&
  “ (EnergyValsDuplicated beads_l vals_l_2 n) ” &&
  “ (((@Zlength Int) (dp_l_2)) = (total * width)) ” &&
  “ (width = total) ” &&
  “ ((0 : Int) <= (start + 1)) ” &&
  “ ((start + 1) <= n) ” &&
  “ ((0 : Int) <= value) ” &&
  “ (value <= 2100000000) ” &&
  “ (EnergyAnswerBest vals_l_2 n (start + 1) value) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l) ” &&
  “ forall (ev : (List Int)), forall (start_2 : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start_2)) ∧ (start_2 < n)) ∧ (EnergyIntervalPlan ev start_2 ((start_2 + n) - 1) energy)) -> (energy <= 2100000000)) ”
  &&  (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l_2)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l_2)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
) ∨
(
forall (beads_l : (List Int)) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (start : Int) (value : Int) (answer : Int) ,
forall (PreH1 : (value > answer)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : ((0 : Int) <= start)) (PreH9 : (start < n)) (PreH10 : (value = (Znth ((((start * width) + start) + n) - 1) dp_l (0 : Int)))) (PreH11 : ((0 : Int) <= value)) (PreH12 : (value <= 2100000000)) (PreH13 : (((@Zlength Int) (beads_l)) = n)) (PreH14 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH15 : (EnergyValsDuplicated beads_l vals_l n)) (PreH16 : ((0 : Int) <= total)) (PreH17 : (width = total)) (PreH18 : (((@Zlength Int) (vals_l)) = total)) (PreH19 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH20 : (1 <= (n + 1))) (PreH21 : (EnergyLengthsComplete vals_l dp_l width (n + 1))) (PreH22 : (EnergyValsDuplicated beads_l vals_l n)) (PreH23 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH24 : (width = total)) (PreH25 : ((0 : Int) <= start)) (PreH26 : (start <= n)) (PreH27 : ((0 : Int) <= answer)) (PreH28 : (answer <= 2100000000)) (PreH29 : (EnergyAnswerBest vals_l n start answer)) (PreH30 : (EnergyIntervalBest vals_l start ((start + n) - 1) value)) (PreH31 : (((@Zlength Int) (beads_l)) = n)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH34 : forall (ev : (List Int)), forall (start_2 : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start_2)) ∧ (start_2 < n)) ∧ (EnergyIntervalPlan ev start_2 ((start_2 + n) - 1) energy)) -> (energy <= 2100000000))) ,
  TT && emp 
|--
  “ (EnergyAnswerBest vals_l n (start + 1) value) ”
  &&  emp
)

noncomputable def energyNecklace_entail_wit_20_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (start : Int) (value : Int) (answer : Int) ,
forall (PreH1 : (value > answer)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : ((0 : Int) <= start)) (PreH9 : (start < n)) (PreH10 : (value = (Znth ((((start * width) + start) + n) - 1) dp_l (0 : Int)))) (PreH11 : ((0 : Int) <= value)) (PreH12 : (value <= 2100000000)) (PreH13 : (((@Zlength Int) (beads_l)) = n)) (PreH14 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH15 : (EnergyValsDuplicated beads_l vals_l n)) (PreH16 : ((0 : Int) <= total)) (PreH17 : (width = total)) (PreH18 : (((@Zlength Int) (vals_l)) = total)) (PreH19 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH20 : (1 <= (n + 1))) (PreH21 : (EnergyLengthsComplete vals_l dp_l width (n + 1))) (PreH22 : (EnergyValsDuplicated beads_l vals_l n)) (PreH23 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH24 : (width = total)) (PreH25 : ((0 : Int) <= start)) (PreH26 : (start <= n)) (PreH27 : ((0 : Int) <= answer)) (PreH28 : (answer <= 2100000000)) (PreH29 : (EnergyAnswerBest vals_l n start answer)) (PreH30 : (EnergyIntervalBest vals_l start ((start + n) - 1) value)) (PreH31 : (((@Zlength Int) (beads_l)) = n)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH34 : forall (ev : (List Int)), forall (start_2 : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start_2)) ∧ (start_2 < n)) ∧ (EnergyIntervalPlan ev start_2 ((start_2 + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (EnergyAnswerBest vals_l n (start + 1) value)

noncomputable def energyNecklace_entail_wit_20_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (start : Int) (value : Int) (answer : Int) ,
forall (PreH1 : (value <= answer)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : ((0 : Int) <= start)) (PreH9 : (start < n)) (PreH10 : (value = (Znth ((((start * width) + start) + n) - 1) dp_l (0 : Int)))) (PreH11 : ((0 : Int) <= value)) (PreH12 : (value <= 2100000000)) (PreH13 : (((@Zlength Int) (beads_l)) = n)) (PreH14 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH15 : (EnergyValsDuplicated beads_l vals_l n)) (PreH16 : ((0 : Int) <= total)) (PreH17 : (width = total)) (PreH18 : (((@Zlength Int) (vals_l)) = total)) (PreH19 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH20 : (1 <= (n + 1))) (PreH21 : (EnergyLengthsComplete vals_l dp_l width (n + 1))) (PreH22 : (EnergyValsDuplicated beads_l vals_l n)) (PreH23 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH24 : (width = total)) (PreH25 : ((0 : Int) <= start)) (PreH26 : (start <= n)) (PreH27 : ((0 : Int) <= answer)) (PreH28 : (answer <= 2100000000)) (PreH29 : (EnergyAnswerBest vals_l n start answer)) (PreH30 : (EnergyIntervalBest vals_l start ((start + n) - 1) value)) (PreH31 : (((@Zlength Int) (beads_l)) = n)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH34 : forall (ev : (List Int)), forall (start_2 : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start_2)) ∧ (start_2 < n)) ∧ (EnergyIntervalPlan ev start_2 ((start_2 + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  EX vals_l_2 : (List Int), EX dp_l_2 : (List Int),
  “ (total = (2 * n)) ” &&
  “ (width = total) ” &&
  “ (4 <= n) ” &&
  “ (n <= 100) ” &&
  “ (8 <= total) ” &&
  “ (total <= 200) ” &&
  “ ((0 : Int) <= start) ” &&
  “ (start < n) ” &&
  “ (value = (Znth ((((start * width) + start) + n) - 1) dp_l_2 (0 : Int))) ” &&
  “ ((0 : Int) <= value) ” &&
  “ (value <= 2100000000) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= 2100000000) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l_2)) = (total * width)) ” &&
  “ (EnergyValsDuplicated beads_l vals_l_2 n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (width = total) ” &&
  “ (((@Zlength Int) (vals_l_2)) = total) ” &&
  “ (((@Zlength Int) (dp_l_2)) = (total * width)) ” &&
  “ (1 <= (n + 1)) ” &&
  “ (EnergyLengthsComplete vals_l_2 dp_l_2 width (n + 1)) ” &&
  “ (EnergyIntervalBest vals_l_2 start ((start + n) - 1) value) ” &&
  “ (EnergyValsDuplicated beads_l vals_l_2 n) ” &&
  “ (((@Zlength Int) (dp_l_2)) = (total * width)) ” &&
  “ (width = total) ” &&
  “ ((0 : Int) <= (start + 1)) ” &&
  “ ((start + 1) <= n) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= 2100000000) ” &&
  “ (EnergyAnswerBest vals_l_2 n (start + 1) answer) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l) ” &&
  “ forall (ev : (List Int)), forall (start_2 : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start_2)) ∧ (start_2 < n)) ∧ (EnergyIntervalPlan ev start_2 ((start_2 + n) - 1) energy)) -> (energy <= 2100000000)) ”
  &&  (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l_2)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l_2)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
) ∨
(
forall (beads_l : (List Int)) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (start : Int) (value : Int) (answer : Int) ,
forall (PreH1 : (value <= answer)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : ((0 : Int) <= start)) (PreH9 : (start < n)) (PreH10 : (value = (Znth ((((start * width) + start) + n) - 1) dp_l (0 : Int)))) (PreH11 : ((0 : Int) <= value)) (PreH12 : (value <= 2100000000)) (PreH13 : (((@Zlength Int) (beads_l)) = n)) (PreH14 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH15 : (EnergyValsDuplicated beads_l vals_l n)) (PreH16 : ((0 : Int) <= total)) (PreH17 : (width = total)) (PreH18 : (((@Zlength Int) (vals_l)) = total)) (PreH19 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH20 : (1 <= (n + 1))) (PreH21 : (EnergyLengthsComplete vals_l dp_l width (n + 1))) (PreH22 : (EnergyValsDuplicated beads_l vals_l n)) (PreH23 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH24 : (width = total)) (PreH25 : ((0 : Int) <= start)) (PreH26 : (start <= n)) (PreH27 : ((0 : Int) <= answer)) (PreH28 : (answer <= 2100000000)) (PreH29 : (EnergyAnswerBest vals_l n start answer)) (PreH30 : (EnergyIntervalBest vals_l start ((start + n) - 1) value)) (PreH31 : (((@Zlength Int) (beads_l)) = n)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH34 : forall (ev : (List Int)), forall (start_2 : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start_2)) ∧ (start_2 < n)) ∧ (EnergyIntervalPlan ev start_2 ((start_2 + n) - 1) energy)) -> (energy <= 2100000000))) ,
  TT && emp 
|--
  “ (EnergyAnswerBest vals_l n (start + 1) answer) ”
  &&  emp
)

noncomputable def energyNecklace_entail_wit_20_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (start : Int) (value : Int) (answer : Int) ,
forall (PreH1 : (value <= answer)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : ((0 : Int) <= start)) (PreH9 : (start < n)) (PreH10 : (value = (Znth ((((start * width) + start) + n) - 1) dp_l (0 : Int)))) (PreH11 : ((0 : Int) <= value)) (PreH12 : (value <= 2100000000)) (PreH13 : (((@Zlength Int) (beads_l)) = n)) (PreH14 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH15 : (EnergyValsDuplicated beads_l vals_l n)) (PreH16 : ((0 : Int) <= total)) (PreH17 : (width = total)) (PreH18 : (((@Zlength Int) (vals_l)) = total)) (PreH19 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH20 : (1 <= (n + 1))) (PreH21 : (EnergyLengthsComplete vals_l dp_l width (n + 1))) (PreH22 : (EnergyValsDuplicated beads_l vals_l n)) (PreH23 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH24 : (width = total)) (PreH25 : ((0 : Int) <= start)) (PreH26 : (start <= n)) (PreH27 : ((0 : Int) <= answer)) (PreH28 : (answer <= 2100000000)) (PreH29 : (EnergyAnswerBest vals_l n start answer)) (PreH30 : (EnergyIntervalBest vals_l start ((start + n) - 1) value)) (PreH31 : (((@Zlength Int) (beads_l)) = n)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH34 : forall (ev : (List Int)), forall (start_2 : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start_2)) ∧ (start_2 < n)) ∧ (EnergyIntervalPlan ev start_2 ((start_2 + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (EnergyAnswerBest vals_l n (start + 1) answer)

noncomputable def energyNecklace_entail_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (start : Int) (value : Int) (answer : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start < n)) (PreH9 : (value = (Znth ((((start * width) + start) + n) - 1) dp_l (0 : Int)))) (PreH10 : ((0 : Int) <= value)) (PreH11 : (value <= 2100000000)) (PreH12 : ((0 : Int) <= answer)) (PreH13 : (answer <= 2100000000)) (PreH14 : (((@Zlength Int) (beads_l)) = n)) (PreH15 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH16 : (EnergyValsDuplicated beads_l vals_l n)) (PreH17 : ((0 : Int) <= total)) (PreH18 : (width = total)) (PreH19 : (((@Zlength Int) (vals_l)) = total)) (PreH20 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH21 : (1 <= (n + 1))) (PreH22 : (EnergyLengthsComplete vals_l dp_l width (n + 1))) (PreH23 : (EnergyIntervalBest vals_l start ((start + n) - 1) value)) (PreH24 : (EnergyValsDuplicated beads_l vals_l n)) (PreH25 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH26 : (width = total)) (PreH27 : ((0 : Int) <= (start + 1))) (PreH28 : ((start + 1) <= n)) (PreH29 : ((0 : Int) <= answer)) (PreH30 : (answer <= 2100000000)) (PreH31 : (EnergyAnswerBest vals_l n (start + 1) answer)) (PreH32 : (((@Zlength Int) (beads_l)) = n)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH35 : forall (ev : (List Int)), forall (start_2 : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start_2)) ∧ (start_2 < n)) ∧ (EnergyIntervalPlan ev start_2 ((start_2 + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  EX vals_l_2 : (List Int), EX dp_l_2 : (List Int),
  “ (total = (2 * n)) ” &&
  “ (width = total) ” &&
  “ (4 <= n) ” &&
  “ (n <= 100) ” &&
  “ (8 <= total) ” &&
  “ (total <= 200) ” &&
  “ ((0 : Int) <= (start + 1)) ” &&
  “ ((start + 1) <= n) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= 2100000000) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l_2)) = (total * width)) ” &&
  “ (EnergyValsDuplicated beads_l vals_l_2 n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (width = total) ” &&
  “ (((@Zlength Int) (vals_l_2)) = total) ” &&
  “ (((@Zlength Int) (dp_l_2)) = (total * width)) ” &&
  “ (1 <= (n + 1)) ” &&
  “ (EnergyLengthsComplete vals_l_2 dp_l_2 width (n + 1)) ” &&
  “ (EnergyValsDuplicated beads_l vals_l_2 n) ” &&
  “ (((@Zlength Int) (dp_l_2)) = (total * width)) ” &&
  “ (width = total) ” &&
  “ ((0 : Int) <= (start + 1)) ” &&
  “ ((start + 1) <= n) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= 2100000000) ” &&
  “ (EnergyAnswerBest vals_l_2 n (start + 1) answer) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l) ” &&
  “ forall (ev : (List Int)), forall (start_2 : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start_2)) ∧ (start_2 < n)) ∧ (EnergyIntervalPlan ev start_2 ((start_2 + n) - 1) energy)) -> (energy <= 2100000000)) ”
  &&  (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l_2)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l_2)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)

noncomputable def energyNecklace_entail_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (start : Int) (answer : Int) ,
forall (PreH1 : (start >= n)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : ((0 : Int) <= start)) (PreH9 : (start <= n)) (PreH10 : ((0 : Int) <= answer)) (PreH11 : (answer <= 2100000000)) (PreH12 : (((@Zlength Int) (beads_l)) = n)) (PreH13 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH14 : (EnergyValsDuplicated beads_l vals_l n)) (PreH15 : ((0 : Int) <= total)) (PreH16 : (width = total)) (PreH17 : (((@Zlength Int) (vals_l)) = total)) (PreH18 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH19 : (1 <= (n + 1))) (PreH20 : (EnergyLengthsComplete vals_l dp_l width (n + 1))) (PreH21 : (EnergyValsDuplicated beads_l vals_l n)) (PreH22 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH23 : (width = total)) (PreH24 : ((0 : Int) <= start)) (PreH25 : (start <= n)) (PreH26 : ((0 : Int) <= answer)) (PreH27 : (answer <= 2100000000)) (PreH28 : (EnergyAnswerBest vals_l n start answer)) (PreH29 : (((@Zlength Int) (beads_l)) = n)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH32 : forall (ev : (List Int)), forall (start_2 : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start_2)) ∧ (start_2 < n)) ∧ (EnergyIntervalPlan ev start_2 ((start_2 + n) - 1) energy)) -> (energy <= 2100000000))) ,
  ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ (EnergyNecklaceAnswer beads_l n answer) ”
  &&  (intArray.full beads n beads_l)
  ** (intArray.undef_full ( &( "vals" ) ) 200)
  ** (intArray.undef_full ( &( "dp" ) ) 40000)
  ** ((( &( "total" ) )) # Int |->_)
  ** ((( &( "width" ) )) # Int |->_)
  ** ((( &( "answer" ) )) # Int |->_)
) ∨
(
forall (beads_l : (List Int)) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (start : Int) (answer : Int) ,
forall (PreH1 : (start >= n)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : ((0 : Int) <= start)) (PreH9 : (start <= n)) (PreH10 : ((0 : Int) <= answer)) (PreH11 : (answer <= 2100000000)) (PreH12 : (((@Zlength Int) (beads_l)) = n)) (PreH13 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH14 : (EnergyValsDuplicated beads_l vals_l n)) (PreH15 : ((0 : Int) <= total)) (PreH16 : (width = total)) (PreH17 : (((@Zlength Int) (vals_l)) = total)) (PreH18 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH19 : (1 <= (n + 1))) (PreH20 : (EnergyLengthsComplete vals_l dp_l width (n + 1))) (PreH21 : (EnergyValsDuplicated beads_l vals_l n)) (PreH22 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH23 : (width = total)) (PreH24 : ((0 : Int) <= start)) (PreH25 : (start <= n)) (PreH26 : ((0 : Int) <= answer)) (PreH27 : (answer <= 2100000000)) (PreH28 : (EnergyAnswerBest vals_l n start answer)) (PreH29 : (((@Zlength Int) (beads_l)) = n)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH32 : forall (ev : (List Int)), forall (start_2 : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start_2)) ∧ (start_2 < n)) ∧ (EnergyIntervalPlan ev start_2 ((start_2 + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ (EnergyNecklaceAnswer beads_l n answer) ”
  &&  (intArray.undef_full ( &( "vals" ) ) 200)
  ** (intArray.undef_full ( &( "dp" ) ) 40000)
)

noncomputable def energyNecklace_entail_wit_22_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (start : Int) (answer : Int) ,
forall (PreH1 : (start >= n)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : ((0 : Int) <= start)) (PreH9 : (start <= n)) (PreH10 : ((0 : Int) <= answer)) (PreH11 : (answer <= 2100000000)) (PreH12 : (((@Zlength Int) (beads_l)) = n)) (PreH13 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH14 : (EnergyValsDuplicated beads_l vals_l n)) (PreH15 : ((0 : Int) <= total)) (PreH16 : (width = total)) (PreH17 : (((@Zlength Int) (vals_l)) = total)) (PreH18 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH19 : (1 <= (n + 1))) (PreH20 : (EnergyLengthsComplete vals_l dp_l width (n + 1))) (PreH21 : (EnergyValsDuplicated beads_l vals_l n)) (PreH22 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH23 : (width = total)) (PreH24 : ((0 : Int) <= start)) (PreH25 : (start <= n)) (PreH26 : ((0 : Int) <= answer)) (PreH27 : (answer <= 2100000000)) (PreH28 : (EnergyAnswerBest vals_l n start answer)) (PreH29 : (((@Zlength Int) (beads_l)) = n)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH32 : forall (ev : (List Int)), forall (start_2 : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start_2)) ∧ (start_2 < n)) ∧ (EnergyIntervalPlan ev start_2 ((start_2 + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ (EnergyNecklaceAnswer beads_l n answer) ”

noncomputable def energyNecklace_entail_wit_22_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (start : Int) (answer : Int) ,
forall (PreH1 : (start >= n)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : ((0 : Int) <= start)) (PreH9 : (start <= n)) (PreH10 : ((0 : Int) <= answer)) (PreH11 : (answer <= 2100000000)) (PreH12 : (((@Zlength Int) (beads_l)) = n)) (PreH13 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH14 : (EnergyValsDuplicated beads_l vals_l n)) (PreH15 : ((0 : Int) <= total)) (PreH16 : (width = total)) (PreH17 : (((@Zlength Int) (vals_l)) = total)) (PreH18 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH19 : (1 <= (n + 1))) (PreH20 : (EnergyLengthsComplete vals_l dp_l width (n + 1))) (PreH21 : (EnergyValsDuplicated beads_l vals_l n)) (PreH22 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH23 : (width = total)) (PreH24 : ((0 : Int) <= start)) (PreH25 : (start <= n)) (PreH26 : ((0 : Int) <= answer)) (PreH27 : (answer <= 2100000000)) (PreH28 : (EnergyAnswerBest vals_l n start answer)) (PreH29 : (((@Zlength Int) (beads_l)) = n)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH32 : forall (ev : (List Int)), forall (start_2 : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start_2)) ∧ (start_2 < n)) ∧ (EnergyIntervalPlan ev start_2 ((start_2 + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  (intArray.undef_full ( &( "vals" ) ) 200)
  ** (intArray.undef_full ( &( "dp" ) ) 40000)

noncomputable def energyNecklace_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (result : Int) ,
forall (PreH1 : (EnergyNecklaceAnswer beads_l n result)) ,
  (intArray.full beads n beads_l)
|--
  “ (EnergyNecklaceAnswer beads_l n result) ”
  &&  (intArray.full beads n beads_l)

noncomputable def energyNecklace_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (total : Int) (width : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Int) (beads_l)) = n)) (PreH9 : (((@Zlength Int) (vals_l)) = i)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) ((0 : Int)) (i) (vals_l)) ((@sublist Int) ((0 : Int)) (i) (beads_l)))) (PreH13 : (((@Zlength Int) (beads_l)) = n)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH16 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.full beads n beads_l)
  ** (intArray.seg ( &( "vals" ) ) (0 : Int) i vals_l)
  ** (intArray.undef_seg ( &( "vals" ) ) i total)
  ** (intArray.undef_full ( &( "dp" ) ) (total * width))
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ (i < n) ” &&
  “ (total = (2 * n)) ” &&
  “ (width = total) ” &&
  “ (4 <= n) ” &&
  “ (n <= 100) ” &&
  “ (8 <= total) ” &&
  “ (total <= 200) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ (((@Zlength Int) (vals_l)) = i) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) ((0 : Int)) (i) (vals_l)) ((@sublist Int) ((0 : Int)) (i) (beads_l))) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l) ” &&
  “ forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000)) ”
  &&  (((beads + (i * sizeof(INT)))) # Int |-> ((Znth i beads_l (0 : Int))))
  ** (intArray.missing_i beads i (0 : Int) n beads_l)
  ** (intArray.seg ( &( "vals" ) ) (0 : Int) i vals_l)
  ** (intArray.undef_seg ( &( "vals" ) ) i total)
  ** (intArray.undef_full ( &( "dp" ) ) (total * width))
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)

noncomputable def energyNecklace_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (total : Int) (width : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Int) (beads_l)) = n)) (PreH9 : (((@Zlength Int) (vals_l)) = i)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) ((0 : Int)) (i) (vals_l)) ((@sublist Int) ((0 : Int)) (i) (beads_l)))) (PreH13 : (((@Zlength Int) (beads_l)) = n)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH16 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.full beads n beads_l)
  ** (intArray.seg ( &( "vals" ) ) (0 : Int) i vals_l)
  ** (intArray.undef_seg ( &( "vals" ) ) i total)
  ** (intArray.undef_full ( &( "dp" ) ) (total * width))
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ (i < n) ” &&
  “ (total = (2 * n)) ” &&
  “ (width = total) ” &&
  “ (4 <= n) ” &&
  “ (n <= 100) ” &&
  “ (8 <= total) ” &&
  “ (total <= 200) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ (((@Zlength Int) (vals_l)) = i) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) ((0 : Int)) (i) (vals_l)) ((@sublist Int) ((0 : Int)) (i) (beads_l))) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l) ” &&
  “ forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000)) ”
  &&  (((( &( "vals" ) ) + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "vals" ) ) (i + 1) total)
  ** (intArray.full beads n beads_l)
  ** (intArray.seg ( &( "vals" ) ) (0 : Int) i vals_l)
  ** (intArray.undef_full ( &( "dp" ) ) (total * width))
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)

noncomputable def energyNecklace_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (total : Int) (width : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Int) (beads_l)) = n)) (PreH9 : (((@Zlength Int) (vals_l)) = (n + i))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) ((0 : Int)) (n) (vals_l)) ((@sublist Int) ((0 : Int)) (n) (beads_l)))) (PreH13 : ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) (n) ((n + i)) (vals_l)) ((@sublist Int) ((0 : Int)) (i) (beads_l)))) (PreH14 : (((@Zlength Int) (beads_l)) = n)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH17 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.full beads n beads_l)
  ** (intArray.seg ( &( "vals" ) ) (0 : Int) (n + i) vals_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (n + i) total)
  ** (intArray.undef_full ( &( "dp" ) ) (total * width))
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ (i < n) ” &&
  “ (total = (2 * n)) ” &&
  “ (width = total) ” &&
  “ (4 <= n) ” &&
  “ (n <= 100) ” &&
  “ (8 <= total) ” &&
  “ (total <= 200) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ (((@Zlength Int) (vals_l)) = (n + i)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) ((0 : Int)) (n) (vals_l)) ((@sublist Int) ((0 : Int)) (n) (beads_l))) ” &&
  “ ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) (n) ((n + i)) (vals_l)) ((@sublist Int) ((0 : Int)) (i) (beads_l))) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l) ” &&
  “ forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000)) ”
  &&  (((beads + (i * sizeof(INT)))) # Int |-> ((Znth i beads_l (0 : Int))))
  ** (intArray.missing_i beads i (0 : Int) n beads_l)
  ** (intArray.seg ( &( "vals" ) ) (0 : Int) (n + i) vals_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (n + i) total)
  ** (intArray.undef_full ( &( "dp" ) ) (total * width))
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)

noncomputable def energyNecklace_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (total : Int) (width : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Int) (beads_l)) = n)) (PreH9 : (((@Zlength Int) (vals_l)) = (n + i))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) ((0 : Int)) (n) (vals_l)) ((@sublist Int) ((0 : Int)) (n) (beads_l)))) (PreH13 : ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) (n) ((n + i)) (vals_l)) ((@sublist Int) ((0 : Int)) (i) (beads_l)))) (PreH14 : (((@Zlength Int) (beads_l)) = n)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH17 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.full beads n beads_l)
  ** (intArray.seg ( &( "vals" ) ) (0 : Int) (n + i) vals_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (n + i) total)
  ** (intArray.undef_full ( &( "dp" ) ) (total * width))
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ (i < n) ” &&
  “ (total = (2 * n)) ” &&
  “ (width = total) ” &&
  “ (4 <= n) ” &&
  “ (n <= 100) ” &&
  “ (8 <= total) ” &&
  “ (total <= 200) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ (((@Zlength Int) (vals_l)) = (n + i)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) ((0 : Int)) (n) (vals_l)) ((@sublist Int) ((0 : Int)) (n) (beads_l))) ” &&
  “ ((@Forall2 Int Int) (@Eq Int) ((@sublist Int) (n) ((n + i)) (vals_l)) ((@sublist Int) ((0 : Int)) (i) (beads_l))) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l) ” &&
  “ forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000)) ”
  &&  (((( &( "vals" ) ) + ((n + i) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "vals" ) ) ((n + i) + 1) total)
  ** (intArray.full beads n beads_l)
  ** (intArray.seg ( &( "vals" ) ) (0 : Int) (n + i) vals_l)
  ** (intArray.undef_full ( &( "dp" ) ) (total * width))
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)

noncomputable def energyNecklace_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (i : Int) ,
forall (PreH1 : (i < (total * width))) (PreH2 : (total = (2 * n))) (PreH3 : (width = total)) (PreH4 : (4 <= n)) (PreH5 : (n <= 100)) (PreH6 : (8 <= total)) (PreH7 : (total <= 200)) (PreH8 : (((@Zlength Int) (beads_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = i)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= (total * width))) (PreH12 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH13 : (EnergyValsDuplicated beads_l vals_l n)) (PreH14 : (((@Zlength Int) (beads_l)) = n)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH17 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) i dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) i (total * width))
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ (i < (total * width)) ” &&
  “ (total = (2 * n)) ” &&
  “ (width = total) ” &&
  “ (4 <= n) ” &&
  “ (n <= 100) ” &&
  “ (8 <= total) ” &&
  “ (total <= 200) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l)) = i) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (total * width)) ” &&
  “ ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l) ” &&
  “ (EnergyValsDuplicated beads_l vals_l n) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l) ” &&
  “ forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000)) ”
  &&  (((( &( "dp" ) ) + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) (total * width))
  ** (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) i dp_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)

noncomputable def energyNecklace_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left < (total - len))) (PreH11 : (right = ((left + len) - 1))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : ((0 : Int) <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1) < total)) (PreH17 : ((0 : Int) <= ((left * width) + split))) (PreH18 : (((left * width) + split) < (total * width))) (PreH19 : ((0 : Int) <= (((split + 1) * width) + right))) (PreH20 : ((((split + 1) * width) + right) < (total * width))) (PreH21 : ((0 : Int) <= left)) (PreH22 : (left < total)) (PreH23 : ((0 : Int) <= (split + 1))) (PreH24 : ((split + 1) < total)) (PreH25 : ((0 : Int) <= (right + 1))) (PreH26 : ((right + 1) < total)) (PreH27 : (((@Zlength Int) (beads_l)) = n)) (PreH28 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n)) (PreH30 : ((0 : Int) <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Int) (vals_l)) = total)) (PreH33 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH36 : (2 <= len)) (PreH37 : ((0 : Int) <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH39 : ((left + len) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len) - 1))) (PreH42 : ((0 : Int) <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best)) (PreH45 : (((@Zlength Int) (beads_l)) = n)) (PreH46 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH47 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH48 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ (total = (2 * n)) ” &&
  “ (width = total) ” &&
  “ (4 <= n) ” &&
  “ (n <= 100) ” &&
  “ (8 <= total) ” &&
  “ (total <= 200) ” &&
  “ (2 <= len) ” &&
  “ (len <= n) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < (total - len)) ” &&
  “ (right = ((left + len) - 1)) ” &&
  “ (left <= split) ” &&
  “ (split < right) ” &&
  “ ((0 : Int) <= right) ” &&
  “ (right < total) ” &&
  “ ((right + 1) < total) ” &&
  “ ((0 : Int) <= ((left * width) + split)) ” &&
  “ (((left * width) + split) < (total * width)) ” &&
  “ ((0 : Int) <= (((split + 1) * width) + right)) ” &&
  “ ((((split + 1) * width) + right) < (total * width)) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < total) ” &&
  “ ((0 : Int) <= (split + 1)) ” &&
  “ ((split + 1) < total) ” &&
  “ ((0 : Int) <= (right + 1)) ” &&
  “ ((right + 1) < total) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l)) = (total * width)) ” &&
  “ (EnergyValsDuplicated beads_l vals_l n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (width = total) ” &&
  “ (((@Zlength Int) (vals_l)) = total) ” &&
  “ (((@Zlength Int) (dp_l)) = (total * width)) ” &&
  “ (1 <= len) ” &&
  “ (EnergyLengthsComplete vals_l dp_l width len) ” &&
  “ (2 <= len) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (EnergyLeftComplete vals_l dp_l width len left) ” &&
  “ ((left + len) <= total) ” &&
  “ (left <= split) ” &&
  “ (split <= ((left + len) - 1)) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 2100000000) ” &&
  “ (EnergySplitBest vals_l dp_l width len left split best) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l) ” &&
  “ forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000)) ”
  &&  (((( &( "dp" ) ) + (((left * width) + split) * sizeof(INT)))) # Int |-> ((Znth ((left * width) + split) dp_l (0 : Int))))
  ** (intArray.missing_i ( &( "dp" ) ) ((left * width) + split) (0 : Int) (total * width) dp_l)
  ** (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)

noncomputable def energyNecklace_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left < (total - len))) (PreH11 : (right = ((left + len) - 1))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : ((0 : Int) <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1) < total)) (PreH17 : ((0 : Int) <= ((left * width) + split))) (PreH18 : (((left * width) + split) < (total * width))) (PreH19 : ((0 : Int) <= (((split + 1) * width) + right))) (PreH20 : ((((split + 1) * width) + right) < (total * width))) (PreH21 : ((0 : Int) <= left)) (PreH22 : (left < total)) (PreH23 : ((0 : Int) <= (split + 1))) (PreH24 : ((split + 1) < total)) (PreH25 : ((0 : Int) <= (right + 1))) (PreH26 : ((right + 1) < total)) (PreH27 : (((@Zlength Int) (beads_l)) = n)) (PreH28 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n)) (PreH30 : ((0 : Int) <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Int) (vals_l)) = total)) (PreH33 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH36 : (2 <= len)) (PreH37 : ((0 : Int) <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH39 : ((left + len) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len) - 1))) (PreH42 : ((0 : Int) <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best)) (PreH45 : (((@Zlength Int) (beads_l)) = n)) (PreH46 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH47 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH48 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ (total = (2 * n)) ” &&
  “ (width = total) ” &&
  “ (4 <= n) ” &&
  “ (n <= 100) ” &&
  “ (8 <= total) ” &&
  “ (total <= 200) ” &&
  “ (2 <= len) ” &&
  “ (len <= n) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < (total - len)) ” &&
  “ (right = ((left + len) - 1)) ” &&
  “ (left <= split) ” &&
  “ (split < right) ” &&
  “ ((0 : Int) <= right) ” &&
  “ (right < total) ” &&
  “ ((right + 1) < total) ” &&
  “ ((0 : Int) <= ((left * width) + split)) ” &&
  “ (((left * width) + split) < (total * width)) ” &&
  “ ((0 : Int) <= (((split + 1) * width) + right)) ” &&
  “ ((((split + 1) * width) + right) < (total * width)) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < total) ” &&
  “ ((0 : Int) <= (split + 1)) ” &&
  “ ((split + 1) < total) ” &&
  “ ((0 : Int) <= (right + 1)) ” &&
  “ ((right + 1) < total) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l)) = (total * width)) ” &&
  “ (EnergyValsDuplicated beads_l vals_l n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (width = total) ” &&
  “ (((@Zlength Int) (vals_l)) = total) ” &&
  “ (((@Zlength Int) (dp_l)) = (total * width)) ” &&
  “ (1 <= len) ” &&
  “ (EnergyLengthsComplete vals_l dp_l width len) ” &&
  “ (2 <= len) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (EnergyLeftComplete vals_l dp_l width len left) ” &&
  “ ((left + len) <= total) ” &&
  “ (left <= split) ” &&
  “ (split <= ((left + len) - 1)) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 2100000000) ” &&
  “ (EnergySplitBest vals_l dp_l width len left split best) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l) ” &&
  “ forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000)) ”
  &&  (((( &( "dp" ) ) + ((((split + 1) * width) + right) * sizeof(INT)))) # Int |-> ((Znth (((split + 1) * width) + right) dp_l (0 : Int))))
  ** (intArray.missing_i ( &( "dp" ) ) (((split + 1) * width) + right) (0 : Int) (total * width) dp_l)
  ** (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)

noncomputable def energyNecklace_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left < (total - len))) (PreH11 : (right = ((left + len) - 1))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : ((0 : Int) <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1) < total)) (PreH17 : ((0 : Int) <= ((left * width) + split))) (PreH18 : (((left * width) + split) < (total * width))) (PreH19 : ((0 : Int) <= (((split + 1) * width) + right))) (PreH20 : ((((split + 1) * width) + right) < (total * width))) (PreH21 : ((0 : Int) <= left)) (PreH22 : (left < total)) (PreH23 : ((0 : Int) <= (split + 1))) (PreH24 : ((split + 1) < total)) (PreH25 : ((0 : Int) <= (right + 1))) (PreH26 : ((right + 1) < total)) (PreH27 : (((@Zlength Int) (beads_l)) = n)) (PreH28 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n)) (PreH30 : ((0 : Int) <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Int) (vals_l)) = total)) (PreH33 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH36 : (2 <= len)) (PreH37 : ((0 : Int) <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH39 : ((left + len) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len) - 1))) (PreH42 : ((0 : Int) <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best)) (PreH45 : (((@Zlength Int) (beads_l)) = n)) (PreH46 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH47 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH48 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ (total = (2 * n)) ” &&
  “ (width = total) ” &&
  “ (4 <= n) ” &&
  “ (n <= 100) ” &&
  “ (8 <= total) ” &&
  “ (total <= 200) ” &&
  “ (2 <= len) ” &&
  “ (len <= n) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < (total - len)) ” &&
  “ (right = ((left + len) - 1)) ” &&
  “ (left <= split) ” &&
  “ (split < right) ” &&
  “ ((0 : Int) <= right) ” &&
  “ (right < total) ” &&
  “ ((right + 1) < total) ” &&
  “ ((0 : Int) <= ((left * width) + split)) ” &&
  “ (((left * width) + split) < (total * width)) ” &&
  “ ((0 : Int) <= (((split + 1) * width) + right)) ” &&
  “ ((((split + 1) * width) + right) < (total * width)) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < total) ” &&
  “ ((0 : Int) <= (split + 1)) ” &&
  “ ((split + 1) < total) ” &&
  “ ((0 : Int) <= (right + 1)) ” &&
  “ ((right + 1) < total) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l)) = (total * width)) ” &&
  “ (EnergyValsDuplicated beads_l vals_l n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (width = total) ” &&
  “ (((@Zlength Int) (vals_l)) = total) ” &&
  “ (((@Zlength Int) (dp_l)) = (total * width)) ” &&
  “ (1 <= len) ” &&
  “ (EnergyLengthsComplete vals_l dp_l width len) ” &&
  “ (2 <= len) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (EnergyLeftComplete vals_l dp_l width len left) ” &&
  “ ((left + len) <= total) ” &&
  “ (left <= split) ” &&
  “ (split <= ((left + len) - 1)) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 2100000000) ” &&
  “ (EnergySplitBest vals_l dp_l width len left split best) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l) ” &&
  “ forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000)) ”
  &&  (((( &( "vals" ) ) + (left * sizeof(INT)))) # Int |-> ((Znth left vals_l (0 : Int))))
  ** (intArray.missing_i ( &( "vals" ) ) left (0 : Int) total vals_l)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** (intArray.full beads n beads_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)

noncomputable def energyNecklace_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left < (total - len))) (PreH11 : (right = ((left + len) - 1))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : ((0 : Int) <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1) < total)) (PreH17 : ((0 : Int) <= ((left * width) + split))) (PreH18 : (((left * width) + split) < (total * width))) (PreH19 : ((0 : Int) <= (((split + 1) * width) + right))) (PreH20 : ((((split + 1) * width) + right) < (total * width))) (PreH21 : ((0 : Int) <= left)) (PreH22 : (left < total)) (PreH23 : ((0 : Int) <= (split + 1))) (PreH24 : ((split + 1) < total)) (PreH25 : ((0 : Int) <= (right + 1))) (PreH26 : ((right + 1) < total)) (PreH27 : (((@Zlength Int) (beads_l)) = n)) (PreH28 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n)) (PreH30 : ((0 : Int) <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Int) (vals_l)) = total)) (PreH33 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH36 : (2 <= len)) (PreH37 : ((0 : Int) <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH39 : ((left + len) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len) - 1))) (PreH42 : ((0 : Int) <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best)) (PreH45 : (((@Zlength Int) (beads_l)) = n)) (PreH46 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH47 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH48 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** (intArray.full beads n beads_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ (total = (2 * n)) ” &&
  “ (width = total) ” &&
  “ (4 <= n) ” &&
  “ (n <= 100) ” &&
  “ (8 <= total) ” &&
  “ (total <= 200) ” &&
  “ (2 <= len) ” &&
  “ (len <= n) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < (total - len)) ” &&
  “ (right = ((left + len) - 1)) ” &&
  “ (left <= split) ” &&
  “ (split < right) ” &&
  “ ((0 : Int) <= right) ” &&
  “ (right < total) ” &&
  “ ((right + 1) < total) ” &&
  “ ((0 : Int) <= ((left * width) + split)) ” &&
  “ (((left * width) + split) < (total * width)) ” &&
  “ ((0 : Int) <= (((split + 1) * width) + right)) ” &&
  “ ((((split + 1) * width) + right) < (total * width)) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < total) ” &&
  “ ((0 : Int) <= (split + 1)) ” &&
  “ ((split + 1) < total) ” &&
  “ ((0 : Int) <= (right + 1)) ” &&
  “ ((right + 1) < total) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l)) = (total * width)) ” &&
  “ (EnergyValsDuplicated beads_l vals_l n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (width = total) ” &&
  “ (((@Zlength Int) (vals_l)) = total) ” &&
  “ (((@Zlength Int) (dp_l)) = (total * width)) ” &&
  “ (1 <= len) ” &&
  “ (EnergyLengthsComplete vals_l dp_l width len) ” &&
  “ (2 <= len) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (EnergyLeftComplete vals_l dp_l width len left) ” &&
  “ ((left + len) <= total) ” &&
  “ (left <= split) ” &&
  “ (split <= ((left + len) - 1)) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 2100000000) ” &&
  “ (EnergySplitBest vals_l dp_l width len left split best) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l) ” &&
  “ forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000)) ”
  &&  (((( &( "vals" ) ) + ((split + 1) * sizeof(INT)))) # Int |-> ((Znth (split + 1) vals_l (0 : Int))))
  ** (intArray.missing_i ( &( "vals" ) ) (split + 1) (0 : Int) total vals_l)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** (intArray.full beads n beads_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)

noncomputable def energyNecklace_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left < (total - len))) (PreH11 : (right = ((left + len) - 1))) (PreH12 : (left <= split)) (PreH13 : (split < right)) (PreH14 : ((0 : Int) <= right)) (PreH15 : (right < total)) (PreH16 : ((right + 1) < total)) (PreH17 : ((0 : Int) <= ((left * width) + split))) (PreH18 : (((left * width) + split) < (total * width))) (PreH19 : ((0 : Int) <= (((split + 1) * width) + right))) (PreH20 : ((((split + 1) * width) + right) < (total * width))) (PreH21 : ((0 : Int) <= left)) (PreH22 : (left < total)) (PreH23 : ((0 : Int) <= (split + 1))) (PreH24 : ((split + 1) < total)) (PreH25 : ((0 : Int) <= (right + 1))) (PreH26 : ((right + 1) < total)) (PreH27 : (((@Zlength Int) (beads_l)) = n)) (PreH28 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH29 : (EnergyValsDuplicated beads_l vals_l n)) (PreH30 : ((0 : Int) <= total)) (PreH31 : (width = total)) (PreH32 : (((@Zlength Int) (vals_l)) = total)) (PreH33 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH34 : (1 <= len)) (PreH35 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH36 : (2 <= len)) (PreH37 : ((0 : Int) <= left)) (PreH38 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH39 : ((left + len) <= total)) (PreH40 : (left <= split)) (PreH41 : (split <= ((left + len) - 1))) (PreH42 : ((0 : Int) <= best)) (PreH43 : (best <= 2100000000)) (PreH44 : (EnergySplitBest vals_l dp_l width len left split best)) (PreH45 : (((@Zlength Int) (beads_l)) = n)) (PreH46 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH47 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH48 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** (intArray.full beads n beads_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ (total = (2 * n)) ” &&
  “ (width = total) ” &&
  “ (4 <= n) ” &&
  “ (n <= 100) ” &&
  “ (8 <= total) ” &&
  “ (total <= 200) ” &&
  “ (2 <= len) ” &&
  “ (len <= n) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < (total - len)) ” &&
  “ (right = ((left + len) - 1)) ” &&
  “ (left <= split) ” &&
  “ (split < right) ” &&
  “ ((0 : Int) <= right) ” &&
  “ (right < total) ” &&
  “ ((right + 1) < total) ” &&
  “ ((0 : Int) <= ((left * width) + split)) ” &&
  “ (((left * width) + split) < (total * width)) ” &&
  “ ((0 : Int) <= (((split + 1) * width) + right)) ” &&
  “ ((((split + 1) * width) + right) < (total * width)) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < total) ” &&
  “ ((0 : Int) <= (split + 1)) ” &&
  “ ((split + 1) < total) ” &&
  “ ((0 : Int) <= (right + 1)) ” &&
  “ ((right + 1) < total) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l)) = (total * width)) ” &&
  “ (EnergyValsDuplicated beads_l vals_l n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (width = total) ” &&
  “ (((@Zlength Int) (vals_l)) = total) ” &&
  “ (((@Zlength Int) (dp_l)) = (total * width)) ” &&
  “ (1 <= len) ” &&
  “ (EnergyLengthsComplete vals_l dp_l width len) ” &&
  “ (2 <= len) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (EnergyLeftComplete vals_l dp_l width len left) ” &&
  “ ((left + len) <= total) ” &&
  “ (left <= split) ” &&
  “ (split <= ((left + len) - 1)) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 2100000000) ” &&
  “ (EnergySplitBest vals_l dp_l width len left split best) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l) ” &&
  “ forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000)) ”
  &&  (((( &( "vals" ) ) + ((right + 1) * sizeof(INT)))) # Int |-> ((Znth (right + 1) vals_l (0 : Int))))
  ** (intArray.missing_i ( &( "vals" ) ) (right + 1) (0 : Int) total vals_l)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** (intArray.full beads n beads_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)

noncomputable def energyNecklace_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (len : Int) (left : Int) (right : Int) (best : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left < (total - len))) (PreH11 : (right = ((left + len) - 1))) (PreH12 : ((right + 1) < total)) (PreH13 : ((0 : Int) <= ((left * width) + right))) (PreH14 : (((left * width) + right) < (total * width))) (PreH15 : ((0 : Int) <= best)) (PreH16 : (best <= 2100000000)) (PreH17 : (((@Zlength Int) (beads_l)) = n)) (PreH18 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH19 : (EnergyValsDuplicated beads_l vals_l n)) (PreH20 : ((0 : Int) <= total)) (PreH21 : (width = total)) (PreH22 : (((@Zlength Int) (vals_l)) = total)) (PreH23 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH24 : (1 <= len)) (PreH25 : (EnergyLengthsComplete vals_l dp_l width len)) (PreH26 : (2 <= len)) (PreH27 : ((0 : Int) <= left)) (PreH28 : (EnergyLeftComplete vals_l dp_l width len left)) (PreH29 : ((left + len) <= total)) (PreH30 : (left <= right)) (PreH31 : (right <= ((left + len) - 1))) (PreH32 : ((0 : Int) <= best)) (PreH33 : (best <= 2100000000)) (PreH34 : (EnergySplitBest vals_l dp_l width len left right best)) (PreH35 : (EnergyIntervalBest vals_l left right best)) (PreH36 : (((@Zlength Int) (beads_l)) = n)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH39 : forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ (total = (2 * n)) ” &&
  “ (width = total) ” &&
  “ (4 <= n) ” &&
  “ (n <= 100) ” &&
  “ (8 <= total) ” &&
  “ (total <= 200) ” &&
  “ (2 <= len) ” &&
  “ (len <= n) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < (total - len)) ” &&
  “ (right = ((left + len) - 1)) ” &&
  “ ((right + 1) < total) ” &&
  “ ((0 : Int) <= ((left * width) + right)) ” &&
  “ (((left * width) + right) < (total * width)) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 2100000000) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l)) = (total * width)) ” &&
  “ (EnergyValsDuplicated beads_l vals_l n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (width = total) ” &&
  “ (((@Zlength Int) (vals_l)) = total) ” &&
  “ (((@Zlength Int) (dp_l)) = (total * width)) ” &&
  “ (1 <= len) ” &&
  “ (EnergyLengthsComplete vals_l dp_l width len) ” &&
  “ (2 <= len) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (EnergyLeftComplete vals_l dp_l width len left) ” &&
  “ ((left + len) <= total) ” &&
  “ (left <= right) ” &&
  “ (right <= ((left + len) - 1)) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 2100000000) ” &&
  “ (EnergySplitBest vals_l dp_l width len left right best) ” &&
  “ (EnergyIntervalBest vals_l left right best) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l) ” &&
  “ forall (ev : (List Int)), forall (start : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start)) ∧ (start < n)) ∧ (EnergyIntervalPlan ev start ((start + n) - 1) energy)) -> (energy <= 2100000000)) ”
  &&  (((( &( "dp" ) ) + (((left * width) + right) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "dp" ) ) ((left * width) + right) (0 : Int) (total * width) dp_l)
  ** (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)

noncomputable def energyNecklace_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (beads_l : (List Int)) (beads : Int) (n : Int) (vals_l : (List Int)) (dp_l : (List Int)) (total : Int) (width : Int) (start : Int) (answer : Int) ,
forall (PreH1 : (total = (2 * n))) (PreH2 : (width = total)) (PreH3 : (4 <= n)) (PreH4 : (n <= 100)) (PreH5 : (8 <= total)) (PreH6 : (total <= 200)) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start < n)) (PreH9 : ((0 : Int) <= ((((start * width) + start) + n) - 1))) (PreH10 : (((((start * width) + start) + n) - 1) < (total * width))) (PreH11 : (((@Zlength Int) (beads_l)) = n)) (PreH12 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH13 : (EnergyValsDuplicated beads_l vals_l n)) (PreH14 : ((0 : Int) <= total)) (PreH15 : (width = total)) (PreH16 : (((@Zlength Int) (vals_l)) = total)) (PreH17 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH18 : (1 <= (n + 1))) (PreH19 : (EnergyLengthsComplete vals_l dp_l width (n + 1))) (PreH20 : (EnergyValsDuplicated beads_l vals_l n)) (PreH21 : (((@Zlength Int) (dp_l)) = (total * width))) (PreH22 : (width = total)) (PreH23 : ((0 : Int) <= start)) (PreH24 : (start <= n)) (PreH25 : ((0 : Int) <= answer)) (PreH26 : (answer <= 2100000000)) (PreH27 : (EnergyAnswerBest vals_l n start answer)) (PreH28 : (EnergyIntervalBest vals_l start ((start + n) - 1) (Znth ((((start * width) + start) + n) - 1) dp_l (0 : Int)))) (PreH29 : (((@Zlength Int) (beads_l)) = n)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l)) (PreH32 : forall (ev : (List Int)), forall (start_2 : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start_2)) ∧ (start_2 < n)) ∧ (EnergyIntervalPlan ev start_2 ((start_2 + n) - 1) energy)) -> (energy <= 2100000000))) ,
  (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.full ( &( "dp" ) ) (total * width) dp_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)
|--
  “ (total = (2 * n)) ” &&
  “ (width = total) ” &&
  “ (4 <= n) ” &&
  “ (n <= 100) ” &&
  “ (8 <= total) ” &&
  “ (total <= 200) ” &&
  “ ((0 : Int) <= start) ” &&
  “ (start < n) ” &&
  “ ((0 : Int) <= ((((start * width) + start) + n) - 1)) ” &&
  “ (((((start * width) + start) + n) - 1) < (total * width)) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l)) = (total * width)) ” &&
  “ (EnergyValsDuplicated beads_l vals_l n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (width = total) ” &&
  “ (((@Zlength Int) (vals_l)) = total) ” &&
  “ (((@Zlength Int) (dp_l)) = (total * width)) ” &&
  “ (1 <= (n + 1)) ” &&
  “ (EnergyLengthsComplete vals_l dp_l width (n + 1)) ” &&
  “ (EnergyValsDuplicated beads_l vals_l n) ” &&
  “ (((@Zlength Int) (dp_l)) = (total * width)) ” &&
  “ (width = total) ” &&
  “ ((0 : Int) <= start) ” &&
  “ (start <= n) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= 2100000000) ” &&
  “ (EnergyAnswerBest vals_l n start answer) ” &&
  “ (EnergyIntervalBest vals_l start ((start + n) - 1) (Znth ((((start * width) + start) + n) - 1) dp_l (0 : Int))) ” &&
  “ (((@Zlength Int) (beads_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) beads_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) beads_l) ” &&
  “ forall (ev : (List Int)), forall (start_2 : Int), forall (energy : Int), (((((EnergyValsDuplicated beads_l ev n) ∧ ((0 : Int) <= start_2)) ∧ (start_2 < n)) ∧ (EnergyIntervalPlan ev start_2 ((start_2 + n) - 1) energy)) -> (energy <= 2100000000)) ”
  &&  (((( &( "dp" ) ) + (((((start * width) + start) + n) - 1) * sizeof(INT)))) # Int |-> ((Znth ((((start * width) + start) + n) - 1) dp_l (0 : Int))))
  ** (intArray.missing_i ( &( "dp" ) ) ((((start * width) + start) + n) - 1) (0 : Int) (total * width) dp_l)
  ** (intArray.full beads n beads_l)
  ** (intArray.full ( &( "vals" ) ) total vals_l)
  ** (intArray.undef_seg ( &( "vals" ) ) (2 * n) 200)
  ** (intArray.undef_seg ( &( "dp" ) ) ((2 * n) * (2 * n)) 40000)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_energyNecklace_safety_wit_1 : energyNecklace_safety_wit_1 (programVariables := programVariables)
  proof_of_energyNecklace_safety_wit_2 : energyNecklace_safety_wit_2 (programVariables := programVariables)
  proof_of_energyNecklace_safety_wit_3 : energyNecklace_safety_wit_3 (programVariables := programVariables)
  proof_of_energyNecklace_safety_wit_4 : energyNecklace_safety_wit_4 (programVariables := programVariables)
  proof_of_energyNecklace_safety_wit_5 : energyNecklace_safety_wit_5 (programVariables := programVariables)
  proof_of_energyNecklace_safety_wit_6 : energyNecklace_safety_wit_6 (programVariables := programVariables)
  proof_of_energyNecklace_safety_wit_7 : energyNecklace_safety_wit_7 (programVariables := programVariables)
  proof_of_energyNecklace_safety_wit_8 : energyNecklace_safety_wit_8 (programVariables := programVariables)
  proof_of_energyNecklace_safety_wit_9 : energyNecklace_safety_wit_9 (programVariables := programVariables)
  proof_of_energyNecklace_safety_wit_10 : energyNecklace_safety_wit_10 (programVariables := programVariables)
  proof_of_energyNecklace_safety_wit_11 : energyNecklace_safety_wit_11 (programVariables := programVariables)
  proof_of_energyNecklace_safety_wit_12 : energyNecklace_safety_wit_12 (programVariables := programVariables)
  proof_of_energyNecklace_safety_wit_13 : energyNecklace_safety_wit_13 (programVariables := programVariables)
  proof_of_energyNecklace_safety_wit_14 : energyNecklace_safety_wit_14 (programVariables := programVariables)
  proof_of_energyNecklace_safety_wit_15 : energyNecklace_safety_wit_15 (programVariables := programVariables)
  proof_of_energyNecklace_safety_wit_16 : energyNecklace_safety_wit_16 (programVariables := programVariables)
  proof_of_energyNecklace_safety_wit_17 : energyNecklace_safety_wit_17 (programVariables := programVariables)
  proof_of_energyNecklace_safety_wit_18 : energyNecklace_safety_wit_18 (programVariables := programVariables)
  proof_of_energyNecklace_safety_wit_19 : energyNecklace_safety_wit_19 (programVariables := programVariables)
  proof_of_energyNecklace_safety_wit_20 : energyNecklace_safety_wit_20 (programVariables := programVariables)
  proof_of_energyNecklace_safety_wit_21 : energyNecklace_safety_wit_21 (programVariables := programVariables)
  proof_of_energyNecklace_safety_wit_22 : energyNecklace_safety_wit_22 (programVariables := programVariables)
  proof_of_energyNecklace_safety_wit_23 : energyNecklace_safety_wit_23 (programVariables := programVariables)
  proof_of_energyNecklace_safety_wit_24 : energyNecklace_safety_wit_24 (programVariables := programVariables)
  proof_of_energyNecklace_safety_wit_25 : energyNecklace_safety_wit_25 (programVariables := programVariables)
  proof_of_energyNecklace_safety_wit_26 : energyNecklace_safety_wit_26 (programVariables := programVariables)
  proof_of_energyNecklace_safety_wit_27 : energyNecklace_safety_wit_27 (programVariables := programVariables)
  proof_of_energyNecklace_safety_wit_29 : energyNecklace_safety_wit_29 (programVariables := programVariables)
  proof_of_energyNecklace_safety_wit_31 : energyNecklace_safety_wit_31 (programVariables := programVariables)
  proof_of_energyNecklace_safety_wit_32 : energyNecklace_safety_wit_32 (programVariables := programVariables)
  proof_of_energyNecklace_safety_wit_33 : energyNecklace_safety_wit_33 (programVariables := programVariables)
  proof_of_energyNecklace_safety_wit_36 : energyNecklace_safety_wit_36 (programVariables := programVariables)
  proof_of_energyNecklace_safety_wit_37 : energyNecklace_safety_wit_37 (programVariables := programVariables)
  proof_of_energyNecklace_safety_wit_38 : energyNecklace_safety_wit_38 (programVariables := programVariables)
  proof_of_energyNecklace_safety_wit_39 : energyNecklace_safety_wit_39 (programVariables := programVariables)
  proof_of_energyNecklace_safety_wit_40 : energyNecklace_safety_wit_40 (programVariables := programVariables)
  proof_of_energyNecklace_safety_wit_41 : energyNecklace_safety_wit_41 (programVariables := programVariables)
  proof_of_energyNecklace_safety_wit_42 : energyNecklace_safety_wit_42 (programVariables := programVariables)
  proof_of_energyNecklace_safety_wit_43 : energyNecklace_safety_wit_43 (programVariables := programVariables)
  proof_of_energyNecklace_safety_wit_44 : energyNecklace_safety_wit_44 (programVariables := programVariables)
  proof_of_energyNecklace_safety_wit_45 : energyNecklace_safety_wit_45 (programVariables := programVariables)
  proof_of_energyNecklace_safety_wit_46 : energyNecklace_safety_wit_46 (programVariables := programVariables)
  proof_of_energyNecklace_safety_wit_47 : energyNecklace_safety_wit_47 (programVariables := programVariables)
  proof_of_energyNecklace_safety_wit_48 : energyNecklace_safety_wit_48 (programVariables := programVariables)
  proof_of_energyNecklace_safety_wit_49 : energyNecklace_safety_wit_49 (programVariables := programVariables)
  proof_of_energyNecklace_safety_wit_50 : energyNecklace_safety_wit_50 (programVariables := programVariables)
  proof_of_energyNecklace_safety_wit_51 : energyNecklace_safety_wit_51 (programVariables := programVariables)
  proof_of_energyNecklace_safety_wit_52 : energyNecklace_safety_wit_52 (programVariables := programVariables)
  proof_of_energyNecklace_entail_wit_13 : energyNecklace_entail_wit_13 (programVariables := programVariables)
  proof_of_energyNecklace_entail_wit_21 : energyNecklace_entail_wit_21 (programVariables := programVariables)
  proof_of_energyNecklace_return_wit_1 : energyNecklace_return_wit_1 (programVariables := programVariables)
  proof_of_energyNecklace_partial_solve_wit_1 : energyNecklace_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_energyNecklace_partial_solve_wit_2 : energyNecklace_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_energyNecklace_partial_solve_wit_3 : energyNecklace_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_energyNecklace_partial_solve_wit_4 : energyNecklace_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_energyNecklace_partial_solve_wit_5 : energyNecklace_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_energyNecklace_partial_solve_wit_6 : energyNecklace_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_energyNecklace_partial_solve_wit_7 : energyNecklace_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_energyNecklace_partial_solve_wit_8 : energyNecklace_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_energyNecklace_partial_solve_wit_9 : energyNecklace_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_energyNecklace_partial_solve_wit_10 : energyNecklace_partial_solve_wit_10 (programVariables := programVariables)
  proof_of_energyNecklace_partial_solve_wit_11 : energyNecklace_partial_solve_wit_11 (programVariables := programVariables)
  proof_of_energyNecklace_partial_solve_wit_12 : energyNecklace_partial_solve_wit_12 (programVariables := programVariables)
  proof_of_energyNecklace_safety_wit_28 : energyNecklace_safety_wit_28 (programVariables := programVariables)
  proof_of_energyNecklace_safety_wit_30 : energyNecklace_safety_wit_30 (programVariables := programVariables)
  proof_of_energyNecklace_safety_wit_34 : energyNecklace_safety_wit_34 (programVariables := programVariables)
  proof_of_energyNecklace_safety_wit_35 : energyNecklace_safety_wit_35 (programVariables := programVariables)
  proof_of_energyNecklace_entail_wit_1 : energyNecklace_entail_wit_1 (programVariables := programVariables)
  proof_of_energyNecklace_entail_wit_2 : energyNecklace_entail_wit_2 (programVariables := programVariables)
  proof_of_energyNecklace_entail_wit_3 : energyNecklace_entail_wit_3 (programVariables := programVariables)
  proof_of_energyNecklace_entail_wit_4 : energyNecklace_entail_wit_4 (programVariables := programVariables)
  proof_of_energyNecklace_entail_wit_5 : energyNecklace_entail_wit_5 (programVariables := programVariables)
  proof_of_energyNecklace_entail_wit_6 : energyNecklace_entail_wit_6 (programVariables := programVariables)
  proof_of_energyNecklace_entail_wit_7 : energyNecklace_entail_wit_7 (programVariables := programVariables)
  proof_of_energyNecklace_entail_wit_8 : energyNecklace_entail_wit_8 (programVariables := programVariables)
  proof_of_energyNecklace_entail_wit_9 : energyNecklace_entail_wit_9 (programVariables := programVariables)
  proof_of_energyNecklace_entail_wit_10 : energyNecklace_entail_wit_10 (programVariables := programVariables)
  proof_of_energyNecklace_entail_wit_11 : energyNecklace_entail_wit_11 (programVariables := programVariables)
  proof_of_energyNecklace_entail_wit_12_1 : energyNecklace_entail_wit_12_1 (programVariables := programVariables)
  proof_of_energyNecklace_entail_wit_12_2 : energyNecklace_entail_wit_12_2 (programVariables := programVariables)
  proof_of_energyNecklace_entail_wit_14 : energyNecklace_entail_wit_14 (programVariables := programVariables)
  proof_of_energyNecklace_entail_wit_15 : energyNecklace_entail_wit_15 (programVariables := programVariables)
  proof_of_energyNecklace_entail_wit_16 : energyNecklace_entail_wit_16 (programVariables := programVariables)
  proof_of_energyNecklace_entail_wit_17 : energyNecklace_entail_wit_17 (programVariables := programVariables)
  proof_of_energyNecklace_entail_wit_18 : energyNecklace_entail_wit_18 (programVariables := programVariables)
  proof_of_energyNecklace_entail_wit_19 : energyNecklace_entail_wit_19 (programVariables := programVariables)
  proof_of_energyNecklace_entail_wit_20_1 : energyNecklace_entail_wit_20_1 (programVariables := programVariables)
  proof_of_energyNecklace_entail_wit_20_2 : energyNecklace_entail_wit_20_2 (programVariables := programVariables)
  proof_of_energyNecklace_entail_wit_22 : energyNecklace_entail_wit_22 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_goal
