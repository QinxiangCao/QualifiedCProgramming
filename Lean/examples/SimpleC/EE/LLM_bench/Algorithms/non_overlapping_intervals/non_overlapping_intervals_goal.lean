import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program
import SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program_spec
import SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program
open SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance non_overlapping_intervals_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def swap_intervals_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (st_l : (List Int)) (ed_l : (List Int)) (ps : (List interval)) (st : Int) (ed : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : (PairIntervals st_l ed_l ps)) ,
  (intArray.full ed n ((@replace_Znth Int) (j) ((Znth i ed_l (0 : Int))) (((@replace_Znth Int) (i) ((Znth j ed_l (0 : Int))) (ed_l)))))
  ** (intArray.full st n ((@replace_Znth Int) (j) ((Znth i st_l (0 : Int))) (((@replace_Znth Int) (i) ((Znth j st_l (0 : Int))) (st_l)))))
|--
  EX st1 : (List Int), EX ed1 : (List Int), EX ps1 : (List interval),
  “ (PairIntervals st1 ed1 ps1) ” &&
  “ (IntervalSwappedAt ps ps1 i j) ”
  &&  (intArray.full st n st1)
  ** (intArray.full ed n ed1)
) ∨
(
forall (n : Int) (st_l : (List Int)) (ed_l : (List Int)) (ps : (List interval)) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : (PairIntervals st_l ed_l ps)) ,
  TT && emp 
|--
  EX ps1 : (List interval),
  “ (PairIntervals ((@replace_Znth Int) (j) ((Znth i st_l (0 : Int))) (((@replace_Znth Int) (i) ((Znth j st_l (0 : Int))) (st_l)))) ((@replace_Znth Int) (j) ((Znth i ed_l (0 : Int))) (((@replace_Znth Int) (i) ((Znth j ed_l (0 : Int))) (ed_l)))) ps1) ” &&
  “ (IntervalSwappedAt ps ps1 i j) ”
  &&  emp
)

noncomputable def swap_intervals_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (st_l : (List Int)) (ed_l : (List Int)) (ps : (List interval)) (st : Int) (ed : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : (PairIntervals st_l ed_l ps)) ,
  (intArray.full st n st_l)
  ** (intArray.full ed n ed_l)
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ (PairIntervals st_l ed_l ps) ”
  &&  (((st + (i * sizeof(INT)))) # Int |-> ((Znth i st_l (0 : Int))))
  ** (intArray.missing_i st i (0 : Int) n st_l)
  ** (intArray.full ed n ed_l)

noncomputable def swap_intervals_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (st_l : (List Int)) (ed_l : (List Int)) (ps : (List interval)) (st : Int) (ed : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : (PairIntervals st_l ed_l ps)) ,
  (intArray.full st n st_l)
  ** (intArray.full ed n ed_l)
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ (PairIntervals st_l ed_l ps) ”
  &&  (((ed + (i * sizeof(INT)))) # Int |-> ((Znth i ed_l (0 : Int))))
  ** (intArray.missing_i ed i (0 : Int) n ed_l)
  ** (intArray.full st n st_l)

noncomputable def swap_intervals_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (st_l : (List Int)) (ed_l : (List Int)) (ps : (List interval)) (st : Int) (ed : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : (PairIntervals st_l ed_l ps)) ,
  (intArray.full ed n ed_l)
  ** (intArray.full st n st_l)
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ (PairIntervals st_l ed_l ps) ”
  &&  (((st + (j * sizeof(INT)))) # Int |-> ((Znth j st_l (0 : Int))))
  ** (intArray.missing_i st j (0 : Int) n st_l)
  ** (intArray.full ed n ed_l)

noncomputable def swap_intervals_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (st_l : (List Int)) (ed_l : (List Int)) (ps : (List interval)) (st : Int) (ed : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : (PairIntervals st_l ed_l ps)) ,
  (intArray.full st n st_l)
  ** (intArray.full ed n ed_l)
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ (PairIntervals st_l ed_l ps) ”
  &&  (((st + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i st i (0 : Int) n st_l)
  ** (intArray.full ed n ed_l)

noncomputable def swap_intervals_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (st_l : (List Int)) (ed_l : (List Int)) (ps : (List interval)) (st : Int) (ed : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : (PairIntervals st_l ed_l ps)) ,
  (intArray.full st n ((@replace_Znth Int) (i) ((Znth j st_l (0 : Int))) (st_l)))
  ** (intArray.full ed n ed_l)
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ (PairIntervals st_l ed_l ps) ”
  &&  (((ed + (j * sizeof(INT)))) # Int |-> ((Znth j ed_l (0 : Int))))
  ** (intArray.missing_i ed j (0 : Int) n ed_l)
  ** (intArray.full st n ((@replace_Znth Int) (i) ((Znth j st_l (0 : Int))) (st_l)))

noncomputable def swap_intervals_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (st_l : (List Int)) (ed_l : (List Int)) (ps : (List interval)) (st : Int) (ed : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : (PairIntervals st_l ed_l ps)) ,
  (intArray.full ed n ed_l)
  ** (intArray.full st n ((@replace_Znth Int) (i) ((Znth j st_l (0 : Int))) (st_l)))
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ (PairIntervals st_l ed_l ps) ”
  &&  (((ed + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ed i (0 : Int) n ed_l)
  ** (intArray.full st n ((@replace_Znth Int) (i) ((Znth j st_l (0 : Int))) (st_l)))

noncomputable def swap_intervals_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (st_l : (List Int)) (ed_l : (List Int)) (ps : (List interval)) (st : Int) (ed : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : (PairIntervals st_l ed_l ps)) ,
  (intArray.full ed n ((@replace_Znth Int) (i) ((Znth j ed_l (0 : Int))) (ed_l)))
  ** (intArray.full st n ((@replace_Znth Int) (i) ((Znth j st_l (0 : Int))) (st_l)))
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ (PairIntervals st_l ed_l ps) ”
  &&  (((st + (j * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i st j (0 : Int) n ((@replace_Znth Int) (i) ((Znth j st_l (0 : Int))) (st_l)))
  ** (intArray.full ed n ((@replace_Znth Int) (i) ((Znth j ed_l (0 : Int))) (ed_l)))

noncomputable def swap_intervals_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (st_l : (List Int)) (ed_l : (List Int)) (ps : (List interval)) (st : Int) (ed : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : (PairIntervals st_l ed_l ps)) ,
  (intArray.full st n ((@replace_Znth Int) (j) ((Znth i st_l (0 : Int))) (((@replace_Znth Int) (i) ((Znth j st_l (0 : Int))) (st_l)))))
  ** (intArray.full ed n ((@replace_Znth Int) (i) ((Znth j ed_l (0 : Int))) (ed_l)))
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ (PairIntervals st_l ed_l ps) ”
  &&  (((ed + (j * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ed j (0 : Int) n ((@replace_Znth Int) (i) ((Znth j ed_l (0 : Int))) (ed_l)))
  ** (intArray.full st n ((@replace_Znth Int) (j) ((Znth i st_l (0 : Int))) (((@replace_Znth Int) (i) ((Znth j st_l (0 : Int))) (st_l)))))

noncomputable def partition_intervals_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (st_l : (List Int)) (ed_l : (List Int)) (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) (low : Int) (high : Int) ,
forall (PreH1 : ((0 : Int) <= low)) (PreH2 : (low <= high)) (PreH3 : (high < intervalsSize)) (PreH4 : (PairIntervals st_l ed_l ps)) ,
  ((( &( "i" ) )) # Int |->_)
  ** (intArray.full ed intervalsSize ed_l)
  ** ((( &( "pivot_end" ) )) # Int |-> ((Znth high ed_l (0 : Int))))
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "ed" ) )) # Ptr |-> (ed))
  ** ((( &( "intervalsSize" ) )) # Int |-> (intervalsSize))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** (intArray.full st intervalsSize st_l)
|--
  “ ((low - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (low - 1)) ”

noncomputable def partition_intervals_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (st_l : (List Int)) (ed_l : (List Int)) (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) (low : Int) (high : Int) ,
forall (PreH1 : ((0 : Int) <= low)) (PreH2 : (low <= high)) (PreH3 : (high < intervalsSize)) (PreH4 : (PairIntervals st_l ed_l ps)) ,
  ((( &( "i" ) )) # Int |->_)
  ** (intArray.full ed intervalsSize ed_l)
  ** ((( &( "pivot_end" ) )) # Int |-> ((Znth high ed_l (0 : Int))))
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "ed" ) )) # Ptr |-> (ed))
  ** ((( &( "intervalsSize" ) )) # Int |-> (intervalsSize))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** (intArray.full st intervalsSize st_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def partition_intervals_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) (low : Int) (high : Int) (st1 : (List Int)) (ed1 : (List Int)) (ps1 : (List interval)) (i : Int) (j : Int) (pivot_end : Int) ,
forall (PreH1 : ((Znth j ed1 (0 : Int)) <= pivot_end)) (PreH2 : (j < high)) (PreH3 : ((0 : Int) <= low)) (PreH4 : (low <= high)) (PreH5 : (high < intervalsSize)) (PreH6 : ((low - 1) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (pivot_end = (Znth high ed1 (0 : Int)))) (PreH10 : (PairIntervals st1 ed1 ps1)) (PreH11 : (LomutoScanState ps ps1 low high i j pivot_end)) ,
  (intArray.full ed intervalsSize ed1)
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "ed" ) )) # Ptr |-> (ed))
  ** ((( &( "intervalsSize" ) )) # Int |-> (intervalsSize))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pivot_end" ) )) # Int |-> (pivot_end))
  ** (intArray.full st intervalsSize st1)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def partition_intervals_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) (low : Int) (high : Int) (st1 : (List Int)) (ed1 : (List Int)) (ps1 : (List interval)) (i : Int) (j : Int) (pivot_end : Int) ,
forall (PreH1 : ((Znth j ed1 (0 : Int)) <= pivot_end)) (PreH2 : (j < high)) (PreH3 : ((0 : Int) <= low)) (PreH4 : (low <= high)) (PreH5 : (high < intervalsSize)) (PreH6 : ((low - 1) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (pivot_end = (Znth high ed1 (0 : Int)))) (PreH10 : (PairIntervals st1 ed1 ps1)) (PreH11 : (LomutoScanState ps ps1 low high i j pivot_end)) ,
  (intArray.full ed intervalsSize ed1)
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "ed" ) )) # Ptr |-> (ed))
  ** ((( &( "intervalsSize" ) )) # Int |-> (intervalsSize))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pivot_end" ) )) # Int |-> (pivot_end))
  ** (intArray.full st intervalsSize st1)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def partition_intervals_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) (low : Int) (high : Int) (st1 : (List Int)) (ed1 : (List Int)) (ps1 : (List interval)) (i : Int) (j : Int) (pivot_end : Int) (st1_2 : (List Int)) (ed1_2 : (List Int)) (ps1_2 : (List interval)) ,
forall (PreH1 : (PairIntervals st1_2 ed1_2 ps1_2)) (PreH2 : (IntervalSwappedAt ps1 ps1_2 (i + 1) j)) (PreH3 : ((Znth j ed1 (0 : Int)) <= pivot_end)) (PreH4 : (j < high)) (PreH5 : ((0 : Int) <= low)) (PreH6 : (low <= high)) (PreH7 : (high < intervalsSize)) (PreH8 : ((low - 1) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (pivot_end = (Znth high ed1 (0 : Int)))) (PreH12 : (PairIntervals st1 ed1 ps1)) (PreH13 : (LomutoScanState ps ps1 low high i j pivot_end)) ,
  (intArray.full st intervalsSize st1_2)
  ** (intArray.full ed intervalsSize ed1_2)
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "ed" ) )) # Ptr |-> (ed))
  ** ((( &( "intervalsSize" ) )) # Int |-> (intervalsSize))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "i" ) )) # Int |-> ((i + 1)))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pivot_end" ) )) # Int |-> (pivot_end))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def partition_intervals_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) (low : Int) (high : Int) (st1 : (List Int)) (ed1 : (List Int)) (ps1 : (List interval)) (i : Int) (j : Int) (pivot_end : Int) (st1_2 : (List Int)) (ed1_2 : (List Int)) (ps1_2 : (List interval)) ,
forall (PreH1 : (PairIntervals st1_2 ed1_2 ps1_2)) (PreH2 : (IntervalSwappedAt ps1 ps1_2 (i + 1) j)) (PreH3 : ((Znth j ed1 (0 : Int)) <= pivot_end)) (PreH4 : (j < high)) (PreH5 : ((0 : Int) <= low)) (PreH6 : (low <= high)) (PreH7 : (high < intervalsSize)) (PreH8 : ((low - 1) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (pivot_end = (Znth high ed1 (0 : Int)))) (PreH12 : (PairIntervals st1 ed1 ps1)) (PreH13 : (LomutoScanState ps ps1 low high i j pivot_end)) ,
  (intArray.full st intervalsSize st1_2)
  ** (intArray.full ed intervalsSize ed1_2)
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "ed" ) )) # Ptr |-> (ed))
  ** ((( &( "intervalsSize" ) )) # Int |-> (intervalsSize))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "i" ) )) # Int |-> ((i + 1)))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pivot_end" ) )) # Int |-> (pivot_end))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def partition_intervals_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) (low : Int) (high : Int) (st1 : (List Int)) (ed1 : (List Int)) (ps1 : (List interval)) (i : Int) (j : Int) (pivot_end : Int) ,
forall (PreH1 : ((Znth j ed1 (0 : Int)) > pivot_end)) (PreH2 : (j < high)) (PreH3 : ((0 : Int) <= low)) (PreH4 : (low <= high)) (PreH5 : (high < intervalsSize)) (PreH6 : ((low - 1) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (pivot_end = (Znth high ed1 (0 : Int)))) (PreH10 : (PairIntervals st1 ed1 ps1)) (PreH11 : (LomutoScanState ps ps1 low high i j pivot_end)) ,
  (intArray.full ed intervalsSize ed1)
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "ed" ) )) # Ptr |-> (ed))
  ** ((( &( "intervalsSize" ) )) # Int |-> (intervalsSize))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pivot_end" ) )) # Int |-> (pivot_end))
  ** (intArray.full st intervalsSize st1)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def partition_intervals_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) (low : Int) (high : Int) (st1 : (List Int)) (ed1 : (List Int)) (ps1 : (List interval)) (i : Int) (j : Int) (pivot_end : Int) ,
forall (PreH1 : ((Znth j ed1 (0 : Int)) > pivot_end)) (PreH2 : (j < high)) (PreH3 : ((0 : Int) <= low)) (PreH4 : (low <= high)) (PreH5 : (high < intervalsSize)) (PreH6 : ((low - 1) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (pivot_end = (Znth high ed1 (0 : Int)))) (PreH10 : (PairIntervals st1 ed1 ps1)) (PreH11 : (LomutoScanState ps ps1 low high i j pivot_end)) ,
  (intArray.full ed intervalsSize ed1)
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "ed" ) )) # Ptr |-> (ed))
  ** ((( &( "intervalsSize" ) )) # Int |-> (intervalsSize))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pivot_end" ) )) # Int |-> (pivot_end))
  ** (intArray.full st intervalsSize st1)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def partition_intervals_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) (low : Int) (high : Int) (st1 : (List Int)) (ed1 : (List Int)) (ps1 : (List interval)) (i : Int) (j : Int) (pivot_end : Int) ,
forall (PreH1 : (j >= high)) (PreH2 : ((0 : Int) <= low)) (PreH3 : (low <= high)) (PreH4 : (high < intervalsSize)) (PreH5 : ((low - 1) <= i)) (PreH6 : (i < j)) (PreH7 : (j <= high)) (PreH8 : (pivot_end = (Znth high ed1 (0 : Int)))) (PreH9 : (PairIntervals st1 ed1 ps1)) (PreH10 : (LomutoScanState ps ps1 low high i j pivot_end)) ,
  ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "ed" ) )) # Ptr |-> (ed))
  ** ((( &( "intervalsSize" ) )) # Int |-> (intervalsSize))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "pivot_end" ) )) # Int |-> (pivot_end))
  ** (intArray.full st intervalsSize st1)
  ** (intArray.full ed intervalsSize ed1)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def partition_intervals_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) (low : Int) (high : Int) (st1 : (List Int)) (ed1 : (List Int)) (ps1 : (List interval)) (i : Int) (j : Int) (pivot_end : Int) ,
forall (PreH1 : (j >= high)) (PreH2 : ((0 : Int) <= low)) (PreH3 : (low <= high)) (PreH4 : (high < intervalsSize)) (PreH5 : ((low - 1) <= i)) (PreH6 : (i < j)) (PreH7 : (j <= high)) (PreH8 : (pivot_end = (Znth high ed1 (0 : Int)))) (PreH9 : (PairIntervals st1 ed1 ps1)) (PreH10 : (LomutoScanState ps ps1 low high i j pivot_end)) ,
  ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "ed" ) )) # Ptr |-> (ed))
  ** ((( &( "intervalsSize" ) )) # Int |-> (intervalsSize))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "pivot_end" ) )) # Int |-> (pivot_end))
  ** (intArray.full st intervalsSize st1)
  ** (intArray.full ed intervalsSize ed1)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def partition_intervals_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) (low : Int) (high : Int) (st1 : (List Int)) (ed1 : (List Int)) (ps1 : (List interval)) (i : Int) (j : Int) (pivot_end : Int) (st1_2 : (List Int)) (ed1_2 : (List Int)) (ps1_2 : (List interval)) ,
forall (PreH1 : (PairIntervals st1_2 ed1_2 ps1_2)) (PreH2 : (IntervalSwappedAt ps1 ps1_2 (i + 1) high)) (PreH3 : (j >= high)) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= high)) (PreH6 : (high < intervalsSize)) (PreH7 : ((low - 1) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (pivot_end = (Znth high ed1 (0 : Int)))) (PreH11 : (PairIntervals st1 ed1 ps1)) (PreH12 : (LomutoScanState ps ps1 low high i j pivot_end)) ,
  (intArray.full st intervalsSize st1_2)
  ** (intArray.full ed intervalsSize ed1_2)
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "ed" ) )) # Ptr |-> (ed))
  ** ((( &( "intervalsSize" ) )) # Int |-> (intervalsSize))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "pivot_end" ) )) # Int |-> (pivot_end))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def partition_intervals_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) (low : Int) (high : Int) (st1 : (List Int)) (ed1 : (List Int)) (ps1 : (List interval)) (i : Int) (j : Int) (pivot_end : Int) (st1_2 : (List Int)) (ed1_2 : (List Int)) (ps1_2 : (List interval)) ,
forall (PreH1 : (PairIntervals st1_2 ed1_2 ps1_2)) (PreH2 : (IntervalSwappedAt ps1 ps1_2 (i + 1) high)) (PreH3 : (j >= high)) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= high)) (PreH6 : (high < intervalsSize)) (PreH7 : ((low - 1) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (pivot_end = (Znth high ed1 (0 : Int)))) (PreH11 : (PairIntervals st1 ed1 ps1)) (PreH12 : (LomutoScanState ps ps1 low high i j pivot_end)) ,
  (intArray.full st intervalsSize st1_2)
  ** (intArray.full ed intervalsSize ed1_2)
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "ed" ) )) # Ptr |-> (ed))
  ** ((( &( "intervalsSize" ) )) # Int |-> (intervalsSize))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "pivot_end" ) )) # Int |-> (pivot_end))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def partition_intervals_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (st_l : (List Int)) (ed_l : (List Int)) (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) (low : Int) (high : Int) ,
forall (PreH1 : ((0 : Int) <= low)) (PreH2 : (low <= high)) (PreH3 : (high < intervalsSize)) (PreH4 : (PairIntervals st_l ed_l ps)) ,
  (intArray.full ed intervalsSize ed_l)
  ** (intArray.full st intervalsSize st_l)
|--
  EX st1 : (List Int), EX ed1 : (List Int), EX ps1 : (List interval),
  “ ((0 : Int) <= low) ” &&
  “ (low <= high) ” &&
  “ (high < intervalsSize) ” &&
  “ ((low - 1) <= (low - 1)) ” &&
  “ ((low - 1) < low) ” &&
  “ (low <= high) ” &&
  “ ((Znth high ed_l (0 : Int)) = (Znth high ed1 (0 : Int))) ” &&
  “ (PairIntervals st1 ed1 ps1) ” &&
  “ (LomutoScanState ps ps1 low high (low - 1) low (Znth high ed_l (0 : Int))) ”
  &&  (intArray.full st intervalsSize st1)
  ** (intArray.full ed intervalsSize ed1)
) ∨
(
forall (st_l : (List Int)) (ed_l : (List Int)) (ps : (List interval)) (intervalsSize : Int) (low : Int) (high : Int) ,
forall (PreH1 : ((0 : Int) <= low)) (PreH2 : (low <= high)) (PreH3 : (high < intervalsSize)) (PreH4 : (PairIntervals st_l ed_l ps)) ,
  TT && emp 
|--
  EX ps1 : (List interval),
  “ ((low - 1) <= (low - 1)) ” &&
  “ ((low - 1) < low) ” &&
  “ (PairIntervals st_l ed_l ps1) ” &&
  “ (LomutoScanState ps ps1 low high (low - 1) low (Znth high ed_l (0 : Int))) ”
  &&  emp
)

noncomputable def partition_intervals_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) (low : Int) (high : Int) (st1 : (List Int)) (ed1 : (List Int)) (ps1 : (List interval)) (i : Int) (j : Int) (pivot_end : Int) (st1_2 : (List Int)) (ed1_2 : (List Int)) (ps1_2 : (List interval)) ,
forall (PreH1 : (PairIntervals st1_2 ed1_2 ps1_2)) (PreH2 : (IntervalSwappedAt ps1 ps1_2 (i + 1) j)) (PreH3 : ((Znth j ed1 (0 : Int)) <= pivot_end)) (PreH4 : (j < high)) (PreH5 : ((0 : Int) <= low)) (PreH6 : (low <= high)) (PreH7 : (high < intervalsSize)) (PreH8 : ((low - 1) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (pivot_end = (Znth high ed1 (0 : Int)))) (PreH12 : (PairIntervals st1 ed1 ps1)) (PreH13 : (LomutoScanState ps ps1 low high i j pivot_end)) ,
  (intArray.full st intervalsSize st1_2)
  ** (intArray.full ed intervalsSize ed1_2)
|--
  EX st1_3 : (List Int), EX ed1_3 : (List Int), EX ps1_3 : (List interval),
  “ ((0 : Int) <= low) ” &&
  “ (low <= high) ” &&
  “ (high < intervalsSize) ” &&
  “ ((low - 1) <= (i + 1)) ” &&
  “ ((i + 1) < (j + 1)) ” &&
  “ ((j + 1) <= high) ” &&
  “ (pivot_end = (Znth high ed1_3 (0 : Int))) ” &&
  “ (PairIntervals st1_3 ed1_3 ps1_3) ” &&
  “ (LomutoScanState ps ps1_3 low high (i + 1) (j + 1) pivot_end) ”
  &&  (intArray.full st intervalsSize st1_3)
  ** (intArray.full ed intervalsSize ed1_3)
) ∨
(
forall (ps : (List interval)) (intervalsSize : Int) (low : Int) (high : Int) (st1 : (List Int)) (ed1 : (List Int)) (ps1 : (List interval)) (i : Int) (j : Int) (pivot_end : Int) (st1_2 : (List Int)) (ed1_2 : (List Int)) (ps1_2 : (List interval)) ,
forall (PreH1 : (PairIntervals st1_2 ed1_2 ps1_2)) (PreH2 : (IntervalSwappedAt ps1 ps1_2 (i + 1) j)) (PreH3 : ((Znth j ed1 (0 : Int)) <= pivot_end)) (PreH4 : (j < high)) (PreH5 : ((0 : Int) <= low)) (PreH6 : (low <= high)) (PreH7 : (high < intervalsSize)) (PreH8 : ((low - 1) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (pivot_end = (Znth high ed1 (0 : Int)))) (PreH12 : (PairIntervals st1 ed1 ps1)) (PreH13 : (LomutoScanState ps ps1 low high i j pivot_end)) ,
  TT && emp 
|--
  EX ps1_3 : (List interval),
  “ ((low - 1) <= (i + 1)) ” &&
  “ ((i + 1) < (j + 1)) ” &&
  “ ((j + 1) <= high) ” &&
  “ ((Znth high ed1 (0 : Int)) = (Znth high ed1_2 (0 : Int))) ” &&
  “ (PairIntervals st1_2 ed1_2 ps1_3) ” &&
  “ (LomutoScanState ps ps1_3 low high (i + 1) (j + 1) (Znth high ed1 (0 : Int))) ”
  &&  emp
)

noncomputable def partition_intervals_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) (low : Int) (high : Int) (st1 : (List Int)) (ed1 : (List Int)) (ps1 : (List interval)) (i : Int) (j : Int) (pivot_end : Int) ,
forall (PreH1 : ((Znth j ed1 (0 : Int)) > pivot_end)) (PreH2 : (j < high)) (PreH3 : ((0 : Int) <= low)) (PreH4 : (low <= high)) (PreH5 : (high < intervalsSize)) (PreH6 : ((low - 1) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (pivot_end = (Znth high ed1 (0 : Int)))) (PreH10 : (PairIntervals st1 ed1 ps1)) (PreH11 : (LomutoScanState ps ps1 low high i j pivot_end)) ,
  (intArray.full ed intervalsSize ed1)
  ** (intArray.full st intervalsSize st1)
|--
  EX st1_2 : (List Int), EX ed1_2 : (List Int), EX ps1_2 : (List interval),
  “ ((0 : Int) <= low) ” &&
  “ (low <= high) ” &&
  “ (high < intervalsSize) ” &&
  “ ((low - 1) <= i) ” &&
  “ (i < (j + 1)) ” &&
  “ ((j + 1) <= high) ” &&
  “ (pivot_end = (Znth high ed1_2 (0 : Int))) ” &&
  “ (PairIntervals st1_2 ed1_2 ps1_2) ” &&
  “ (LomutoScanState ps ps1_2 low high i (j + 1) pivot_end) ”
  &&  (intArray.full st intervalsSize st1_2)
  ** (intArray.full ed intervalsSize ed1_2)
) ∨
(
forall (ps : (List interval)) (intervalsSize : Int) (low : Int) (high : Int) (st1 : (List Int)) (ed1 : (List Int)) (ps1 : (List interval)) (i : Int) (j : Int) (pivot_end : Int) ,
forall (PreH1 : ((Znth j ed1 (0 : Int)) > pivot_end)) (PreH2 : (j < high)) (PreH3 : ((0 : Int) <= low)) (PreH4 : (low <= high)) (PreH5 : (high < intervalsSize)) (PreH6 : ((low - 1) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (pivot_end = (Znth high ed1 (0 : Int)))) (PreH10 : (PairIntervals st1 ed1 ps1)) (PreH11 : (LomutoScanState ps ps1 low high i j pivot_end)) ,
  TT && emp 
|--
  EX ps1_2 : (List interval),
  “ (i < (j + 1)) ” &&
  “ ((j + 1) <= high) ” &&
  “ (PairIntervals st1 ed1 ps1_2) ” &&
  “ (LomutoScanState ps ps1_2 low high i (j + 1) (Znth high ed1 (0 : Int))) ”
  &&  emp
)

noncomputable def partition_intervals_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) (low : Int) (high : Int) (st1 : (List Int)) (ed1 : (List Int)) (ps1 : (List interval)) (i : Int) (j : Int) (pivot_end : Int) (st1_2 : (List Int)) (ed1_2 : (List Int)) (ps1_2 : (List interval)) ,
forall (PreH1 : (PairIntervals st1_2 ed1_2 ps1_2)) (PreH2 : (IntervalSwappedAt ps1 ps1_2 (i + 1) high)) (PreH3 : (j >= high)) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= high)) (PreH6 : (high < intervalsSize)) (PreH7 : ((low - 1) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (pivot_end = (Znth high ed1 (0 : Int)))) (PreH11 : (PairIntervals st1 ed1 ps1)) (PreH12 : (LomutoScanState ps ps1 low high i j pivot_end)) ,
  (intArray.full st intervalsSize st1_2)
  ** (intArray.full ed intervalsSize ed1_2)
|--
  EX st1_3 : (List Int), EX ed1_3 : (List Int), EX ps1_3 : (List interval),
  “ (PairIntervals st1_3 ed1_3 ps1_3) ” &&
  “ (IntervalPermutation ps ps1_3) ” &&
  “ (IntervalSameOutsideRange ps ps1_3 low high) ” &&
  “ (IntervalPartitionedAt ps1_3 low high (i + 1)) ”
  &&  (intArray.full st intervalsSize st1_3)
  ** (intArray.full ed intervalsSize ed1_3)
) ∨
(
forall (ps : (List interval)) (intervalsSize : Int) (low : Int) (high : Int) (st1 : (List Int)) (ed1 : (List Int)) (ps1 : (List interval)) (i : Int) (j : Int) (pivot_end : Int) (st1_2 : (List Int)) (ed1_2 : (List Int)) (ps1_2 : (List interval)) ,
forall (PreH1 : (PairIntervals st1_2 ed1_2 ps1_2)) (PreH2 : (IntervalSwappedAt ps1 ps1_2 (i + 1) high)) (PreH3 : (j >= high)) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= high)) (PreH6 : (high < intervalsSize)) (PreH7 : ((low - 1) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (pivot_end = (Znth high ed1 (0 : Int)))) (PreH11 : (PairIntervals st1 ed1 ps1)) (PreH12 : (LomutoScanState ps ps1 low high i j pivot_end)) ,
  TT && emp 
|--
  EX ps1_3 : (List interval),
  “ (PairIntervals st1_2 ed1_2 ps1_3) ” &&
  “ (IntervalPermutation ps ps1_3) ” &&
  “ (IntervalSameOutsideRange ps ps1_3 low high) ” &&
  “ (IntervalPartitionedAt ps1_3 low high (i + 1)) ”
  &&  emp
)

noncomputable def partition_intervals_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (st_l : (List Int)) (ed_l : (List Int)) (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) (low : Int) (high : Int) ,
forall (PreH1 : ((0 : Int) <= low)) (PreH2 : (low <= high)) (PreH3 : (high < intervalsSize)) (PreH4 : (PairIntervals st_l ed_l ps)) ,
  (intArray.full st intervalsSize st_l)
  ** (intArray.full ed intervalsSize ed_l)
|--
  “ ((0 : Int) <= low) ” &&
  “ (low <= high) ” &&
  “ (high < intervalsSize) ” &&
  “ (PairIntervals st_l ed_l ps) ”
  &&  (((ed + (high * sizeof(INT)))) # Int |-> ((Znth high ed_l (0 : Int))))
  ** (intArray.missing_i ed high (0 : Int) intervalsSize ed_l)
  ** (intArray.full st intervalsSize st_l)

noncomputable def partition_intervals_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) (low : Int) (high : Int) (st1 : (List Int)) (ed1 : (List Int)) (ps1 : (List interval)) (i : Int) (j : Int) (pivot_end : Int) ,
forall (PreH1 : (j < high)) (PreH2 : ((0 : Int) <= low)) (PreH3 : (low <= high)) (PreH4 : (high < intervalsSize)) (PreH5 : ((low - 1) <= i)) (PreH6 : (i < j)) (PreH7 : (j <= high)) (PreH8 : (pivot_end = (Znth high ed1 (0 : Int)))) (PreH9 : (PairIntervals st1 ed1 ps1)) (PreH10 : (LomutoScanState ps ps1 low high i j pivot_end)) ,
  (intArray.full st intervalsSize st1)
  ** (intArray.full ed intervalsSize ed1)
|--
  “ (j < high) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low <= high) ” &&
  “ (high < intervalsSize) ” &&
  “ ((low - 1) <= i) ” &&
  “ (i < j) ” &&
  “ (j <= high) ” &&
  “ (pivot_end = (Znth high ed1 (0 : Int))) ” &&
  “ (PairIntervals st1 ed1 ps1) ” &&
  “ (LomutoScanState ps ps1 low high i j pivot_end) ”
  &&  (((ed + (j * sizeof(INT)))) # Int |-> ((Znth j ed1 (0 : Int))))
  ** (intArray.missing_i ed j (0 : Int) intervalsSize ed1)
  ** (intArray.full st intervalsSize st1)

noncomputable def partition_intervals_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) (low : Int) (high : Int) (st1 : (List Int)) (ed1 : (List Int)) (ps1 : (List interval)) (i : Int) (j : Int) (pivot_end : Int) ,
forall (PreH1 : ((Znth j ed1 (0 : Int)) <= pivot_end)) (PreH2 : (j < high)) (PreH3 : ((0 : Int) <= low)) (PreH4 : (low <= high)) (PreH5 : (high < intervalsSize)) (PreH6 : ((low - 1) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (pivot_end = (Znth high ed1 (0 : Int)))) (PreH10 : (PairIntervals st1 ed1 ps1)) (PreH11 : (LomutoScanState ps ps1 low high i j pivot_end)) ,
  (intArray.full ed intervalsSize ed1)
  ** (intArray.full st intervalsSize st1)
|--
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) < intervalsSize) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < intervalsSize) ” &&
  “ (PairIntervals st1 ed1 ps1) ” &&
  “ ((Znth j ed1 (0 : Int)) <= pivot_end) ” &&
  “ (j < high) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low <= high) ” &&
  “ (high < intervalsSize) ” &&
  “ ((low - 1) <= i) ” &&
  “ (i < j) ” &&
  “ (j <= high) ” &&
  “ (pivot_end = (Znth high ed1 (0 : Int))) ” &&
  “ (PairIntervals st1 ed1 ps1) ” &&
  “ (LomutoScanState ps ps1 low high i j pivot_end) ”
  &&  (intArray.full st intervalsSize st1)
  ** (intArray.full ed intervalsSize ed1)

noncomputable def partition_intervals_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) (low : Int) (high : Int) (st1 : (List Int)) (ed1 : (List Int)) (ps1 : (List interval)) (i : Int) (j : Int) (pivot_end : Int) ,
forall (PreH1 : (j >= high)) (PreH2 : ((0 : Int) <= low)) (PreH3 : (low <= high)) (PreH4 : (high < intervalsSize)) (PreH5 : ((low - 1) <= i)) (PreH6 : (i < j)) (PreH7 : (j <= high)) (PreH8 : (pivot_end = (Znth high ed1 (0 : Int)))) (PreH9 : (PairIntervals st1 ed1 ps1)) (PreH10 : (LomutoScanState ps ps1 low high i j pivot_end)) ,
  (intArray.full st intervalsSize st1)
  ** (intArray.full ed intervalsSize ed1)
|--
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) < intervalsSize) ” &&
  “ ((0 : Int) <= high) ” &&
  “ (high < intervalsSize) ” &&
  “ (PairIntervals st1 ed1 ps1) ” &&
  “ (j >= high) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low <= high) ” &&
  “ (high < intervalsSize) ” &&
  “ ((low - 1) <= i) ” &&
  “ (i < j) ” &&
  “ (j <= high) ” &&
  “ (pivot_end = (Znth high ed1 (0 : Int))) ” &&
  “ (PairIntervals st1 ed1 ps1) ” &&
  “ (LomutoScanState ps ps1 low high i j pivot_end) ”
  &&  (intArray.full st intervalsSize st1)
  ** (intArray.full ed intervalsSize ed1)

noncomputable def quicksort_intervals_range_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (st_l : (List Int)) (ed_l : (List Int)) (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) (left : Int) (right : Int) (st1 : (List Int)) (ed1 : (List Int)) (ps1 : (List interval)) (retval : Int) ,
forall (PreH1 : (retval > left)) (PreH2 : (PairIntervals st1 ed1 ps1)) (PreH3 : (IntervalPermutation ps ps1)) (PreH4 : (IntervalSameOutsideRange ps ps1 left right)) (PreH5 : (IntervalPartitionedAt ps1 left right retval)) (PreH6 : (left < right)) (PreH7 : ((0 : Int) <= intervalsSize)) (PreH8 : ((0 : Int) <= left)) (PreH9 : ((-1) <= right)) (PreH10 : (right < intervalsSize)) (PreH11 : (PairIntervals st_l ed_l ps)) ,
  (intArray.full st intervalsSize st1)
  ** (intArray.full ed intervalsSize ed1)
  ** ((( &( "pivot" ) )) # Int |-> (retval))
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "ed" ) )) # Ptr |-> (ed))
  ** ((( &( "intervalsSize" ) )) # Int |-> (intervalsSize))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ ((retval - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (retval - 1)) ”

noncomputable def quicksort_intervals_range_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (st_l : (List Int)) (ed_l : (List Int)) (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) (left : Int) (right : Int) (st1 : (List Int)) (ed1 : (List Int)) (ps1 : (List interval)) (retval : Int) ,
forall (PreH1 : (retval > left)) (PreH2 : (PairIntervals st1 ed1 ps1)) (PreH3 : (IntervalPermutation ps ps1)) (PreH4 : (IntervalSameOutsideRange ps ps1 left right)) (PreH5 : (IntervalPartitionedAt ps1 left right retval)) (PreH6 : (left < right)) (PreH7 : ((0 : Int) <= intervalsSize)) (PreH8 : ((0 : Int) <= left)) (PreH9 : ((-1) <= right)) (PreH10 : (right < intervalsSize)) (PreH11 : (PairIntervals st_l ed_l ps)) ,
  (intArray.full st intervalsSize st1)
  ** (intArray.full ed intervalsSize ed1)
  ** ((( &( "pivot" ) )) # Int |-> (retval))
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "ed" ) )) # Ptr |-> (ed))
  ** ((( &( "intervalsSize" ) )) # Int |-> (intervalsSize))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def quicksort_intervals_range_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) (left : Int) (right : Int) (current_st : (List Int)) (current_ed : (List Int)) (current_ps : (List interval)) (pivot : Int) ,
forall (PreH1 : (pivot < right)) (PreH2 : ((0 : Int) <= intervalsSize)) (PreH3 : ((0 : Int) <= left)) (PreH4 : (left < right)) (PreH5 : (right < intervalsSize)) (PreH6 : (left <= pivot)) (PreH7 : (pivot <= right)) (PreH8 : (PairIntervals current_st current_ed current_ps)) (PreH9 : (IntervalPermutation ps current_ps)) (PreH10 : (IntervalSameOutsideRange ps current_ps left right)) (PreH11 : (IntervalPartitionedAt current_ps left right pivot)) (PreH12 : (IntervalsEndSortedRange current_ps left (pivot - 1))) ,
  ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "ed" ) )) # Ptr |-> (ed))
  ** ((( &( "intervalsSize" ) )) # Int |-> (intervalsSize))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** (intArray.full st intervalsSize current_st)
  ** (intArray.full ed intervalsSize current_ed)
|--
  “ ((pivot + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (pivot + 1)) ”

noncomputable def quicksort_intervals_range_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) (left : Int) (right : Int) (current_st : (List Int)) (current_ed : (List Int)) (current_ps : (List interval)) (pivot : Int) ,
forall (PreH1 : (pivot < right)) (PreH2 : ((0 : Int) <= intervalsSize)) (PreH3 : ((0 : Int) <= left)) (PreH4 : (left < right)) (PreH5 : (right < intervalsSize)) (PreH6 : (left <= pivot)) (PreH7 : (pivot <= right)) (PreH8 : (PairIntervals current_st current_ed current_ps)) (PreH9 : (IntervalPermutation ps current_ps)) (PreH10 : (IntervalSameOutsideRange ps current_ps left right)) (PreH11 : (IntervalPartitionedAt current_ps left right pivot)) (PreH12 : (IntervalsEndSortedRange current_ps left (pivot - 1))) ,
  ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "ed" ) )) # Ptr |-> (ed))
  ** ((( &( "intervalsSize" ) )) # Int |-> (intervalsSize))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** (intArray.full st intervalsSize current_st)
  ** (intArray.full ed intervalsSize current_ed)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def quicksort_intervals_range_entail_wit_1_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (st_l : (List Int)) (ed_l : (List Int)) (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) (left : Int) (right : Int) (st1 : (List Int)) (ed1 : (List Int)) (ps1 : (List interval)) (retval : Int) (st1_2 : (List Int)) (ed1_2 : (List Int)) (ps1_2 : (List interval)) ,
forall (PreH1 : (PairIntervals st1_2 ed1_2 ps1_2)) (PreH2 : (IntervalPermutation ps1 ps1_2)) (PreH3 : (IntervalSameOutsideRange ps1 ps1_2 left (retval - 1))) (PreH4 : (IntervalsEndSortedRange ps1_2 left (retval - 1))) (PreH5 : (retval > left)) (PreH6 : (PairIntervals st1 ed1 ps1)) (PreH7 : (IntervalPermutation ps ps1)) (PreH8 : (IntervalSameOutsideRange ps ps1 left right)) (PreH9 : (IntervalPartitionedAt ps1 left right retval)) (PreH10 : (left < right)) (PreH11 : ((0 : Int) <= intervalsSize)) (PreH12 : ((0 : Int) <= left)) (PreH13 : ((-1) <= right)) (PreH14 : (right < intervalsSize)) (PreH15 : (PairIntervals st_l ed_l ps)) ,
  (intArray.full st intervalsSize st1_2)
  ** (intArray.full ed intervalsSize ed1_2)
|--
  EX current_st : (List Int), EX current_ed : (List Int), EX current_ps : (List interval),
  “ ((0 : Int) <= intervalsSize) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < right) ” &&
  “ (right < intervalsSize) ” &&
  “ (left <= retval) ” &&
  “ (retval <= right) ” &&
  “ (PairIntervals current_st current_ed current_ps) ” &&
  “ (IntervalPermutation ps current_ps) ” &&
  “ (IntervalSameOutsideRange ps current_ps left right) ” &&
  “ (IntervalPartitionedAt current_ps left right retval) ” &&
  “ (IntervalsEndSortedRange current_ps left (retval - 1)) ”
  &&  (intArray.full st intervalsSize current_st)
  ** (intArray.full ed intervalsSize current_ed)
) ∨
(
forall (st_l : (List Int)) (ed_l : (List Int)) (ps : (List interval)) (intervalsSize : Int) (left : Int) (right : Int) (st1 : (List Int)) (ed1 : (List Int)) (ps1 : (List interval)) (retval : Int) (st1_2 : (List Int)) (ed1_2 : (List Int)) (ps1_2 : (List interval)) ,
forall (PreH1 : (PairIntervals st1_2 ed1_2 ps1_2)) (PreH2 : (IntervalPermutation ps1 ps1_2)) (PreH3 : (IntervalSameOutsideRange ps1 ps1_2 left (retval - 1))) (PreH4 : (IntervalsEndSortedRange ps1_2 left (retval - 1))) (PreH5 : (retval > left)) (PreH6 : (PairIntervals st1 ed1 ps1)) (PreH7 : (IntervalPermutation ps ps1)) (PreH8 : (IntervalSameOutsideRange ps ps1 left right)) (PreH9 : (IntervalPartitionedAt ps1 left right retval)) (PreH10 : (left < right)) (PreH11 : ((0 : Int) <= intervalsSize)) (PreH12 : ((0 : Int) <= left)) (PreH13 : ((-1) <= right)) (PreH14 : (right < intervalsSize)) (PreH15 : (PairIntervals st_l ed_l ps)) ,
  TT && emp 
|--
  EX current_ps : (List interval),
  “ (left <= retval) ” &&
  “ (retval <= right) ” &&
  “ (PairIntervals st1_2 ed1_2 current_ps) ” &&
  “ (IntervalPermutation ps current_ps) ” &&
  “ (IntervalSameOutsideRange ps current_ps left right) ” &&
  “ (IntervalPartitionedAt current_ps left right retval) ” &&
  “ (IntervalsEndSortedRange current_ps left (retval - 1)) ”
  &&  emp
)

noncomputable def quicksort_intervals_range_entail_wit_1_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (st_l : (List Int)) (ed_l : (List Int)) (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) (left : Int) (right : Int) (st1 : (List Int)) (ed1 : (List Int)) (ps1 : (List interval)) (retval : Int) ,
forall (PreH1 : (retval <= left)) (PreH2 : (PairIntervals st1 ed1 ps1)) (PreH3 : (IntervalPermutation ps ps1)) (PreH4 : (IntervalSameOutsideRange ps ps1 left right)) (PreH5 : (IntervalPartitionedAt ps1 left right retval)) (PreH6 : (left < right)) (PreH7 : ((0 : Int) <= intervalsSize)) (PreH8 : ((0 : Int) <= left)) (PreH9 : ((-1) <= right)) (PreH10 : (right < intervalsSize)) (PreH11 : (PairIntervals st_l ed_l ps)) ,
  (intArray.full st intervalsSize st1)
  ** (intArray.full ed intervalsSize ed1)
|--
  EX current_st : (List Int), EX current_ed : (List Int), EX current_ps : (List interval),
  “ ((0 : Int) <= intervalsSize) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < right) ” &&
  “ (right < intervalsSize) ” &&
  “ (left <= retval) ” &&
  “ (retval <= right) ” &&
  “ (PairIntervals current_st current_ed current_ps) ” &&
  “ (IntervalPermutation ps current_ps) ” &&
  “ (IntervalSameOutsideRange ps current_ps left right) ” &&
  “ (IntervalPartitionedAt current_ps left right retval) ” &&
  “ (IntervalsEndSortedRange current_ps left (retval - 1)) ”
  &&  (intArray.full st intervalsSize current_st)
  ** (intArray.full ed intervalsSize current_ed)
) ∨
(
forall (st_l : (List Int)) (ed_l : (List Int)) (ps : (List interval)) (intervalsSize : Int) (left : Int) (right : Int) (st1 : (List Int)) (ed1 : (List Int)) (ps1 : (List interval)) (retval : Int) ,
forall (PreH1 : (retval <= left)) (PreH2 : (PairIntervals st1 ed1 ps1)) (PreH3 : (IntervalPermutation ps ps1)) (PreH4 : (IntervalSameOutsideRange ps ps1 left right)) (PreH5 : (IntervalPartitionedAt ps1 left right retval)) (PreH6 : (left < right)) (PreH7 : ((0 : Int) <= intervalsSize)) (PreH8 : ((0 : Int) <= left)) (PreH9 : ((-1) <= right)) (PreH10 : (right < intervalsSize)) (PreH11 : (PairIntervals st_l ed_l ps)) ,
  TT && emp 
|--
  EX current_ps : (List interval),
  “ (left <= retval) ” &&
  “ (retval <= right) ” &&
  “ (PairIntervals st1 ed1 current_ps) ” &&
  “ (IntervalPermutation ps current_ps) ” &&
  “ (IntervalSameOutsideRange ps current_ps left right) ” &&
  “ (IntervalPartitionedAt current_ps left right retval) ” &&
  “ (IntervalsEndSortedRange current_ps left (retval - 1)) ”
  &&  emp
)

noncomputable def quicksort_intervals_range_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) (left : Int) (right : Int) (current_st : (List Int)) (current_ed : (List Int)) (current_ps : (List interval)) (pivot : Int) (st1 : (List Int)) (ed1 : (List Int)) (ps1 : (List interval)) ,
forall (PreH1 : (PairIntervals st1 ed1 ps1)) (PreH2 : (IntervalPermutation current_ps ps1)) (PreH3 : (IntervalSameOutsideRange current_ps ps1 (pivot + 1) right)) (PreH4 : (IntervalsEndSortedRange ps1 (pivot + 1) right)) (PreH5 : (pivot < right)) (PreH6 : ((0 : Int) <= intervalsSize)) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left < right)) (PreH9 : (right < intervalsSize)) (PreH10 : (left <= pivot)) (PreH11 : (pivot <= right)) (PreH12 : (PairIntervals current_st current_ed current_ps)) (PreH13 : (IntervalPermutation ps current_ps)) (PreH14 : (IntervalSameOutsideRange ps current_ps left right)) (PreH15 : (IntervalPartitionedAt current_ps left right pivot)) (PreH16 : (IntervalsEndSortedRange current_ps left (pivot - 1))) ,
  (intArray.full st intervalsSize st1)
  ** (intArray.full ed intervalsSize ed1)
|--
  EX st1_2 : (List Int), EX ed1_2 : (List Int), EX ps1_2 : (List interval),
  “ (PairIntervals st1_2 ed1_2 ps1_2) ” &&
  “ (IntervalPermutation ps ps1_2) ” &&
  “ (IntervalSameOutsideRange ps ps1_2 left right) ” &&
  “ (IntervalsEndSortedRange ps1_2 left right) ”
  &&  (intArray.full st intervalsSize st1_2)
  ** (intArray.full ed intervalsSize ed1_2)
) ∨
(
forall (ps : (List interval)) (intervalsSize : Int) (left : Int) (right : Int) (current_st : (List Int)) (current_ed : (List Int)) (current_ps : (List interval)) (pivot : Int) (st1 : (List Int)) (ed1 : (List Int)) (ps1 : (List interval)) ,
forall (PreH1 : (PairIntervals st1 ed1 ps1)) (PreH2 : (IntervalPermutation current_ps ps1)) (PreH3 : (IntervalSameOutsideRange current_ps ps1 (pivot + 1) right)) (PreH4 : (IntervalsEndSortedRange ps1 (pivot + 1) right)) (PreH5 : (pivot < right)) (PreH6 : ((0 : Int) <= intervalsSize)) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left < right)) (PreH9 : (right < intervalsSize)) (PreH10 : (left <= pivot)) (PreH11 : (pivot <= right)) (PreH12 : (PairIntervals current_st current_ed current_ps)) (PreH13 : (IntervalPermutation ps current_ps)) (PreH14 : (IntervalSameOutsideRange ps current_ps left right)) (PreH15 : (IntervalPartitionedAt current_ps left right pivot)) (PreH16 : (IntervalsEndSortedRange current_ps left (pivot - 1))) ,
  TT && emp 
|--
  EX ps1_2 : (List interval),
  “ (PairIntervals st1 ed1 ps1_2) ” &&
  “ (IntervalPermutation ps ps1_2) ” &&
  “ (IntervalSameOutsideRange ps ps1_2 left right) ” &&
  “ (IntervalsEndSortedRange ps1_2 left right) ”
  &&  emp
)

noncomputable def quicksort_intervals_range_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) (left : Int) (right : Int) (current_st : (List Int)) (current_ed : (List Int)) (current_ps : (List interval)) (pivot : Int) ,
forall (PreH1 : (pivot >= right)) (PreH2 : ((0 : Int) <= intervalsSize)) (PreH3 : ((0 : Int) <= left)) (PreH4 : (left < right)) (PreH5 : (right < intervalsSize)) (PreH6 : (left <= pivot)) (PreH7 : (pivot <= right)) (PreH8 : (PairIntervals current_st current_ed current_ps)) (PreH9 : (IntervalPermutation ps current_ps)) (PreH10 : (IntervalSameOutsideRange ps current_ps left right)) (PreH11 : (IntervalPartitionedAt current_ps left right pivot)) (PreH12 : (IntervalsEndSortedRange current_ps left (pivot - 1))) ,
  (intArray.full st intervalsSize current_st)
  ** (intArray.full ed intervalsSize current_ed)
|--
  EX st1 : (List Int), EX ed1 : (List Int), EX ps1 : (List interval),
  “ (PairIntervals st1 ed1 ps1) ” &&
  “ (IntervalPermutation ps ps1) ” &&
  “ (IntervalSameOutsideRange ps ps1 left right) ” &&
  “ (IntervalsEndSortedRange ps1 left right) ”
  &&  (intArray.full st intervalsSize st1)
  ** (intArray.full ed intervalsSize ed1)
) ∨
(
forall (ps : (List interval)) (intervalsSize : Int) (left : Int) (right : Int) (current_st : (List Int)) (current_ed : (List Int)) (current_ps : (List interval)) (pivot : Int) ,
forall (PreH1 : (pivot >= right)) (PreH2 : ((0 : Int) <= intervalsSize)) (PreH3 : ((0 : Int) <= left)) (PreH4 : (left < right)) (PreH5 : (right < intervalsSize)) (PreH6 : (left <= pivot)) (PreH7 : (pivot <= right)) (PreH8 : (PairIntervals current_st current_ed current_ps)) (PreH9 : (IntervalPermutation ps current_ps)) (PreH10 : (IntervalSameOutsideRange ps current_ps left right)) (PreH11 : (IntervalPartitionedAt current_ps left right pivot)) (PreH12 : (IntervalsEndSortedRange current_ps left (pivot - 1))) ,
  TT && emp 
|--
  EX ps1 : (List interval),
  “ (PairIntervals current_st current_ed ps1) ” &&
  “ (IntervalPermutation ps ps1) ” &&
  “ (IntervalSameOutsideRange ps ps1 left right) ” &&
  “ (IntervalsEndSortedRange ps1 left right) ”
  &&  emp
)

noncomputable def quicksort_intervals_range_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (st_l : (List Int)) (ed_l : (List Int)) (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left >= right)) (PreH2 : ((0 : Int) <= intervalsSize)) (PreH3 : ((0 : Int) <= left)) (PreH4 : ((-1) <= right)) (PreH5 : (right < intervalsSize)) (PreH6 : (PairIntervals st_l ed_l ps)) ,
  (intArray.full st intervalsSize st_l)
  ** (intArray.full ed intervalsSize ed_l)
|--
  EX st1 : (List Int), EX ed1 : (List Int), EX ps1 : (List interval),
  “ (PairIntervals st1 ed1 ps1) ” &&
  “ (IntervalPermutation ps ps1) ” &&
  “ (IntervalSameOutsideRange ps ps1 left right) ” &&
  “ (IntervalsEndSortedRange ps1 left right) ”
  &&  (intArray.full st intervalsSize st1)
  ** (intArray.full ed intervalsSize ed1)
) ∨
(
forall (st_l : (List Int)) (ed_l : (List Int)) (ps : (List interval)) (intervalsSize : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left >= right)) (PreH2 : ((0 : Int) <= intervalsSize)) (PreH3 : ((0 : Int) <= left)) (PreH4 : ((-1) <= right)) (PreH5 : (right < intervalsSize)) (PreH6 : (PairIntervals st_l ed_l ps)) ,
  TT && emp 
|--
  EX ps1 : (List interval),
  “ (PairIntervals st_l ed_l ps1) ” &&
  “ (IntervalPermutation ps ps1) ” &&
  “ (IntervalSameOutsideRange ps ps1 left right) ” &&
  “ (IntervalsEndSortedRange ps1 left right) ”
  &&  emp
)

noncomputable def quicksort_intervals_range_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (st_l : (List Int)) (ed_l : (List Int)) (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left < right)) (PreH2 : ((0 : Int) <= intervalsSize)) (PreH3 : ((0 : Int) <= left)) (PreH4 : ((-1) <= right)) (PreH5 : (right < intervalsSize)) (PreH6 : (PairIntervals st_l ed_l ps)) ,
  (intArray.full st intervalsSize st_l)
  ** (intArray.full ed intervalsSize ed_l)
|--
  “ ((0 : Int) <= left) ” &&
  “ (left <= right) ” &&
  “ (right < intervalsSize) ” &&
  “ (PairIntervals st_l ed_l ps) ” &&
  “ (left < right) ” &&
  “ ((0 : Int) <= intervalsSize) ” &&
  “ ((0 : Int) <= left) ” &&
  “ ((-1) <= right) ” &&
  “ (right < intervalsSize) ” &&
  “ (PairIntervals st_l ed_l ps) ”
  &&  (intArray.full st intervalsSize st_l)
  ** (intArray.full ed intervalsSize ed_l)

noncomputable def quicksort_intervals_range_partial_solve_wit_2_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (st_l : (List Int)) (ed_l : (List Int)) (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) (left : Int) (right : Int) (st1 : (List Int)) (ed1 : (List Int)) (ps1 : (List interval)) (retval : Int) ,
forall (PreH1 : (retval > left)) (PreH2 : (PairIntervals st1 ed1 ps1)) (PreH3 : (IntervalPermutation ps ps1)) (PreH4 : (IntervalSameOutsideRange ps ps1 left right)) (PreH5 : (IntervalPartitionedAt ps1 left right retval)) (PreH6 : (left < right)) (PreH7 : ((0 : Int) <= intervalsSize)) (PreH8 : ((0 : Int) <= left)) (PreH9 : ((-1) <= right)) (PreH10 : (right < intervalsSize)) (PreH11 : (PairIntervals st_l ed_l ps)) ,
  (intArray.full st intervalsSize st1)
  ** (intArray.full ed intervalsSize ed1)
  ** ((( &( "pivot" ) )) # Int |-> (retval))
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "ed" ) )) # Ptr |-> (ed))
  ** ((( &( "intervalsSize" ) )) # Int |-> (intervalsSize))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ ((retval - 1) < intervalsSize) ”
) ∨
(
forall (st_l : (List Int)) (ed_l : (List Int)) (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) (left : Int) (right : Int) (st1 : (List Int)) (ed1 : (List Int)) (ps1 : (List interval)) (retval : Int) ,
forall (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (intervalsSize <= INT_MAX)) (PreH4 : (retval <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (intervalsSize >= INT_MIN)) (PreH8 : (retval >= INT_MIN)) (PreH9 : (retval > left)) (PreH10 : (PairIntervals st1 ed1 ps1)) (PreH11 : (IntervalPermutation ps ps1)) (PreH12 : (IntervalSameOutsideRange ps ps1 left right)) (PreH13 : (IntervalPartitionedAt ps1 left right retval)) (PreH14 : (left < right)) (PreH15 : ((0 : Int) <= intervalsSize)) (PreH16 : ((0 : Int) <= left)) (PreH17 : ((-1) <= right)) (PreH18 : (right < intervalsSize)) (PreH19 : (PairIntervals st_l ed_l ps)) ,
  (intArray.full st intervalsSize st1)
  ** (intArray.full ed intervalsSize ed1)
  ** ((( &( "pivot" ) )) # Int |-> (retval))
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "ed" ) )) # Ptr |-> (ed))
  ** ((( &( "intervalsSize" ) )) # Int |-> (intervalsSize))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ ((retval - 1) < intervalsSize) ”
)

noncomputable def quicksort_intervals_range_partial_solve_wit_2_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (st_l : (List Int)) (ed_l : (List Int)) (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) (left : Int) (right : Int) (st1 : (List Int)) (ed1 : (List Int)) (ps1 : (List interval)) (retval : Int) ,
forall (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (intervalsSize <= INT_MAX)) (PreH4 : (retval <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (intervalsSize >= INT_MIN)) (PreH8 : (retval >= INT_MIN)) (PreH9 : (retval > left)) (PreH10 : (PairIntervals st1 ed1 ps1)) (PreH11 : (IntervalPermutation ps ps1)) (PreH12 : (IntervalSameOutsideRange ps ps1 left right)) (PreH13 : (IntervalPartitionedAt ps1 left right retval)) (PreH14 : (left < right)) (PreH15 : ((0 : Int) <= intervalsSize)) (PreH16 : ((0 : Int) <= left)) (PreH17 : ((-1) <= right)) (PreH18 : (right < intervalsSize)) (PreH19 : (PairIntervals st_l ed_l ps)) ,
  (intArray.full st intervalsSize st1)
  ** (intArray.full ed intervalsSize ed1)
  ** ((( &( "pivot" ) )) # Int |-> (retval))
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "ed" ) )) # Ptr |-> (ed))
  ** ((( &( "intervalsSize" ) )) # Int |-> (intervalsSize))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ ((retval - 1) < intervalsSize) ”

noncomputable def quicksort_intervals_range_partial_solve_wit_2_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (st_l : (List Int)) (ed_l : (List Int)) (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) (left : Int) (right : Int) (st1 : (List Int)) (ed1 : (List Int)) (ps1 : (List interval)) (retval : Int) ,
forall (PreH1 : (retval > left)) (PreH2 : (PairIntervals st1 ed1 ps1)) (PreH3 : (IntervalPermutation ps ps1)) (PreH4 : (IntervalSameOutsideRange ps ps1 left right)) (PreH5 : (IntervalPartitionedAt ps1 left right retval)) (PreH6 : (left < right)) (PreH7 : ((0 : Int) <= intervalsSize)) (PreH8 : ((0 : Int) <= left)) (PreH9 : ((-1) <= right)) (PreH10 : (right < intervalsSize)) (PreH11 : (PairIntervals st_l ed_l ps)) ,
  (intArray.full st intervalsSize st1)
  ** (intArray.full ed intervalsSize ed1)
|--
  “ ((0 : Int) <= intervalsSize) ” &&
  “ ((0 : Int) <= left) ” &&
  “ ((-1) <= (retval - 1)) ” &&
  “ ((retval - 1) < intervalsSize) ” &&
  “ (PairIntervals st1 ed1 ps1) ” &&
  “ (retval > left) ” &&
  “ (PairIntervals st1 ed1 ps1) ” &&
  “ (IntervalPermutation ps ps1) ” &&
  “ (IntervalSameOutsideRange ps ps1 left right) ” &&
  “ (IntervalPartitionedAt ps1 left right retval) ” &&
  “ (left < right) ” &&
  “ ((0 : Int) <= intervalsSize) ” &&
  “ ((0 : Int) <= left) ” &&
  “ ((-1) <= right) ” &&
  “ (right < intervalsSize) ” &&
  “ (PairIntervals st_l ed_l ps) ”
  &&  (intArray.full st intervalsSize st1)
  ** (intArray.full ed intervalsSize ed1)

noncomputable def quicksort_intervals_range_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  quicksort_intervals_range_partial_solve_wit_2_pure (programVariables := programVariables) -> quicksort_intervals_range_partial_solve_wit_2_aux (programVariables := programVariables)

noncomputable def quicksort_intervals_range_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) (left : Int) (right : Int) (current_st : (List Int)) (current_ed : (List Int)) (current_ps : (List interval)) (pivot : Int) ,
forall (PreH1 : (pivot < right)) (PreH2 : ((0 : Int) <= intervalsSize)) (PreH3 : ((0 : Int) <= left)) (PreH4 : (left < right)) (PreH5 : (right < intervalsSize)) (PreH6 : (left <= pivot)) (PreH7 : (pivot <= right)) (PreH8 : (PairIntervals current_st current_ed current_ps)) (PreH9 : (IntervalPermutation ps current_ps)) (PreH10 : (IntervalSameOutsideRange ps current_ps left right)) (PreH11 : (IntervalPartitionedAt current_ps left right pivot)) (PreH12 : (IntervalsEndSortedRange current_ps left (pivot - 1))) ,
  (intArray.full st intervalsSize current_st)
  ** (intArray.full ed intervalsSize current_ed)
|--
  “ ((0 : Int) <= intervalsSize) ” &&
  “ ((0 : Int) <= (pivot + 1)) ” &&
  “ ((-1) <= right) ” &&
  “ (right < intervalsSize) ” &&
  “ (PairIntervals current_st current_ed current_ps) ” &&
  “ (pivot < right) ” &&
  “ ((0 : Int) <= intervalsSize) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < right) ” &&
  “ (right < intervalsSize) ” &&
  “ (left <= pivot) ” &&
  “ (pivot <= right) ” &&
  “ (PairIntervals current_st current_ed current_ps) ” &&
  “ (IntervalPermutation ps current_ps) ” &&
  “ (IntervalSameOutsideRange ps current_ps left right) ” &&
  “ (IntervalPartitionedAt current_ps left right pivot) ” &&
  “ (IntervalsEndSortedRange current_ps left (pivot - 1)) ”
  &&  (intArray.full st intervalsSize current_st)
  ** (intArray.full ed intervalsSize current_ed)

noncomputable def quicksort_intervals_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (st_l : (List Int)) (ed_l : (List Int)) (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) ,
forall (PreH1 : ((0 : Int) <= intervalsSize)) (PreH2 : (PairIntervals st_l ed_l ps)) ,
  ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "ed" ) )) # Ptr |-> (ed))
  ** ((( &( "intervalsSize" ) )) # Int |-> (intervalsSize))
  ** (intArray.full st intervalsSize st_l)
  ** (intArray.full ed intervalsSize ed_l)
|--
  “ ((intervalsSize - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (intervalsSize - 1)) ”

noncomputable def quicksort_intervals_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (st_l : (List Int)) (ed_l : (List Int)) (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) ,
forall (PreH1 : ((0 : Int) <= intervalsSize)) (PreH2 : (PairIntervals st_l ed_l ps)) ,
  ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "ed" ) )) # Ptr |-> (ed))
  ** ((( &( "intervalsSize" ) )) # Int |-> (intervalsSize))
  ** (intArray.full st intervalsSize st_l)
  ** (intArray.full ed intervalsSize ed_l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def quicksort_intervals_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (st_l : (List Int)) (ed_l : (List Int)) (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) ,
forall (PreH1 : ((0 : Int) <= intervalsSize)) (PreH2 : (PairIntervals st_l ed_l ps)) ,
  ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "ed" ) )) # Ptr |-> (ed))
  ** ((( &( "intervalsSize" ) )) # Int |-> (intervalsSize))
  ** (intArray.full st intervalsSize st_l)
  ** (intArray.full ed intervalsSize ed_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def quicksort_intervals_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (st_l : (List Int)) (ed_l : (List Int)) (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) (st1 : (List Int)) (ed1 : (List Int)) (ps1 : (List interval)) ,
forall (PreH1 : (PairIntervals st1 ed1 ps1)) (PreH2 : (IntervalPermutation ps ps1)) (PreH3 : (IntervalSameOutsideRange ps ps1 (0 : Int) (intervalsSize - 1))) (PreH4 : (IntervalsEndSortedRange ps1 (0 : Int) (intervalsSize - 1))) (PreH5 : ((0 : Int) <= intervalsSize)) (PreH6 : (PairIntervals st_l ed_l ps)) ,
  (intArray.full st intervalsSize st1)
  ** (intArray.full ed intervalsSize ed1)
|--
  EX st1_2 : (List Int), EX ed1_2 : (List Int), EX ps1_2 : (List interval),
  “ (PairIntervals st1_2 ed1_2 ps1_2) ” &&
  “ (IntervalPermutation ps ps1_2) ” &&
  “ (IntervalsEndSorted ps1_2) ”
  &&  (intArray.full st intervalsSize st1_2)
  ** (intArray.full ed intervalsSize ed1_2)
) ∨
(
forall (st_l : (List Int)) (ed_l : (List Int)) (ps : (List interval)) (intervalsSize : Int) (st1 : (List Int)) (ed1 : (List Int)) (ps1 : (List interval)) ,
forall (PreH1 : (PairIntervals st1 ed1 ps1)) (PreH2 : (IntervalPermutation ps ps1)) (PreH3 : (IntervalSameOutsideRange ps ps1 (0 : Int) (intervalsSize - 1))) (PreH4 : (IntervalsEndSortedRange ps1 (0 : Int) (intervalsSize - 1))) (PreH5 : ((0 : Int) <= intervalsSize)) (PreH6 : (PairIntervals st_l ed_l ps)) ,
  TT && emp 
|--
  EX ps1_2 : (List interval),
  “ (PairIntervals st1 ed1 ps1_2) ” &&
  “ (IntervalPermutation ps ps1_2) ” &&
  “ (IntervalsEndSorted ps1_2) ”
  &&  emp
)

noncomputable def quicksort_intervals_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (st_l : (List Int)) (ed_l : (List Int)) (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) ,
forall (PreH1 : ((0 : Int) <= intervalsSize)) (PreH2 : (PairIntervals st_l ed_l ps)) ,
  (intArray.full st intervalsSize st_l)
  ** (intArray.full ed intervalsSize ed_l)
|--
  “ ((0 : Int) <= intervalsSize) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((-1) <= (intervalsSize - 1)) ” &&
  “ ((intervalsSize - 1) < intervalsSize) ” &&
  “ (PairIntervals st_l ed_l ps) ” &&
  “ ((0 : Int) <= intervalsSize) ” &&
  “ (PairIntervals st_l ed_l ps) ”
  &&  (intArray.full st intervalsSize st_l)
  ** (intArray.full ed intervalsSize ed_l)

noncomputable def eraseOverlapIntervals_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (st_l : (List Int)) (ed_l : (List Int)) (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) (st1 : (List Int)) (ed1 : (List Int)) (ps1 : (List interval)) ,
forall (PreH1 : (PairIntervals st1 ed1 ps1)) (PreH2 : (IntervalPermutation ps ps1)) (PreH3 : (IntervalsEndSorted ps1)) (PreH4 : ((0 : Int) <= intervalsSize)) (PreH5 : (intervalsSize <= 1000)) (PreH6 : (PairIntervals st_l ed_l ps)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) st_l)) (PreH8 : ((@Forall2 Int Int) (LT.lt (α := Int)) st_l ed_l)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ed_l)) ,
  (intArray.full st intervalsSize st1)
  ** (intArray.full ed intervalsSize ed1)
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "ed" ) )) # Ptr |-> (ed))
  ** ((( &( "intervalsSize" ) )) # Int |-> (intervalsSize))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def eraseOverlapIntervals_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (st_l : (List Int)) (ed_l : (List Int)) (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) (st1 : (List Int)) (ed1 : (List Int)) (ps1 : (List interval)) ,
forall (PreH1 : (intervalsSize = (0 : Int))) (PreH2 : (PairIntervals st1 ed1 ps1)) (PreH3 : (IntervalPermutation ps ps1)) (PreH4 : (IntervalsEndSorted ps1)) (PreH5 : ((0 : Int) <= intervalsSize)) (PreH6 : (intervalsSize <= 1000)) (PreH7 : (PairIntervals st_l ed_l ps)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) st_l)) (PreH9 : ((@Forall2 Int Int) (LT.lt (α := Int)) st_l ed_l)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ed_l)) ,
  (intArray.full st intervalsSize st1)
  ** (intArray.full ed intervalsSize ed1)
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "ed" ) )) # Ptr |-> (ed))
  ** ((( &( "intervalsSize" ) )) # Int |-> (intervalsSize))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def eraseOverlapIntervals_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (st_l : (List Int)) (ed_l : (List Int)) (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) (st1 : (List Int)) (ed1 : (List Int)) (ps1 : (List interval)) ,
forall (PreH1 : (intervalsSize ≠ (0 : Int))) (PreH2 : (PairIntervals st1 ed1 ps1)) (PreH3 : (IntervalPermutation ps ps1)) (PreH4 : (IntervalsEndSorted ps1)) (PreH5 : ((0 : Int) <= intervalsSize)) (PreH6 : (intervalsSize <= 1000)) (PreH7 : (PairIntervals st_l ed_l ps)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) st_l)) (PreH9 : ((@Forall2 Int Int) (LT.lt (α := Int)) st_l ed_l)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ed_l)) ,
  ((( &( "kept" ) )) # Int |->_)
  ** (intArray.full st intervalsSize st1)
  ** (intArray.full ed intervalsSize ed1)
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "ed" ) )) # Ptr |-> (ed))
  ** ((( &( "intervalsSize" ) )) # Int |-> (intervalsSize))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def eraseOverlapIntervals_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (st_l : (List Int)) (ed_l : (List Int)) (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) (st1 : (List Int)) (ed1 : (List Int)) (ps1 : (List interval)) ,
forall (PreH1 : (intervalsSize ≠ (0 : Int))) (PreH2 : (PairIntervals st1 ed1 ps1)) (PreH3 : (IntervalPermutation ps ps1)) (PreH4 : (IntervalsEndSorted ps1)) (PreH5 : ((0 : Int) <= intervalsSize)) (PreH6 : (intervalsSize <= 1000)) (PreH7 : (PairIntervals st_l ed_l ps)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) st_l)) (PreH9 : ((@Forall2 Int Int) (LT.lt (α := Int)) st_l ed_l)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ed_l)) ,
  ((( &( "last_end" ) )) # Int |->_)
  ** ((( &( "kept" ) )) # Int |-> (1))
  ** (intArray.full st intervalsSize st1)
  ** (intArray.full ed intervalsSize ed1)
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "ed" ) )) # Ptr |-> (ed))
  ** ((( &( "intervalsSize" ) )) # Int |-> (intervalsSize))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def eraseOverlapIntervals_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (st_l : (List Int)) (ed_l : (List Int)) (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) (st1 : (List Int)) (ed1 : (List Int)) (ps1 : (List interval)) ,
forall (PreH1 : (intervalsSize ≠ (0 : Int))) (PreH2 : (PairIntervals st1 ed1 ps1)) (PreH3 : (IntervalPermutation ps ps1)) (PreH4 : (IntervalsEndSorted ps1)) (PreH5 : ((0 : Int) <= intervalsSize)) (PreH6 : (intervalsSize <= 1000)) (PreH7 : (PairIntervals st_l ed_l ps)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) st_l)) (PreH9 : ((@Forall2 Int Int) (LT.lt (α := Int)) st_l ed_l)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ed_l)) ,
  ((( &( "i" ) )) # Int |->_)
  ** (intArray.full ed intervalsSize ed1)
  ** ((( &( "last_end" ) )) # Int |-> ((Znth (0 : Int) ed1 (0 : Int))))
  ** ((( &( "kept" ) )) # Int |-> (1))
  ** (intArray.full st intervalsSize st1)
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "ed" ) )) # Ptr |-> (ed))
  ** ((( &( "intervalsSize" ) )) # Int |-> (intervalsSize))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def eraseOverlapIntervals_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) (sorted_st : (List Int)) (sorted_ed : (List Int)) (sorted_ps : (List interval)) (i : Int) (kept : Int) (last_end : Int) ,
forall (PreH1 : ((Znth i sorted_st (0 : Int)) >= last_end)) (PreH2 : (i < intervalsSize)) (PreH3 : (1 <= i)) (PreH4 : (i <= intervalsSize)) (PreH5 : (1 <= kept)) (PreH6 : (kept <= i)) (PreH7 : (PairIntervals sorted_st sorted_ed sorted_ps)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) sorted_st)) (PreH9 : ((@Forall2 Int Int) (LT.lt (α := Int)) sorted_st sorted_ed)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) sorted_ed)) (PreH11 : (IntervalPermutation ps sorted_ps)) (PreH12 : (IntervalsEndSorted sorted_ps)) (PreH13 : (GreedyPrefixState sorted_ps i kept last_end)) ,
  (intArray.full st intervalsSize sorted_st)
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "ed" ) )) # Ptr |-> (ed))
  ** ((( &( "intervalsSize" ) )) # Int |-> (intervalsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "kept" ) )) # Int |-> (kept))
  ** ((( &( "last_end" ) )) # Int |-> (last_end))
  ** (intArray.full ed intervalsSize sorted_ed)
|--
  “ ((kept + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (kept + 1)) ”

noncomputable def eraseOverlapIntervals_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) (sorted_st : (List Int)) (sorted_ed : (List Int)) (sorted_ps : (List interval)) (i : Int) (kept : Int) (last_end : Int) ,
forall (PreH1 : ((Znth i sorted_st (0 : Int)) >= last_end)) (PreH2 : (i < intervalsSize)) (PreH3 : (1 <= i)) (PreH4 : (i <= intervalsSize)) (PreH5 : (1 <= kept)) (PreH6 : (kept <= i)) (PreH7 : (PairIntervals sorted_st sorted_ed sorted_ps)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) sorted_st)) (PreH9 : ((@Forall2 Int Int) (LT.lt (α := Int)) sorted_st sorted_ed)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) sorted_ed)) (PreH11 : (IntervalPermutation ps sorted_ps)) (PreH12 : (IntervalsEndSorted sorted_ps)) (PreH13 : (GreedyPrefixState sorted_ps i kept last_end)) ,
  (intArray.full st intervalsSize sorted_st)
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "ed" ) )) # Ptr |-> (ed))
  ** ((( &( "intervalsSize" ) )) # Int |-> (intervalsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "kept" ) )) # Int |-> (kept))
  ** ((( &( "last_end" ) )) # Int |-> (last_end))
  ** (intArray.full ed intervalsSize sorted_ed)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def eraseOverlapIntervals_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) (sorted_st : (List Int)) (sorted_ed : (List Int)) (sorted_ps : (List interval)) (i : Int) (kept : Int) (last_end : Int) ,
forall (PreH1 : ((Znth i sorted_st (0 : Int)) >= last_end)) (PreH2 : (i < intervalsSize)) (PreH3 : (1 <= i)) (PreH4 : (i <= intervalsSize)) (PreH5 : (1 <= kept)) (PreH6 : (kept <= i)) (PreH7 : (PairIntervals sorted_st sorted_ed sorted_ps)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) sorted_st)) (PreH9 : ((@Forall2 Int Int) (LT.lt (α := Int)) sorted_st sorted_ed)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) sorted_ed)) (PreH11 : (IntervalPermutation ps sorted_ps)) (PreH12 : (IntervalsEndSorted sorted_ps)) (PreH13 : (GreedyPrefixState sorted_ps i kept last_end)) ,
  (intArray.full ed intervalsSize sorted_ed)
  ** (intArray.full st intervalsSize sorted_st)
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "ed" ) )) # Ptr |-> (ed))
  ** ((( &( "intervalsSize" ) )) # Int |-> (intervalsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "kept" ) )) # Int |-> ((kept + 1)))
  ** ((( &( "last_end" ) )) # Int |-> ((Znth i sorted_ed (0 : Int))))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def eraseOverlapIntervals_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) (sorted_st : (List Int)) (sorted_ed : (List Int)) (sorted_ps : (List interval)) (i : Int) (kept : Int) (last_end : Int) ,
forall (PreH1 : ((Znth i sorted_st (0 : Int)) >= last_end)) (PreH2 : (i < intervalsSize)) (PreH3 : (1 <= i)) (PreH4 : (i <= intervalsSize)) (PreH5 : (1 <= kept)) (PreH6 : (kept <= i)) (PreH7 : (PairIntervals sorted_st sorted_ed sorted_ps)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) sorted_st)) (PreH9 : ((@Forall2 Int Int) (LT.lt (α := Int)) sorted_st sorted_ed)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) sorted_ed)) (PreH11 : (IntervalPermutation ps sorted_ps)) (PreH12 : (IntervalsEndSorted sorted_ps)) (PreH13 : (GreedyPrefixState sorted_ps i kept last_end)) ,
  (intArray.full ed intervalsSize sorted_ed)
  ** (intArray.full st intervalsSize sorted_st)
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "ed" ) )) # Ptr |-> (ed))
  ** ((( &( "intervalsSize" ) )) # Int |-> (intervalsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "kept" ) )) # Int |-> ((kept + 1)))
  ** ((( &( "last_end" ) )) # Int |-> ((Znth i sorted_ed (0 : Int))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def eraseOverlapIntervals_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) (sorted_st : (List Int)) (sorted_ed : (List Int)) (sorted_ps : (List interval)) (i : Int) (kept : Int) (last_end : Int) ,
forall (PreH1 : ((Znth i sorted_st (0 : Int)) < last_end)) (PreH2 : (i < intervalsSize)) (PreH3 : (1 <= i)) (PreH4 : (i <= intervalsSize)) (PreH5 : (1 <= kept)) (PreH6 : (kept <= i)) (PreH7 : (PairIntervals sorted_st sorted_ed sorted_ps)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) sorted_st)) (PreH9 : ((@Forall2 Int Int) (LT.lt (α := Int)) sorted_st sorted_ed)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) sorted_ed)) (PreH11 : (IntervalPermutation ps sorted_ps)) (PreH12 : (IntervalsEndSorted sorted_ps)) (PreH13 : (GreedyPrefixState sorted_ps i kept last_end)) ,
  (intArray.full st intervalsSize sorted_st)
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "ed" ) )) # Ptr |-> (ed))
  ** ((( &( "intervalsSize" ) )) # Int |-> (intervalsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "kept" ) )) # Int |-> (kept))
  ** ((( &( "last_end" ) )) # Int |-> (last_end))
  ** (intArray.full ed intervalsSize sorted_ed)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def eraseOverlapIntervals_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) (sorted_st : (List Int)) (sorted_ed : (List Int)) (sorted_ps : (List interval)) (i : Int) (kept : Int) (last_end : Int) ,
forall (PreH1 : ((Znth i sorted_st (0 : Int)) < last_end)) (PreH2 : (i < intervalsSize)) (PreH3 : (1 <= i)) (PreH4 : (i <= intervalsSize)) (PreH5 : (1 <= kept)) (PreH6 : (kept <= i)) (PreH7 : (PairIntervals sorted_st sorted_ed sorted_ps)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) sorted_st)) (PreH9 : ((@Forall2 Int Int) (LT.lt (α := Int)) sorted_st sorted_ed)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) sorted_ed)) (PreH11 : (IntervalPermutation ps sorted_ps)) (PreH12 : (IntervalsEndSorted sorted_ps)) (PreH13 : (GreedyPrefixState sorted_ps i kept last_end)) ,
  (intArray.full st intervalsSize sorted_st)
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "ed" ) )) # Ptr |-> (ed))
  ** ((( &( "intervalsSize" ) )) # Int |-> (intervalsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "kept" ) )) # Int |-> (kept))
  ** ((( &( "last_end" ) )) # Int |-> (last_end))
  ** (intArray.full ed intervalsSize sorted_ed)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def eraseOverlapIntervals_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) (sorted_st : (List Int)) (sorted_ed : (List Int)) (sorted_ps : (List interval)) (i : Int) (kept : Int) (last_end : Int) ,
forall (PreH1 : (i >= intervalsSize)) (PreH2 : (1 <= i)) (PreH3 : (i <= intervalsSize)) (PreH4 : (1 <= kept)) (PreH5 : (kept <= i)) (PreH6 : (PairIntervals sorted_st sorted_ed sorted_ps)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) sorted_st)) (PreH8 : ((@Forall2 Int Int) (LT.lt (α := Int)) sorted_st sorted_ed)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) sorted_ed)) (PreH10 : (IntervalPermutation ps sorted_ps)) (PreH11 : (IntervalsEndSorted sorted_ps)) (PreH12 : (GreedyPrefixState sorted_ps i kept last_end)) ,
  ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "ed" ) )) # Ptr |-> (ed))
  ** ((( &( "intervalsSize" ) )) # Int |-> (intervalsSize))
  ** ((( &( "kept" ) )) # Int |-> (kept))
  ** ((( &( "last_end" ) )) # Int |-> (last_end))
  ** (intArray.full st intervalsSize sorted_st)
  ** (intArray.full ed intervalsSize sorted_ed)
|--
  “ ((intervalsSize - kept) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (intervalsSize - kept)) ”

noncomputable def eraseOverlapIntervals_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (st_l : (List Int)) (ed_l : (List Int)) (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) (st1 : (List Int)) (ed1 : (List Int)) (ps1 : (List interval)) ,
forall (PreH1 : (intervalsSize ≠ (0 : Int))) (PreH2 : (PairIntervals st1 ed1 ps1)) (PreH3 : (IntervalPermutation ps ps1)) (PreH4 : (IntervalsEndSorted ps1)) (PreH5 : ((0 : Int) <= intervalsSize)) (PreH6 : (intervalsSize <= 1000)) (PreH7 : (PairIntervals st_l ed_l ps)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) st_l)) (PreH9 : ((@Forall2 Int Int) (LT.lt (α := Int)) st_l ed_l)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ed_l)) ,
  (intArray.full ed intervalsSize ed1)
  ** (intArray.full st intervalsSize st1)
|--
  EX sorted_st : (List Int), EX sorted_ed : (List Int), EX sorted_ps : (List interval),
  “ (1 <= 1) ” &&
  “ (1 <= intervalsSize) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= 1) ” &&
  “ (PairIntervals sorted_st sorted_ed sorted_ps) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) sorted_st) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) sorted_st sorted_ed) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) sorted_ed) ” &&
  “ (IntervalPermutation ps sorted_ps) ” &&
  “ (IntervalsEndSorted sorted_ps) ” &&
  “ (GreedyPrefixState sorted_ps 1 1 (Znth (0 : Int) ed1 (0 : Int))) ”
  &&  (intArray.full st intervalsSize sorted_st)
  ** (intArray.full ed intervalsSize sorted_ed)
) ∨
(
forall (st_l : (List Int)) (ed_l : (List Int)) (ps : (List interval)) (intervalsSize : Int) (st1 : (List Int)) (ed1 : (List Int)) (ps1 : (List interval)) ,
forall (PreH1 : (intervalsSize ≠ (0 : Int))) (PreH2 : (PairIntervals st1 ed1 ps1)) (PreH3 : (IntervalPermutation ps ps1)) (PreH4 : (IntervalsEndSorted ps1)) (PreH5 : ((0 : Int) <= intervalsSize)) (PreH6 : (intervalsSize <= 1000)) (PreH7 : (PairIntervals st_l ed_l ps)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) st_l)) (PreH9 : ((@Forall2 Int Int) (LT.lt (α := Int)) st_l ed_l)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ed_l)) ,
  TT && emp 
|--
  EX sorted_ps : (List interval),
  “ (1 <= 1) ” &&
  “ (1 <= intervalsSize) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= 1) ” &&
  “ (PairIntervals st1 ed1 sorted_ps) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) st1) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) st1 ed1) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ed1) ” &&
  “ (IntervalPermutation ps sorted_ps) ” &&
  “ (IntervalsEndSorted sorted_ps) ” &&
  “ (GreedyPrefixState sorted_ps 1 1 (Znth (0 : Int) ed1 (0 : Int))) ”
  &&  emp
)

noncomputable def eraseOverlapIntervals_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) (sorted_st : (List Int)) (sorted_ed : (List Int)) (sorted_ps : (List interval)) (i : Int) (kept : Int) (last_end : Int) ,
forall (PreH1 : ((Znth i sorted_st (0 : Int)) >= last_end)) (PreH2 : (i < intervalsSize)) (PreH3 : (1 <= i)) (PreH4 : (i <= intervalsSize)) (PreH5 : (1 <= kept)) (PreH6 : (kept <= i)) (PreH7 : (PairIntervals sorted_st sorted_ed sorted_ps)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) sorted_st)) (PreH9 : ((@Forall2 Int Int) (LT.lt (α := Int)) sorted_st sorted_ed)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) sorted_ed)) (PreH11 : (IntervalPermutation ps sorted_ps)) (PreH12 : (IntervalsEndSorted sorted_ps)) (PreH13 : (GreedyPrefixState sorted_ps i kept last_end)) ,
  (intArray.full ed intervalsSize sorted_ed)
  ** (intArray.full st intervalsSize sorted_st)
|--
  EX sorted_st_2 : (List Int), EX sorted_ed_2 : (List Int), EX sorted_ps_2 : (List interval),
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= intervalsSize) ” &&
  “ (1 <= (kept + 1)) ” &&
  “ ((kept + 1) <= (i + 1)) ” &&
  “ (PairIntervals sorted_st_2 sorted_ed_2 sorted_ps_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) sorted_st_2) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) sorted_st_2 sorted_ed_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) sorted_ed_2) ” &&
  “ (IntervalPermutation ps sorted_ps_2) ” &&
  “ (IntervalsEndSorted sorted_ps_2) ” &&
  “ (GreedyPrefixState sorted_ps_2 (i + 1) (kept + 1) (Znth i sorted_ed (0 : Int))) ”
  &&  (intArray.full st intervalsSize sorted_st_2)
  ** (intArray.full ed intervalsSize sorted_ed_2)
) ∨
(
forall (ps : (List interval)) (intervalsSize : Int) (sorted_st : (List Int)) (sorted_ed : (List Int)) (sorted_ps : (List interval)) (i : Int) (kept : Int) (last_end : Int) ,
forall (PreH1 : ((Znth i sorted_st (0 : Int)) >= last_end)) (PreH2 : (i < intervalsSize)) (PreH3 : (1 <= i)) (PreH4 : (i <= intervalsSize)) (PreH5 : (1 <= kept)) (PreH6 : (kept <= i)) (PreH7 : (PairIntervals sorted_st sorted_ed sorted_ps)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) sorted_st)) (PreH9 : ((@Forall2 Int Int) (LT.lt (α := Int)) sorted_st sorted_ed)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) sorted_ed)) (PreH11 : (IntervalPermutation ps sorted_ps)) (PreH12 : (IntervalsEndSorted sorted_ps)) (PreH13 : (GreedyPrefixState sorted_ps i kept last_end)) ,
  TT && emp 
|--
  EX sorted_ps_2 : (List interval),
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= intervalsSize) ” &&
  “ (1 <= (kept + 1)) ” &&
  “ ((kept + 1) <= (i + 1)) ” &&
  “ (PairIntervals sorted_st sorted_ed sorted_ps_2) ” &&
  “ (IntervalPermutation ps sorted_ps_2) ” &&
  “ (IntervalsEndSorted sorted_ps_2) ” &&
  “ (GreedyPrefixState sorted_ps_2 (i + 1) (kept + 1) (Znth i sorted_ed (0 : Int))) ”
  &&  emp
)

noncomputable def eraseOverlapIntervals_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) (sorted_st : (List Int)) (sorted_ed : (List Int)) (sorted_ps : (List interval)) (i : Int) (kept : Int) (last_end : Int) ,
forall (PreH1 : ((Znth i sorted_st (0 : Int)) < last_end)) (PreH2 : (i < intervalsSize)) (PreH3 : (1 <= i)) (PreH4 : (i <= intervalsSize)) (PreH5 : (1 <= kept)) (PreH6 : (kept <= i)) (PreH7 : (PairIntervals sorted_st sorted_ed sorted_ps)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) sorted_st)) (PreH9 : ((@Forall2 Int Int) (LT.lt (α := Int)) sorted_st sorted_ed)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) sorted_ed)) (PreH11 : (IntervalPermutation ps sorted_ps)) (PreH12 : (IntervalsEndSorted sorted_ps)) (PreH13 : (GreedyPrefixState sorted_ps i kept last_end)) ,
  (intArray.full st intervalsSize sorted_st)
  ** (intArray.full ed intervalsSize sorted_ed)
|--
  EX sorted_st_2 : (List Int), EX sorted_ed_2 : (List Int), EX sorted_ps_2 : (List interval),
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= intervalsSize) ” &&
  “ (1 <= kept) ” &&
  “ (kept <= (i + 1)) ” &&
  “ (PairIntervals sorted_st_2 sorted_ed_2 sorted_ps_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) sorted_st_2) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) sorted_st_2 sorted_ed_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) sorted_ed_2) ” &&
  “ (IntervalPermutation ps sorted_ps_2) ” &&
  “ (IntervalsEndSorted sorted_ps_2) ” &&
  “ (GreedyPrefixState sorted_ps_2 (i + 1) kept last_end) ”
  &&  (intArray.full st intervalsSize sorted_st_2)
  ** (intArray.full ed intervalsSize sorted_ed_2)
) ∨
(
forall (ps : (List interval)) (intervalsSize : Int) (sorted_st : (List Int)) (sorted_ed : (List Int)) (sorted_ps : (List interval)) (i : Int) (kept : Int) (last_end : Int) ,
forall (PreH1 : ((Znth i sorted_st (0 : Int)) < last_end)) (PreH2 : (i < intervalsSize)) (PreH3 : (1 <= i)) (PreH4 : (i <= intervalsSize)) (PreH5 : (1 <= kept)) (PreH6 : (kept <= i)) (PreH7 : (PairIntervals sorted_st sorted_ed sorted_ps)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) sorted_st)) (PreH9 : ((@Forall2 Int Int) (LT.lt (α := Int)) sorted_st sorted_ed)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) sorted_ed)) (PreH11 : (IntervalPermutation ps sorted_ps)) (PreH12 : (IntervalsEndSorted sorted_ps)) (PreH13 : (GreedyPrefixState sorted_ps i kept last_end)) ,
  TT && emp 
|--
  EX sorted_ps_2 : (List interval),
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= intervalsSize) ” &&
  “ (kept <= (i + 1)) ” &&
  “ (PairIntervals sorted_st sorted_ed sorted_ps_2) ” &&
  “ (IntervalPermutation ps sorted_ps_2) ” &&
  “ (IntervalsEndSorted sorted_ps_2) ” &&
  “ (GreedyPrefixState sorted_ps_2 (i + 1) kept last_end) ”
  &&  emp
)

noncomputable def eraseOverlapIntervals_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) (sorted_st : (List Int)) (sorted_ed : (List Int)) (sorted_ps : (List interval)) (i : Int) (kept : Int) (last_end : Int) ,
forall (PreH1 : (i >= intervalsSize)) (PreH2 : (1 <= i)) (PreH3 : (i <= intervalsSize)) (PreH4 : (1 <= kept)) (PreH5 : (kept <= i)) (PreH6 : (PairIntervals sorted_st sorted_ed sorted_ps)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) sorted_st)) (PreH8 : ((@Forall2 Int Int) (LT.lt (α := Int)) sorted_st sorted_ed)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) sorted_ed)) (PreH10 : (IntervalPermutation ps sorted_ps)) (PreH11 : (IntervalsEndSorted sorted_ps)) (PreH12 : (GreedyPrefixState sorted_ps i kept last_end)) ,
  (intArray.full st intervalsSize sorted_st)
  ** (intArray.full ed intervalsSize sorted_ed)
|--
  EX st1 : (List Int), EX ed1 : (List Int),
  “ (MinimumRemovals ps (intervalsSize - kept)) ”
  &&  (intArray.full st intervalsSize st1)
  ** (intArray.full ed intervalsSize ed1)
) ∨
(
forall (ps : (List interval)) (intervalsSize : Int) (sorted_st : (List Int)) (sorted_ed : (List Int)) (sorted_ps : (List interval)) (i : Int) (kept : Int) (last_end : Int) ,
forall (PreH1 : (i >= intervalsSize)) (PreH2 : (1 <= i)) (PreH3 : (i <= intervalsSize)) (PreH4 : (1 <= kept)) (PreH5 : (kept <= i)) (PreH6 : (PairIntervals sorted_st sorted_ed sorted_ps)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) sorted_st)) (PreH8 : ((@Forall2 Int Int) (LT.lt (α := Int)) sorted_st sorted_ed)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) sorted_ed)) (PreH10 : (IntervalPermutation ps sorted_ps)) (PreH11 : (IntervalsEndSorted sorted_ps)) (PreH12 : (GreedyPrefixState sorted_ps i kept last_end)) ,
  TT && emp 
|--
  “ (MinimumRemovals ps (intervalsSize - kept)) ”
  &&  emp
)

noncomputable def eraseOverlapIntervals_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ps : (List interval)) (intervalsSize : Int) (sorted_st : (List Int)) (sorted_ed : (List Int)) (sorted_ps : (List interval)) (i : Int) (kept : Int) (last_end : Int) ,
forall (PreH1 : (i >= intervalsSize)) (PreH2 : (1 <= i)) (PreH3 : (i <= intervalsSize)) (PreH4 : (1 <= kept)) (PreH5 : (kept <= i)) (PreH6 : (PairIntervals sorted_st sorted_ed sorted_ps)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) sorted_st)) (PreH8 : ((@Forall2 Int Int) (LT.lt (α := Int)) sorted_st sorted_ed)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) sorted_ed)) (PreH10 : (IntervalPermutation ps sorted_ps)) (PreH11 : (IntervalsEndSorted sorted_ps)) (PreH12 : (GreedyPrefixState sorted_ps i kept last_end)) ,
  (MinimumRemovals ps (intervalsSize - kept))

noncomputable def eraseOverlapIntervals_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (st_l : (List Int)) (ed_l : (List Int)) (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) (st1 : (List Int)) (ed1 : (List Int)) (ps1 : (List interval)) ,
forall (PreH1 : (intervalsSize = (0 : Int))) (PreH2 : (PairIntervals st1 ed1 ps1)) (PreH3 : (IntervalPermutation ps ps1)) (PreH4 : (IntervalsEndSorted ps1)) (PreH5 : ((0 : Int) <= intervalsSize)) (PreH6 : (intervalsSize <= 1000)) (PreH7 : (PairIntervals st_l ed_l ps)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) st_l)) (PreH9 : ((@Forall2 Int Int) (LT.lt (α := Int)) st_l ed_l)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ed_l)) ,
  (intArray.full st intervalsSize st1)
  ** (intArray.full ed intervalsSize ed1)
|--
  EX st1_2 : (List Int), EX ed1_2 : (List Int),
  “ (MinimumRemovals ps (0 : Int)) ”
  &&  (intArray.full st intervalsSize st1_2)
  ** (intArray.full ed intervalsSize ed1_2)
) ∨
(
forall (st_l : (List Int)) (ed_l : (List Int)) (ps : (List interval)) (intervalsSize : Int) (st1 : (List Int)) (ed1 : (List Int)) (ps1 : (List interval)) ,
forall (PreH1 : (intervalsSize = (0 : Int))) (PreH2 : (PairIntervals st1 ed1 ps1)) (PreH3 : (IntervalPermutation ps ps1)) (PreH4 : (IntervalsEndSorted ps1)) (PreH5 : ((0 : Int) <= intervalsSize)) (PreH6 : (intervalsSize <= 1000)) (PreH7 : (PairIntervals st_l ed_l ps)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) st_l)) (PreH9 : ((@Forall2 Int Int) (LT.lt (α := Int)) st_l ed_l)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ed_l)) ,
  TT && emp 
|--
  “ (MinimumRemovals ps (0 : Int)) ”
  &&  emp
)

noncomputable def eraseOverlapIntervals_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (st_l : (List Int)) (ed_l : (List Int)) (ps : (List interval)) (intervalsSize : Int) (st1 : (List Int)) (ed1 : (List Int)) (ps1 : (List interval)) ,
forall (PreH1 : (intervalsSize = (0 : Int))) (PreH2 : (PairIntervals st1 ed1 ps1)) (PreH3 : (IntervalPermutation ps ps1)) (PreH4 : (IntervalsEndSorted ps1)) (PreH5 : ((0 : Int) <= intervalsSize)) (PreH6 : (intervalsSize <= 1000)) (PreH7 : (PairIntervals st_l ed_l ps)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) st_l)) (PreH9 : ((@Forall2 Int Int) (LT.lt (α := Int)) st_l ed_l)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ed_l)) ,
  (MinimumRemovals ps (0 : Int))

noncomputable def eraseOverlapIntervals_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (st_l : (List Int)) (ed_l : (List Int)) (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) ,
forall (PreH1 : ((0 : Int) <= intervalsSize)) (PreH2 : (intervalsSize <= 1000)) (PreH3 : (PairIntervals st_l ed_l ps)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) st_l)) (PreH5 : ((@Forall2 Int Int) (LT.lt (α := Int)) st_l ed_l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ed_l)) ,
  (intArray.full st intervalsSize st_l)
  ** (intArray.full ed intervalsSize ed_l)
|--
  “ ((0 : Int) <= intervalsSize) ” &&
  “ (PairIntervals st_l ed_l ps) ” &&
  “ ((0 : Int) <= intervalsSize) ” &&
  “ (intervalsSize <= 1000) ” &&
  “ (PairIntervals st_l ed_l ps) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) st_l) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) st_l ed_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ed_l) ”
  &&  (intArray.full st intervalsSize st_l)
  ** (intArray.full ed intervalsSize ed_l)

noncomputable def eraseOverlapIntervals_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (st_l : (List Int)) (ed_l : (List Int)) (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) (st1 : (List Int)) (ed1 : (List Int)) (ps1 : (List interval)) ,
forall (PreH1 : (intervalsSize ≠ (0 : Int))) (PreH2 : (PairIntervals st1 ed1 ps1)) (PreH3 : (IntervalPermutation ps ps1)) (PreH4 : (IntervalsEndSorted ps1)) (PreH5 : ((0 : Int) <= intervalsSize)) (PreH6 : (intervalsSize <= 1000)) (PreH7 : (PairIntervals st_l ed_l ps)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) st_l)) (PreH9 : ((@Forall2 Int Int) (LT.lt (α := Int)) st_l ed_l)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ed_l)) ,
  (intArray.full st intervalsSize st1)
  ** (intArray.full ed intervalsSize ed1)
|--
  “ (intervalsSize ≠ (0 : Int)) ” &&
  “ (PairIntervals st1 ed1 ps1) ” &&
  “ (IntervalPermutation ps ps1) ” &&
  “ (IntervalsEndSorted ps1) ” &&
  “ ((0 : Int) <= intervalsSize) ” &&
  “ (intervalsSize <= 1000) ” &&
  “ (PairIntervals st_l ed_l ps) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) st_l) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) st_l ed_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ed_l) ”
  &&  (((ed + ((0 : Int) * sizeof(INT)))) # Int |-> ((Znth (0 : Int) ed1 (0 : Int))))
  ** (intArray.missing_i ed (0 : Int) (0 : Int) intervalsSize ed1)
  ** (intArray.full st intervalsSize st1)

noncomputable def eraseOverlapIntervals_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) (sorted_st : (List Int)) (sorted_ed : (List Int)) (sorted_ps : (List interval)) (i : Int) (kept : Int) (last_end : Int) ,
forall (PreH1 : (i < intervalsSize)) (PreH2 : (1 <= i)) (PreH3 : (i <= intervalsSize)) (PreH4 : (1 <= kept)) (PreH5 : (kept <= i)) (PreH6 : (PairIntervals sorted_st sorted_ed sorted_ps)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) sorted_st)) (PreH8 : ((@Forall2 Int Int) (LT.lt (α := Int)) sorted_st sorted_ed)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) sorted_ed)) (PreH10 : (IntervalPermutation ps sorted_ps)) (PreH11 : (IntervalsEndSorted sorted_ps)) (PreH12 : (GreedyPrefixState sorted_ps i kept last_end)) ,
  (intArray.full st intervalsSize sorted_st)
  ** (intArray.full ed intervalsSize sorted_ed)
|--
  “ (i < intervalsSize) ” &&
  “ (1 <= i) ” &&
  “ (i <= intervalsSize) ” &&
  “ (1 <= kept) ” &&
  “ (kept <= i) ” &&
  “ (PairIntervals sorted_st sorted_ed sorted_ps) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) sorted_st) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) sorted_st sorted_ed) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) sorted_ed) ” &&
  “ (IntervalPermutation ps sorted_ps) ” &&
  “ (IntervalsEndSorted sorted_ps) ” &&
  “ (GreedyPrefixState sorted_ps i kept last_end) ”
  &&  (((st + (i * sizeof(INT)))) # Int |-> ((Znth i sorted_st (0 : Int))))
  ** (intArray.missing_i st i (0 : Int) intervalsSize sorted_st)
  ** (intArray.full ed intervalsSize sorted_ed)

noncomputable def eraseOverlapIntervals_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ps : (List interval)) (st : Int) (ed : Int) (intervalsSize : Int) (sorted_st : (List Int)) (sorted_ed : (List Int)) (sorted_ps : (List interval)) (i : Int) (kept : Int) (last_end : Int) ,
forall (PreH1 : ((Znth i sorted_st (0 : Int)) >= last_end)) (PreH2 : (i < intervalsSize)) (PreH3 : (1 <= i)) (PreH4 : (i <= intervalsSize)) (PreH5 : (1 <= kept)) (PreH6 : (kept <= i)) (PreH7 : (PairIntervals sorted_st sorted_ed sorted_ps)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) sorted_st)) (PreH9 : ((@Forall2 Int Int) (LT.lt (α := Int)) sorted_st sorted_ed)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) sorted_ed)) (PreH11 : (IntervalPermutation ps sorted_ps)) (PreH12 : (IntervalsEndSorted sorted_ps)) (PreH13 : (GreedyPrefixState sorted_ps i kept last_end)) ,
  (intArray.full st intervalsSize sorted_st)
  ** (intArray.full ed intervalsSize sorted_ed)
|--
  “ ((Znth i sorted_st (0 : Int)) >= last_end) ” &&
  “ (i < intervalsSize) ” &&
  “ (1 <= i) ” &&
  “ (i <= intervalsSize) ” &&
  “ (1 <= kept) ” &&
  “ (kept <= i) ” &&
  “ (PairIntervals sorted_st sorted_ed sorted_ps) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) sorted_st) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) sorted_st sorted_ed) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) sorted_ed) ” &&
  “ (IntervalPermutation ps sorted_ps) ” &&
  “ (IntervalsEndSorted sorted_ps) ” &&
  “ (GreedyPrefixState sorted_ps i kept last_end) ”
  &&  (((ed + (i * sizeof(INT)))) # Int |-> ((Znth i sorted_ed (0 : Int))))
  ** (intArray.missing_i ed i (0 : Int) intervalsSize sorted_ed)
  ** (intArray.full st intervalsSize sorted_st)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_swap_intervals_partial_solve_wit_1 : swap_intervals_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_swap_intervals_partial_solve_wit_2 : swap_intervals_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_swap_intervals_partial_solve_wit_3 : swap_intervals_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_swap_intervals_partial_solve_wit_4 : swap_intervals_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_swap_intervals_partial_solve_wit_5 : swap_intervals_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_swap_intervals_partial_solve_wit_6 : swap_intervals_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_swap_intervals_partial_solve_wit_7 : swap_intervals_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_swap_intervals_partial_solve_wit_8 : swap_intervals_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_partition_intervals_safety_wit_1 : partition_intervals_safety_wit_1 (programVariables := programVariables)
  proof_of_partition_intervals_safety_wit_2 : partition_intervals_safety_wit_2 (programVariables := programVariables)
  proof_of_partition_intervals_safety_wit_3 : partition_intervals_safety_wit_3 (programVariables := programVariables)
  proof_of_partition_intervals_safety_wit_4 : partition_intervals_safety_wit_4 (programVariables := programVariables)
  proof_of_partition_intervals_safety_wit_5 : partition_intervals_safety_wit_5 (programVariables := programVariables)
  proof_of_partition_intervals_safety_wit_6 : partition_intervals_safety_wit_6 (programVariables := programVariables)
  proof_of_partition_intervals_safety_wit_7 : partition_intervals_safety_wit_7 (programVariables := programVariables)
  proof_of_partition_intervals_safety_wit_8 : partition_intervals_safety_wit_8 (programVariables := programVariables)
  proof_of_partition_intervals_safety_wit_9 : partition_intervals_safety_wit_9 (programVariables := programVariables)
  proof_of_partition_intervals_safety_wit_10 : partition_intervals_safety_wit_10 (programVariables := programVariables)
  proof_of_partition_intervals_safety_wit_11 : partition_intervals_safety_wit_11 (programVariables := programVariables)
  proof_of_partition_intervals_safety_wit_12 : partition_intervals_safety_wit_12 (programVariables := programVariables)
  proof_of_partition_intervals_partial_solve_wit_1 : partition_intervals_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_partition_intervals_partial_solve_wit_2 : partition_intervals_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_partition_intervals_partial_solve_wit_3 : partition_intervals_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_partition_intervals_partial_solve_wit_4 : partition_intervals_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_quicksort_intervals_range_safety_wit_1 : quicksort_intervals_range_safety_wit_1 (programVariables := programVariables)
  proof_of_quicksort_intervals_range_safety_wit_2 : quicksort_intervals_range_safety_wit_2 (programVariables := programVariables)
  proof_of_quicksort_intervals_range_safety_wit_3 : quicksort_intervals_range_safety_wit_3 (programVariables := programVariables)
  proof_of_quicksort_intervals_range_safety_wit_4 : quicksort_intervals_range_safety_wit_4 (programVariables := programVariables)
  proof_of_quicksort_intervals_range_partial_solve_wit_1 : quicksort_intervals_range_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_quicksort_intervals_range_partial_solve_wit_2 : quicksort_intervals_range_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_quicksort_intervals_range_partial_solve_wit_3 : quicksort_intervals_range_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_quicksort_intervals_safety_wit_1 : quicksort_intervals_safety_wit_1 (programVariables := programVariables)
  proof_of_quicksort_intervals_safety_wit_2 : quicksort_intervals_safety_wit_2 (programVariables := programVariables)
  proof_of_quicksort_intervals_safety_wit_3 : quicksort_intervals_safety_wit_3 (programVariables := programVariables)
  proof_of_quicksort_intervals_partial_solve_wit_1 : quicksort_intervals_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_eraseOverlapIntervals_safety_wit_1 : eraseOverlapIntervals_safety_wit_1 (programVariables := programVariables)
  proof_of_eraseOverlapIntervals_safety_wit_2 : eraseOverlapIntervals_safety_wit_2 (programVariables := programVariables)
  proof_of_eraseOverlapIntervals_safety_wit_3 : eraseOverlapIntervals_safety_wit_3 (programVariables := programVariables)
  proof_of_eraseOverlapIntervals_safety_wit_4 : eraseOverlapIntervals_safety_wit_4 (programVariables := programVariables)
  proof_of_eraseOverlapIntervals_safety_wit_5 : eraseOverlapIntervals_safety_wit_5 (programVariables := programVariables)
  proof_of_eraseOverlapIntervals_safety_wit_6 : eraseOverlapIntervals_safety_wit_6 (programVariables := programVariables)
  proof_of_eraseOverlapIntervals_safety_wit_7 : eraseOverlapIntervals_safety_wit_7 (programVariables := programVariables)
  proof_of_eraseOverlapIntervals_safety_wit_8 : eraseOverlapIntervals_safety_wit_8 (programVariables := programVariables)
  proof_of_eraseOverlapIntervals_safety_wit_9 : eraseOverlapIntervals_safety_wit_9 (programVariables := programVariables)
  proof_of_eraseOverlapIntervals_safety_wit_10 : eraseOverlapIntervals_safety_wit_10 (programVariables := programVariables)
  proof_of_eraseOverlapIntervals_safety_wit_11 : eraseOverlapIntervals_safety_wit_11 (programVariables := programVariables)
  proof_of_eraseOverlapIntervals_safety_wit_12 : eraseOverlapIntervals_safety_wit_12 (programVariables := programVariables)
  proof_of_eraseOverlapIntervals_partial_solve_wit_1 : eraseOverlapIntervals_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_eraseOverlapIntervals_partial_solve_wit_2 : eraseOverlapIntervals_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_eraseOverlapIntervals_partial_solve_wit_3 : eraseOverlapIntervals_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_eraseOverlapIntervals_partial_solve_wit_4 : eraseOverlapIntervals_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_swap_intervals_return_wit_1 : swap_intervals_return_wit_1 (programVariables := programVariables)
  proof_of_partition_intervals_entail_wit_1 : partition_intervals_entail_wit_1 (programVariables := programVariables)
  proof_of_partition_intervals_entail_wit_2_1 : partition_intervals_entail_wit_2_1 (programVariables := programVariables)
  proof_of_partition_intervals_entail_wit_2_2 : partition_intervals_entail_wit_2_2 (programVariables := programVariables)
  proof_of_partition_intervals_return_wit_1 : partition_intervals_return_wit_1 (programVariables := programVariables)
  proof_of_quicksort_intervals_range_entail_wit_1_1 : quicksort_intervals_range_entail_wit_1_1 (programVariables := programVariables)
  proof_of_quicksort_intervals_range_entail_wit_1_2 : quicksort_intervals_range_entail_wit_1_2 (programVariables := programVariables)
  proof_of_quicksort_intervals_range_return_wit_1 : quicksort_intervals_range_return_wit_1 (programVariables := programVariables)
  proof_of_quicksort_intervals_range_return_wit_2 : quicksort_intervals_range_return_wit_2 (programVariables := programVariables)
  proof_of_quicksort_intervals_range_return_wit_3 : quicksort_intervals_range_return_wit_3 (programVariables := programVariables)
  proof_of_quicksort_intervals_range_partial_solve_wit_2_pure : quicksort_intervals_range_partial_solve_wit_2_pure (programVariables := programVariables)
  proof_of_quicksort_intervals_return_wit_1 : quicksort_intervals_return_wit_1 (programVariables := programVariables)
  proof_of_eraseOverlapIntervals_entail_wit_1 : eraseOverlapIntervals_entail_wit_1 (programVariables := programVariables)
  proof_of_eraseOverlapIntervals_entail_wit_2_1 : eraseOverlapIntervals_entail_wit_2_1 (programVariables := programVariables)
  proof_of_eraseOverlapIntervals_entail_wit_2_2 : eraseOverlapIntervals_entail_wit_2_2 (programVariables := programVariables)
  proof_of_eraseOverlapIntervals_return_wit_1 : eraseOverlapIntervals_return_wit_1 (programVariables := programVariables)
  proof_of_eraseOverlapIntervals_return_wit_2 : eraseOverlapIntervals_return_wit_2 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_goal
