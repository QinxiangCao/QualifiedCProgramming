import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P004_1890A_doremys_paint_3_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def solver_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (input)))) (PreH2 : (2 <= ((@Zlength Int) (input)))) (PreH3 : (((@Zlength Int) (input)) <= 100)) (PreH4 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (input)))) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) ,
  ((( &( "cy" ) )) # Int |->_)
  ** ((( &( "cx" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "y" ) )) # Int |-> ((-1)))
  ** (intArray.full a n input)
  ** ((( &( "x" ) )) # Int |-> ((Znth (0 : Int) input (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.undef_seg a n 100)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (input)))) (PreH2 : (2 <= ((@Zlength Int) (input)))) (PreH3 : (((@Zlength Int) (input)) <= 100)) (PreH4 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (input)))) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) ,
  ((( &( "cx" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> ((-1)))
  ** (intArray.full a n input)
  ** ((( &( "x" ) )) # Int |-> ((Znth (0 : Int) input (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.undef_seg a n 100)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (input)))) (PreH2 : (2 <= ((@Zlength Int) (input)))) (PreH3 : (((@Zlength Int) (input)) <= 100)) (PreH4 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (input)))) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) ,
  ((( &( "y" ) )) # Int |->_)
  ** (intArray.full a n input)
  ** ((( &( "x" ) )) # Int |-> ((Znth (0 : Int) input (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.undef_seg a n 100)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (input)))) (PreH2 : (2 <= ((@Zlength Int) (input)))) (PreH3 : (((@Zlength Int) (input)) <= 100)) (PreH4 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (input)))) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) ,
  ((( &( "y" ) )) # Int |->_)
  ** (intArray.full a n input)
  ** ((( &( "x" ) )) # Int |-> ((Znth (0 : Int) input (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.undef_seg a n 100)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (input)))) (PreH2 : (2 <= ((@Zlength Int) (input)))) (PreH3 : (((@Zlength Int) (input)) <= 100)) (PreH4 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (input)))) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) ,
  ((( &( "x" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full a n input)
  ** (intArray.undef_seg a n 100)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (input)))) (PreH2 : (2 <= ((@Zlength Int) (input)))) (PreH3 : (((@Zlength Int) (input)) <= 100)) (PreH4 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (input)))) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "cy" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "cx" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "y" ) )) # Int |-> ((-1)))
  ** (intArray.full a n input)
  ** ((( &( "x" ) )) # Int |-> ((Znth (0 : Int) input (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.undef_seg a n 100)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) = x)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH9 : (PaintScanState input i x y cx cy)) ,
  (intArray.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cy" ) )) # Int |-> (cy))
  ** ((( &( "cx" ) )) # Int |-> (cx))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.undef_seg a n 100)
|--
  “ ((cx + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (cx + 1)) ”
) ∨
(
forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) = x)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH9 : (PaintScanState input i x y cx cy)) ,
  (intArray.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cy" ) )) # Int |-> (cy))
  ** ((( &( "cx" ) )) # Int |-> (cx))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.undef_seg a n 100)
|--
  “ ((cx + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (cx + 1)) ”
)

noncomputable def solver_safety_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) = x)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH9 : (PaintScanState input i x y cx cy)) ,
  (intArray.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cy" ) )) # Int |-> (cy))
  ** ((( &( "cx" ) )) # Int |-> (cx))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.undef_seg a n 100)
|--
  “ ((cx + 1) <= INT_MAX) ”

noncomputable def solver_safety_wit_7_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) = x)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH9 : (PaintScanState input i x y cx cy)) ,
  (intArray.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cy" ) )) # Int |-> (cy))
  ** ((( &( "cx" ) )) # Int |-> (cx))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.undef_seg a n 100)
|--
  “ ((INT_MIN) <= (cx + 1)) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) = x)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH9 : (PaintScanState input i x y cx cy)) ,
  (intArray.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cy" ) )) # Int |-> (cy))
  ** ((( &( "cx" ) )) # Int |-> (cx))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.undef_seg a n 100)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) ≠ x)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH9 : (PaintScanState input i x y cx cy)) ,
  (intArray.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cy" ) )) # Int |-> (cy))
  ** ((( &( "cx" ) )) # Int |-> (cx))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.undef_seg a n 100)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) ≠ x)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH9 : (PaintScanState input i x y cx cy)) ,
  (intArray.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cy" ) )) # Int |-> (cy))
  ** ((( &( "cx" ) )) # Int |-> (cx))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.undef_seg a n 100)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : (y = (-1))) (PreH2 : ((Znth i input (0 : Int)) ≠ x)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (input)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH10 : (PaintScanState input i x y cx cy)) ,
  (intArray.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cy" ) )) # Int |-> (cy))
  ** ((( &( "cx" ) )) # Int |-> (cx))
  ** ((( &( "y" ) )) # Int |-> ((Znth i input (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.undef_seg a n 100)
|--
  “ ((cy + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (cy + 1)) ”
) ∨
(
forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : (y = (-1))) (PreH2 : ((Znth i input (0 : Int)) ≠ x)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (input)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH10 : (PaintScanState input i x y cx cy)) ,
  (intArray.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cy" ) )) # Int |-> (cy))
  ** ((( &( "cx" ) )) # Int |-> (cx))
  ** ((( &( "y" ) )) # Int |-> ((Znth i input (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.undef_seg a n 100)
|--
  “ ((cy + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (cy + 1)) ”
)

noncomputable def solver_safety_wit_11_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : (y = (-1))) (PreH2 : ((Znth i input (0 : Int)) ≠ x)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (input)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH10 : (PaintScanState input i x y cx cy)) ,
  (intArray.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cy" ) )) # Int |-> (cy))
  ** ((( &( "cx" ) )) # Int |-> (cx))
  ** ((( &( "y" ) )) # Int |-> ((Znth i input (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.undef_seg a n 100)
|--
  “ ((cy + 1) <= INT_MAX) ”

noncomputable def solver_safety_wit_11_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : (y = (-1))) (PreH2 : ((Znth i input (0 : Int)) ≠ x)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (input)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH10 : (PaintScanState input i x y cx cy)) ,
  (intArray.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cy" ) )) # Int |-> (cy))
  ** ((( &( "cx" ) )) # Int |-> (cx))
  ** ((( &( "y" ) )) # Int |-> ((Znth i input (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.undef_seg a n 100)
|--
  “ ((INT_MIN) <= (cy + 1)) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : (y = (-1))) (PreH2 : ((Znth i input (0 : Int)) ≠ x)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (input)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH10 : (PaintScanState input i x y cx cy)) ,
  (intArray.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cy" ) )) # Int |-> (cy))
  ** ((( &( "cx" ) )) # Int |-> (cx))
  ** ((( &( "y" ) )) # Int |-> ((Znth i input (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.undef_seg a n 100)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) = y)) (PreH2 : (y ≠ (-1))) (PreH3 : ((Znth i input (0 : Int)) ≠ x)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (input)))) (PreH6 : (2 <= n)) (PreH7 : (n <= 100)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH11 : (PaintScanState input i x y cx cy)) ,
  (intArray.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cy" ) )) # Int |-> (cy))
  ** ((( &( "cx" ) )) # Int |-> (cx))
  ** ((( &( "y" ) )) # Int |-> ((Znth i input (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.undef_seg a n 100)
|--
  “ ((cy + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (cy + 1)) ”
) ∨
(
forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) = y)) (PreH2 : (y ≠ (-1))) (PreH3 : ((Znth i input (0 : Int)) ≠ x)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (input)))) (PreH6 : (2 <= n)) (PreH7 : (n <= 100)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH11 : (PaintScanState input i x y cx cy)) ,
  (intArray.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cy" ) )) # Int |-> (cy))
  ** ((( &( "cx" ) )) # Int |-> (cx))
  ** ((( &( "y" ) )) # Int |-> ((Znth i input (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.undef_seg a n 100)
|--
  “ ((cy + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (cy + 1)) ”
)

noncomputable def solver_safety_wit_13_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) = y)) (PreH2 : (y ≠ (-1))) (PreH3 : ((Znth i input (0 : Int)) ≠ x)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (input)))) (PreH6 : (2 <= n)) (PreH7 : (n <= 100)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH11 : (PaintScanState input i x y cx cy)) ,
  (intArray.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cy" ) )) # Int |-> (cy))
  ** ((( &( "cx" ) )) # Int |-> (cx))
  ** ((( &( "y" ) )) # Int |-> ((Znth i input (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.undef_seg a n 100)
|--
  “ ((cy + 1) <= INT_MAX) ”

noncomputable def solver_safety_wit_13_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) = y)) (PreH2 : (y ≠ (-1))) (PreH3 : ((Znth i input (0 : Int)) ≠ x)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (input)))) (PreH6 : (2 <= n)) (PreH7 : (n <= 100)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH11 : (PaintScanState input i x y cx cy)) ,
  (intArray.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cy" ) )) # Int |-> (cy))
  ** ((( &( "cx" ) )) # Int |-> (cx))
  ** ((( &( "y" ) )) # Int |-> ((Znth i input (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.undef_seg a n 100)
|--
  “ ((INT_MIN) <= (cy + 1)) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) = y)) (PreH2 : (y ≠ (-1))) (PreH3 : ((Znth i input (0 : Int)) ≠ x)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (input)))) (PreH6 : (2 <= n)) (PreH7 : (n <= 100)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH11 : (PaintScanState input i x y cx cy)) ,
  (intArray.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cy" ) )) # Int |-> (cy))
  ** ((( &( "cx" ) )) # Int |-> (cx))
  ** ((( &( "y" ) )) # Int |-> ((Znth i input (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.undef_seg a n 100)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) ≠ y)) (PreH2 : (y ≠ (-1))) (PreH3 : ((Znth i input (0 : Int)) ≠ x)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (input)))) (PreH6 : (2 <= n)) (PreH7 : (n <= 100)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH11 : (PaintScanState input i x y cx cy)) ,
  (intArray.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cy" ) )) # Int |-> (cy))
  ** ((( &( "cx" ) )) # Int |-> (cx))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.undef_seg a n 100)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) = x)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH9 : (PaintScanState input i x y cx cy)) ,
  (intArray.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cy" ) )) # Int |-> (cy))
  ** ((( &( "cx" ) )) # Int |-> ((cx + 1)))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.undef_seg a n 100)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) = x)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH9 : (PaintScanState input i x y cx cy)) ,
  (intArray.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cy" ) )) # Int |-> (cy))
  ** ((( &( "cx" ) )) # Int |-> ((cx + 1)))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.undef_seg a n 100)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : (y = (-1))) (PreH2 : ((Znth i input (0 : Int)) ≠ x)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (input)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH10 : (PaintScanState input i x y cx cy)) ,
  (intArray.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cy" ) )) # Int |-> ((cy + 1)))
  ** ((( &( "cx" ) )) # Int |-> (cx))
  ** ((( &( "y" ) )) # Int |-> ((Znth i input (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.undef_seg a n 100)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : (y = (-1))) (PreH2 : ((Znth i input (0 : Int)) ≠ x)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (input)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH10 : (PaintScanState input i x y cx cy)) ,
  (intArray.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cy" ) )) # Int |-> ((cy + 1)))
  ** ((( &( "cx" ) )) # Int |-> (cx))
  ** ((( &( "y" ) )) # Int |-> ((Znth i input (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.undef_seg a n 100)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) = y)) (PreH2 : (y ≠ (-1))) (PreH3 : ((Znth i input (0 : Int)) ≠ x)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (input)))) (PreH6 : (2 <= n)) (PreH7 : (n <= 100)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH11 : (PaintScanState input i x y cx cy)) ,
  (intArray.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cy" ) )) # Int |-> ((cy + 1)))
  ** ((( &( "cx" ) )) # Int |-> (cx))
  ** ((( &( "y" ) )) # Int |-> ((Znth i input (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.undef_seg a n 100)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) = y)) (PreH2 : (y ≠ (-1))) (PreH3 : ((Znth i input (0 : Int)) ≠ x)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (input)))) (PreH6 : (2 <= n)) (PreH7 : (n <= 100)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH11 : (PaintScanState input i x y cx cy)) ,
  (intArray.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cy" ) )) # Int |-> ((cy + 1)))
  ** ((( &( "cx" ) )) # Int |-> (cx))
  ** ((( &( "y" ) )) # Int |-> ((Znth i input (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.undef_seg a n 100)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (input)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH8 : (PaintScanState input i x y cx cy)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cy" ) )) # Int |-> (cy))
  ** ((( &( "cx" ) )) # Int |-> (cx))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.full a n input)
  ** (intArray.undef_seg a n 100)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : (cy ≠ (0 : Int))) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH9 : (PaintScanState input i x y cx cy)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cy" ) )) # Int |-> (cy))
  ** ((( &( "cx" ) )) # Int |-> (cx))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.full a n input)
  ** (intArray.undef_seg a n 100)
|--
  “ ((cx - cy) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (cx - cy)) ”
) ∨
(
forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : (cy ≠ (0 : Int))) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH9 : (PaintScanState input i x y cx cy)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cy" ) )) # Int |-> (cy))
  ** ((( &( "cx" ) )) # Int |-> (cx))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.full a n input)
  ** (intArray.undef_seg a n 100)
|--
  “ ((cx - cy) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (cx - cy)) ”
)

noncomputable def solver_safety_wit_23_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : (cy ≠ (0 : Int))) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH9 : (PaintScanState input i x y cx cy)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cy" ) )) # Int |-> (cy))
  ** ((( &( "cx" ) )) # Int |-> (cx))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.full a n input)
  ** (intArray.undef_seg a n 100)
|--
  “ ((cx - cy) <= INT_MAX) ”

noncomputable def solver_safety_wit_23_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : (cy ≠ (0 : Int))) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH9 : (PaintScanState input i x y cx cy)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cy" ) )) # Int |-> (cy))
  ** ((( &( "cx" ) )) # Int |-> (cx))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.full a n input)
  ** (intArray.undef_seg a n 100)
|--
  “ ((INT_MIN) <= (cx - cy)) ”

noncomputable def solver_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : (cy ≠ (0 : Int))) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH9 : (PaintScanState input i x y cx cy)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cy" ) )) # Int |-> (cy))
  ** ((( &( "cx" ) )) # Int |-> (cx))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.full a n input)
  ** (intArray.undef_seg a n 100)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : ((cx - cy) <= 1)) (PreH2 : (cy ≠ (0 : Int))) (PreH3 : (i >= n)) (PreH4 : (n = ((@Zlength Int) (input)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH10 : (PaintScanState input i x y cx cy)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cy" ) )) # Int |-> (cy))
  ** ((( &( "cx" ) )) # Int |-> (cx))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.full a n input)
  ** (intArray.undef_seg a n 100)
|--
  “ ((cy - cx) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (cy - cx)) ”
) ∨
(
forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : ((cx - cy) <= 1)) (PreH2 : (cy ≠ (0 : Int))) (PreH3 : (i >= n)) (PreH4 : (n = ((@Zlength Int) (input)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH10 : (PaintScanState input i x y cx cy)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cy" ) )) # Int |-> (cy))
  ** ((( &( "cx" ) )) # Int |-> (cx))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.full a n input)
  ** (intArray.undef_seg a n 100)
|--
  “ ((cy - cx) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (cy - cx)) ”
)

noncomputable def solver_safety_wit_25_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : ((cx - cy) <= 1)) (PreH2 : (cy ≠ (0 : Int))) (PreH3 : (i >= n)) (PreH4 : (n = ((@Zlength Int) (input)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH10 : (PaintScanState input i x y cx cy)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cy" ) )) # Int |-> (cy))
  ** ((( &( "cx" ) )) # Int |-> (cx))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.full a n input)
  ** (intArray.undef_seg a n 100)
|--
  “ ((cy - cx) <= INT_MAX) ”

noncomputable def solver_safety_wit_25_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : ((cx - cy) <= 1)) (PreH2 : (cy ≠ (0 : Int))) (PreH3 : (i >= n)) (PreH4 : (n = ((@Zlength Int) (input)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH10 : (PaintScanState input i x y cx cy)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cy" ) )) # Int |-> (cy))
  ** ((( &( "cx" ) )) # Int |-> (cx))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.full a n input)
  ** (intArray.undef_seg a n 100)
|--
  “ ((INT_MIN) <= (cy - cx)) ”

noncomputable def solver_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : ((cx - cy) <= 1)) (PreH2 : (cy ≠ (0 : Int))) (PreH3 : (i >= n)) (PreH4 : (n = ((@Zlength Int) (input)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH10 : (PaintScanState input i x y cx cy)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cy" ) )) # Int |-> (cy))
  ** ((( &( "cx" ) )) # Int |-> (cx))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.full a n input)
  ** (intArray.undef_seg a n 100)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (input)))) (PreH2 : (2 <= ((@Zlength Int) (input)))) (PreH3 : (((@Zlength Int) (input)) <= 100)) (PreH4 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (input)))) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) ,
  (intArray.full a n input)
  ** (intArray.undef_seg a n 100)
|--
  “ (n = ((@Zlength Int) (input))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000))) ” &&
  “ (PaintScanState input (0 : Int) (Znth (0 : Int) input (0 : Int)) (-1) (0 : Int) (0 : Int)) ”
  &&  (intArray.full a n input)
  ** (intArray.undef_seg a n 100)
) ∨
(
forall (input : (List Int)) (n : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (input)))) (PreH2 : (2 <= ((@Zlength Int) (input)))) (PreH3 : (((@Zlength Int) (input)) <= 100)) (PreH4 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (input)))) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) ,
  TT && emp 
|--
  “ (PaintScanState input (0 : Int) (Znth (0 : Int) input (0 : Int)) (-1) (0 : Int) (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (input)))) (PreH2 : (2 <= ((@Zlength Int) (input)))) (PreH3 : (((@Zlength Int) (input)) <= 100)) (PreH4 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (input)))) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) ,
  (PaintScanState input (0 : Int) (Znth (0 : Int) input (0 : Int)) (-1) (0 : Int) (0 : Int))

noncomputable def solver_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) = x)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH9 : (PaintScanState input i x y cx cy)) ,
  (intArray.full a n input)
  ** (intArray.undef_seg a n 100)
|--
  “ (n = ((@Zlength Int) (input))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000))) ” &&
  “ (PaintScanState input (i + 1) x y (cx + 1) cy) ”
  &&  (intArray.full a n input)
  ** (intArray.undef_seg a n 100)
) ∨
(
forall (input : (List Int)) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) = x)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH9 : (PaintScanState input i x y cx cy)) ,
  TT && emp 
|--
  “ (PaintScanState input (i + 1) x y (cx + 1) cy) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) = x)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH9 : (PaintScanState input i x y cx cy)) ,
  (PaintScanState input (i + 1) x y (cx + 1) cy)

noncomputable def solver_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : (y = (-1))) (PreH2 : ((Znth i input (0 : Int)) ≠ x)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (input)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH10 : (PaintScanState input i x y cx cy)) ,
  (intArray.full a n input)
  ** (intArray.undef_seg a n 100)
|--
  “ (n = ((@Zlength Int) (input))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000))) ” &&
  “ (PaintScanState input (i + 1) x (Znth i input (0 : Int)) cx (cy + 1)) ”
  &&  (intArray.full a n input)
  ** (intArray.undef_seg a n 100)
) ∨
(
forall (input : (List Int)) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : (y = (-1))) (PreH2 : ((Znth i input (0 : Int)) ≠ x)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (input)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH10 : (PaintScanState input i x y cx cy)) ,
  TT && emp 
|--
  “ (PaintScanState input (i + 1) x (Znth i input (0 : Int)) cx (cy + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : (y = (-1))) (PreH2 : ((Znth i input (0 : Int)) ≠ x)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (input)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH10 : (PaintScanState input i x y cx cy)) ,
  (PaintScanState input (i + 1) x (Znth i input (0 : Int)) cx (cy + 1))

noncomputable def solver_entail_wit_2_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) = y)) (PreH2 : (y ≠ (-1))) (PreH3 : ((Znth i input (0 : Int)) ≠ x)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (input)))) (PreH6 : (2 <= n)) (PreH7 : (n <= 100)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH11 : (PaintScanState input i x y cx cy)) ,
  (intArray.full a n input)
  ** (intArray.undef_seg a n 100)
|--
  “ (n = ((@Zlength Int) (input))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000))) ” &&
  “ (PaintScanState input (i + 1) x (Znth i input (0 : Int)) cx (cy + 1)) ”
  &&  (intArray.full a n input)
  ** (intArray.undef_seg a n 100)
) ∨
(
forall (input : (List Int)) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) = y)) (PreH2 : (y ≠ (-1))) (PreH3 : ((Znth i input (0 : Int)) ≠ x)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (input)))) (PreH6 : (2 <= n)) (PreH7 : (n <= 100)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH11 : (PaintScanState input i x y cx cy)) ,
  TT && emp 
|--
  “ (PaintScanState input (i + 1) x y cx (cy + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) = y)) (PreH2 : (y ≠ (-1))) (PreH3 : ((Znth i input (0 : Int)) ≠ x)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (input)))) (PreH6 : (2 <= n)) (PreH7 : (n <= 100)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH11 : (PaintScanState input i x y cx cy)) ,
  (PaintScanState input (i + 1) x y cx (cy + 1))

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : (cy = (0 : Int))) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH9 : (PaintScanState input i x y cx cy)) ,
  (intArray.full a n input)
  ** (intArray.undef_seg a n 100)
|--
  “ (Spec input 1) ”
  &&  (intArray.full a n input)
  ** (intArray.undef_seg a n 100)
) ∨
(
forall (input : (List Int)) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : (cy = (0 : Int))) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH9 : (PaintScanState input i x y cx cy)) ,
  TT && emp 
|--
  “ (Spec input 1) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : (cy = (0 : Int))) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH9 : (PaintScanState input i x y cx cy)) ,
  (Spec input 1)

noncomputable def solver_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : ((cy - cx) > 1)) (PreH2 : ((cx - cy) <= 1)) (PreH3 : (cy ≠ (0 : Int))) (PreH4 : (i >= n)) (PreH5 : (n = ((@Zlength Int) (input)))) (PreH6 : (2 <= n)) (PreH7 : (n <= 100)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH11 : (PaintScanState input i x y cx cy)) ,
  (intArray.full a n input)
  ** (intArray.undef_seg a n 100)
|--
  “ (Spec input (0 : Int)) ”
  &&  (intArray.full a n input)
  ** (intArray.undef_seg a n 100)
) ∨
(
forall (input : (List Int)) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : ((cy - cx) > 1)) (PreH2 : ((cx - cy) <= 1)) (PreH3 : (cy ≠ (0 : Int))) (PreH4 : (i >= n)) (PreH5 : (n = ((@Zlength Int) (input)))) (PreH6 : (2 <= n)) (PreH7 : (n <= 100)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH11 : (PaintScanState input i x y cx cy)) ,
  TT && emp 
|--
  “ (Spec input (0 : Int)) ”
  &&  emp
)

noncomputable def solver_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : ((cy - cx) > 1)) (PreH2 : ((cx - cy) <= 1)) (PreH3 : (cy ≠ (0 : Int))) (PreH4 : (i >= n)) (PreH5 : (n = ((@Zlength Int) (input)))) (PreH6 : (2 <= n)) (PreH7 : (n <= 100)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH11 : (PaintScanState input i x y cx cy)) ,
  (Spec input (0 : Int))

noncomputable def solver_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : ((cy - cx) <= 1)) (PreH2 : ((cx - cy) <= 1)) (PreH3 : (cy ≠ (0 : Int))) (PreH4 : (i >= n)) (PreH5 : (n = ((@Zlength Int) (input)))) (PreH6 : (2 <= n)) (PreH7 : (n <= 100)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH11 : (PaintScanState input i x y cx cy)) ,
  (intArray.full a n input)
  ** (intArray.undef_seg a n 100)
|--
  “ (Spec input 1) ”
  &&  (intArray.full a n input)
  ** (intArray.undef_seg a n 100)
) ∨
(
forall (input : (List Int)) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : ((cy - cx) <= 1)) (PreH2 : ((cx - cy) <= 1)) (PreH3 : (cy ≠ (0 : Int))) (PreH4 : (i >= n)) (PreH5 : (n = ((@Zlength Int) (input)))) (PreH6 : (2 <= n)) (PreH7 : (n <= 100)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH11 : (PaintScanState input i x y cx cy)) ,
  TT && emp 
|--
  “ (Spec input 1) ”
  &&  emp
)

noncomputable def solver_return_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : ((cy - cx) <= 1)) (PreH2 : ((cx - cy) <= 1)) (PreH3 : (cy ≠ (0 : Int))) (PreH4 : (i >= n)) (PreH5 : (n = ((@Zlength Int) (input)))) (PreH6 : (2 <= n)) (PreH7 : (n <= 100)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH11 : (PaintScanState input i x y cx cy)) ,
  (Spec input 1)

noncomputable def solver_return_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : ((cx - cy) > 1)) (PreH2 : (cy ≠ (0 : Int))) (PreH3 : (i >= n)) (PreH4 : (n = ((@Zlength Int) (input)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH10 : (PaintScanState input i x y cx cy)) ,
  (intArray.full a n input)
  ** (intArray.undef_seg a n 100)
|--
  “ (Spec input (0 : Int)) ”
  &&  (intArray.full a n input)
  ** (intArray.undef_seg a n 100)
) ∨
(
forall (input : (List Int)) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : ((cx - cy) > 1)) (PreH2 : (cy ≠ (0 : Int))) (PreH3 : (i >= n)) (PreH4 : (n = ((@Zlength Int) (input)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH10 : (PaintScanState input i x y cx cy)) ,
  TT && emp 
|--
  “ (Spec input (0 : Int)) ”
  &&  emp
)

noncomputable def solver_return_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : ((cx - cy) > 1)) (PreH2 : (cy ≠ (0 : Int))) (PreH3 : (i >= n)) (PreH4 : (n = ((@Zlength Int) (input)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH10 : (PaintScanState input i x y cx cy)) ,
  (Spec input (0 : Int))

noncomputable def solver_return_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) ≠ y)) (PreH2 : (y ≠ (-1))) (PreH3 : ((Znth i input (0 : Int)) ≠ x)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (input)))) (PreH6 : (2 <= n)) (PreH7 : (n <= 100)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH11 : (PaintScanState input i x y cx cy)) ,
  (intArray.full a n input)
  ** (intArray.undef_seg a n 100)
|--
  “ (Spec input (0 : Int)) ”
  &&  (intArray.full a n input)
  ** (intArray.undef_seg a n 100)
) ∨
(
forall (input : (List Int)) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) ≠ y)) (PreH2 : (y ≠ (-1))) (PreH3 : ((Znth i input (0 : Int)) ≠ x)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (input)))) (PreH6 : (2 <= n)) (PreH7 : (n <= 100)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH11 : (PaintScanState input i x y cx cy)) ,
  TT && emp 
|--
  “ (Spec input (0 : Int)) ”
  &&  emp
)

noncomputable def solver_return_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) ≠ y)) (PreH2 : (y ≠ (-1))) (PreH3 : ((Znth i input (0 : Int)) ≠ x)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (input)))) (PreH6 : (2 <= n)) (PreH7 : (n <= 100)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH11 : (PaintScanState input i x y cx cy)) ,
  (Spec input (0 : Int))

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (input)))) (PreH2 : (2 <= ((@Zlength Int) (input)))) (PreH3 : (((@Zlength Int) (input)) <= 100)) (PreH4 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (input)))) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) ,
  (intArray.full a n input)
  ** (intArray.undef_seg a n 100)
|--
  “ (n = ((@Zlength Int) (input))) ” &&
  “ (2 <= ((@Zlength Int) (input))) ” &&
  “ (((@Zlength Int) (input)) <= 100) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (input)))) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000))) ”
  &&  (((a + ((0 : Int) * sizeof(INT)))) # Int |-> ((Znth (0 : Int) input (0 : Int))))
  ** (intArray.missing_i a (0 : Int) (0 : Int) n input)
  ** (intArray.undef_seg a n 100)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (input)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH8 : (PaintScanState input i x y cx cy)) ,
  (intArray.full a n input)
  ** (intArray.undef_seg a n 100)
|--
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (input))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000))) ” &&
  “ (PaintScanState input i x y cx cy) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i input (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n input)
  ** (intArray.undef_seg a n 100)

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : (y ≠ (-1))) (PreH2 : ((Znth i input (0 : Int)) ≠ x)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (input)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH10 : (PaintScanState input i x y cx cy)) ,
  (intArray.full a n input)
  ** (intArray.undef_seg a n 100)
|--
  “ (y ≠ (-1)) ” &&
  “ ((Znth i input (0 : Int)) ≠ x) ” &&
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (input))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000))) ” &&
  “ (PaintScanState input i x y cx cy) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i input (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n input)
  ** (intArray.undef_seg a n 100)

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : (y = (-1))) (PreH2 : ((Znth i input (0 : Int)) ≠ x)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (input)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH10 : (PaintScanState input i x y cx cy)) ,
  (intArray.full a n input)
  ** (intArray.undef_seg a n 100)
|--
  “ (y = (-1)) ” &&
  “ ((Znth i input (0 : Int)) ≠ x) ” &&
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (input))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000))) ” &&
  “ (PaintScanState input i x y cx cy) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i input (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n input)
  ** (intArray.undef_seg a n 100)

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (cy : Int) (cx : Int) (y : Int) (x : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) = y)) (PreH2 : (y ≠ (-1))) (PreH3 : ((Znth i input (0 : Int)) ≠ x)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (input)))) (PreH6 : (2 <= n)) (PreH7 : (n <= 100)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000)))) (PreH11 : (PaintScanState input i x y cx cy)) ,
  (intArray.full a n input)
  ** (intArray.undef_seg a n 100)
|--
  “ ((Znth i input (0 : Int)) = y) ” &&
  “ (y ≠ (-1)) ” &&
  “ ((Znth i input (0 : Int)) ≠ x) ” &&
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (input))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((1 <= (Znth idx input (0 : Int))) ∧ ((Znth idx input (0 : Int)) <= 100000))) ” &&
  “ (PaintScanState input i x y cx cy) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i input (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n input)
  ** (intArray.undef_seg a n 100)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_solver_safety_wit_1 : solver_safety_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_2 : solver_safety_wit_2 (programVariables := programVariables)
  proof_of_solver_safety_wit_3 : solver_safety_wit_3 (programVariables := programVariables)
  proof_of_solver_safety_wit_4 : solver_safety_wit_4 (programVariables := programVariables)
  proof_of_solver_safety_wit_5 : solver_safety_wit_5 (programVariables := programVariables)
  proof_of_solver_safety_wit_6 : solver_safety_wit_6 (programVariables := programVariables)
  proof_of_solver_safety_wit_8 : solver_safety_wit_8 (programVariables := programVariables)
  proof_of_solver_safety_wit_9 : solver_safety_wit_9 (programVariables := programVariables)
  proof_of_solver_safety_wit_10 : solver_safety_wit_10 (programVariables := programVariables)
  proof_of_solver_safety_wit_12 : solver_safety_wit_12 (programVariables := programVariables)
  proof_of_solver_safety_wit_14 : solver_safety_wit_14 (programVariables := programVariables)
  proof_of_solver_safety_wit_15 : solver_safety_wit_15 (programVariables := programVariables)
  proof_of_solver_safety_wit_16 : solver_safety_wit_16 (programVariables := programVariables)
  proof_of_solver_safety_wit_17 : solver_safety_wit_17 (programVariables := programVariables)
  proof_of_solver_safety_wit_18 : solver_safety_wit_18 (programVariables := programVariables)
  proof_of_solver_safety_wit_19 : solver_safety_wit_19 (programVariables := programVariables)
  proof_of_solver_safety_wit_20 : solver_safety_wit_20 (programVariables := programVariables)
  proof_of_solver_safety_wit_21 : solver_safety_wit_21 (programVariables := programVariables)
  proof_of_solver_safety_wit_22 : solver_safety_wit_22 (programVariables := programVariables)
  proof_of_solver_safety_wit_24 : solver_safety_wit_24 (programVariables := programVariables)
  proof_of_solver_safety_wit_26 : solver_safety_wit_26 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_solver_safety_wit_7 : solver_safety_wit_7 (programVariables := programVariables)
  proof_of_solver_safety_wit_11 : solver_safety_wit_11 (programVariables := programVariables)
  proof_of_solver_safety_wit_13 : solver_safety_wit_13 (programVariables := programVariables)
  proof_of_solver_safety_wit_23 : solver_safety_wit_23 (programVariables := programVariables)
  proof_of_solver_safety_wit_25 : solver_safety_wit_25 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_3 : solver_entail_wit_2_3 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
  proof_of_solver_return_wit_2 : solver_return_wit_2 (programVariables := programVariables)
  proof_of_solver_return_wit_3 : solver_return_wit_3 (programVariables := programVariables)
  proof_of_solver_return_wit_4 : solver_return_wit_4 (programVariables := programVariables)
  proof_of_solver_return_wit_5 : solver_return_wit_5 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P004_1890A_doremys_paint_3_goal
