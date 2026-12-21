import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P055_567C_geometric_progression_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def cmp_ll_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vx : Int) (vy : Int) (x : Int) (y : Int) ,
forall (PreH1 : (vx >= vy)) (PreH2 : (vx > vy)) ,
  ((( &( "b" ) )) # Int64 |-> (vy))
  ** ((( &( "a" ) )) # Int64 |-> (vx))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((x) # Int64 |-> (vx))
  ** ((y) # Int64 |-> (vy))
|--
  “ ((1 - (0 : Int)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (1 - (0 : Int))) ”

noncomputable def cmp_ll_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vx : Int) (vy : Int) (x : Int) (y : Int) ,
forall (PreH1 : (vx < vy)) (PreH2 : (vx <= vy)) ,
  ((( &( "b" ) )) # Int64 |-> (vy))
  ** ((( &( "a" ) )) # Int64 |-> (vx))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((x) # Int64 |-> (vx))
  ** ((y) # Int64 |-> (vy))
|--
  “ (((0 : Int) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((0 : Int) - 1)) ”

noncomputable def cmp_ll_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vx : Int) (vy : Int) (x : Int) (y : Int) ,
forall (PreH1 : (vx >= vy)) (PreH2 : (vx <= vy)) ,
  ((( &( "b" ) )) # Int64 |-> (vy))
  ** ((( &( "a" ) )) # Int64 |-> (vx))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((x) # Int64 |-> (vx))
  ** ((y) # Int64 |-> (vy))
|--
  “ (((0 : Int) - (0 : Int)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((0 : Int) - (0 : Int))) ”

noncomputable def cmp_ll_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vx : Int) (vy : Int) (x : Int) (y : Int) ,
forall (PreH1 : (vx < vy)) (PreH2 : (vx > vy)) ,
  ((( &( "b" ) )) # Int64 |-> (vy))
  ** ((( &( "a" ) )) # Int64 |-> (vx))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((x) # Int64 |-> (vx))
  ** ((y) # Int64 |-> (vy))
|--
  “ False ”

noncomputable def cmp_ll_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (vx : Int) (vy : Int) (x : Int) (y : Int) ,
forall (PreH1 : (vx >= vy)) (PreH2 : (vx <= vy)) ,
  ((x) # Int64 |-> (vx))
  ** ((y) # Int64 |-> (vy))
|--
  “ (CompareResult vx vy ((0 : Int) - (0 : Int))) ”
  &&  ((x) # Int64 |-> (vx))
  ** ((y) # Int64 |-> (vy))
) ∨
(
forall (vx : Int) (vy : Int) ,
forall (PreH1 : (vx >= vy)) (PreH2 : (vx <= vy)) ,
  TT && emp 
|--
  “ (CompareResult vx vy ((0 : Int) - (0 : Int))) ”
  &&  emp
)

noncomputable def cmp_ll_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vx : Int) (vy : Int) ,
forall (PreH1 : (vx >= vy)) (PreH2 : (vx <= vy)) ,
  (CompareResult vx vy ((0 : Int) - (0 : Int)))

noncomputable def cmp_ll_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (vx : Int) (vy : Int) (x : Int) (y : Int) ,
forall (PreH1 : (vx < vy)) (PreH2 : (vx <= vy)) ,
  ((x) # Int64 |-> (vx))
  ** ((y) # Int64 |-> (vy))
|--
  “ (CompareResult vx vy ((0 : Int) - 1)) ”
  &&  ((x) # Int64 |-> (vx))
  ** ((y) # Int64 |-> (vy))
) ∨
(
forall (vx : Int) (vy : Int) ,
forall (PreH1 : (vx < vy)) (PreH2 : (vx <= vy)) ,
  TT && emp 
|--
  “ (CompareResult vx vy ((0 : Int) - 1)) ”
  &&  emp
)

noncomputable def cmp_ll_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vx : Int) (vy : Int) ,
forall (PreH1 : (vx < vy)) (PreH2 : (vx <= vy)) ,
  (CompareResult vx vy ((0 : Int) - 1))

noncomputable def cmp_ll_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (vx : Int) (vy : Int) (x : Int) (y : Int) ,
forall (PreH1 : (vx >= vy)) (PreH2 : (vx > vy)) ,
  ((x) # Int64 |-> (vx))
  ** ((y) # Int64 |-> (vy))
|--
  “ (CompareResult vx vy (1 - (0 : Int))) ”
  &&  ((x) # Int64 |-> (vx))
  ** ((y) # Int64 |-> (vy))
) ∨
(
forall (vx : Int) (vy : Int) ,
forall (PreH1 : (vx >= vy)) (PreH2 : (vx > vy)) ,
  TT && emp 
|--
  “ (CompareResult vx vy (1 - (0 : Int))) ”
  &&  emp
)

noncomputable def cmp_ll_return_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vx : Int) (vy : Int) ,
forall (PreH1 : (vx >= vy)) (PreH2 : (vx > vy)) ,
  (CompareResult vx vy (1 - (0 : Int)))

noncomputable def lower_bound_ll_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 200000)) (PreH4 : (increasing values)) ,
  ((( &( "l" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** (int64Array.seg a (0 : Int) n values)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def lower_bound_ll_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (l : Int) (r : Int) ,
forall (PreH1 : (l < r)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= l)) (PreH6 : (l <= r)) (PreH7 : (r <= n)) (PreH8 : (increasing values)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < l)) -> ((Znth i values (0 : Int)) < x))) (PreH10 : forall (i : Int), (((r <= i) ∧ (i < n)) -> (x <= (Znth i values (0 : Int))))) ,
  ((( &( "m" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** (int64Array.seg a (0 : Int) n values)
|--
  “ (((l + r) ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def lower_bound_ll_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (l : Int) (r : Int) ,
forall (PreH1 : (l < r)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= l)) (PreH6 : (l <= r)) (PreH7 : (r <= n)) (PreH8 : (increasing values)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < l)) -> ((Znth i values (0 : Int)) < x))) (PreH10 : forall (i : Int), (((r <= i) ∧ (i < n)) -> (x <= (Znth i values (0 : Int))))) ,
  ((( &( "m" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** (int64Array.seg a (0 : Int) n values)
|--
  “ ((l + r) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (l + r)) ”

noncomputable def lower_bound_ll_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (l : Int) (r : Int) ,
forall (PreH1 : (l < r)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= l)) (PreH6 : (l <= r)) (PreH7 : (r <= n)) (PreH8 : (increasing values)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < l)) -> ((Znth i values (0 : Int)) < x))) (PreH10 : forall (i : Int), (((r <= i) ∧ (i < n)) -> (x <= (Znth i values (0 : Int))))) ,
  ((( &( "m" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** (int64Array.seg a (0 : Int) n values)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def lower_bound_ll_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (l : Int) (r : Int) ,
forall (PreH1 : ((Znth ((Z.quot (l + r) 2) - (0 : Int)) values (0 : Int)) < x)) (PreH2 : ((0 : Int) <= (Z.quot (l + r) 2))) (PreH3 : ((Z.quot (l + r) 2) < n)) (PreH4 : (x <= 9223372036854775807)) (PreH5 : (x >= (-9223372036854775808))) (PreH6 : (r <= INT_MAX)) (PreH7 : (l <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (r >= INT_MIN)) (PreH10 : (l >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (l < r)) (PreH13 : (n = ((@Zlength Int) (values)))) (PreH14 : ((0 : Int) <= n)) (PreH15 : (n <= 200000)) (PreH16 : ((0 : Int) <= l)) (PreH17 : (l <= r)) (PreH18 : (r <= n)) (PreH19 : (increasing values)) (PreH20 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < l)) -> ((Znth i values (0 : Int)) < x))) (PreH21 : forall (i : Int), (((r <= i) ∧ (i < n)) -> (x <= (Znth i values (0 : Int))))) ,
  (int64Array.seg a (0 : Int) n values)
  ** ((( &( "m" ) )) # Int |-> ((Z.quot (l + r) 2)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
|--
  “ (((Z.quot (l + r) 2) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot (l + r) 2) + 1)) ”

noncomputable def lower_bound_ll_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (l : Int) (r : Int) ,
forall (PreH1 : ((Znth ((Z.quot (l + r) 2) - (0 : Int)) values (0 : Int)) < x)) (PreH2 : ((0 : Int) <= (Z.quot (l + r) 2))) (PreH3 : ((Z.quot (l + r) 2) < n)) (PreH4 : (x <= 9223372036854775807)) (PreH5 : (x >= (-9223372036854775808))) (PreH6 : (r <= INT_MAX)) (PreH7 : (l <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (r >= INT_MIN)) (PreH10 : (l >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (l < r)) (PreH13 : (n = ((@Zlength Int) (values)))) (PreH14 : ((0 : Int) <= n)) (PreH15 : (n <= 200000)) (PreH16 : ((0 : Int) <= l)) (PreH17 : (l <= r)) (PreH18 : (r <= n)) (PreH19 : (increasing values)) (PreH20 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < l)) -> ((Znth i values (0 : Int)) < x))) (PreH21 : forall (i : Int), (((r <= i) ∧ (i < n)) -> (x <= (Znth i values (0 : Int))))) ,
  (int64Array.seg a (0 : Int) n values)
  ** ((( &( "m" ) )) # Int |-> ((Z.quot (l + r) 2)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def lower_bound_ll_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 200000)) (PreH4 : (increasing values)) ,
  (int64Array.seg a (0 : Int) n values)
|--
  “ (n = ((@Zlength Int) (values))) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= n) ” &&
  “ (increasing values) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (0 : Int))) -> ((Znth i values (0 : Int)) < x)) ” &&
  “ forall (i : Int), (((n <= i) ∧ (i < n)) -> (x <= (Znth i values (0 : Int)))) ”
  &&  (int64Array.seg a (0 : Int) n values)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 200000)) (PreH4 : (increasing values)) ,
  TT && emp 
|--
  “ forall (i : Int), (((n <= i) ∧ (i < n)) -> (x <= (Znth i values (0 : Int)))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (0 : Int))) -> ((Znth i values (0 : Int)) < x)) ”
  &&  emp
)

noncomputable def lower_bound_ll_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (x : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 200000)) (PreH4 : (increasing values)) ,
  forall (i : Int), (((n <= i) ∧ (i < n)) -> (x <= (Znth i values (0 : Int))))

noncomputable def lower_bound_ll_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (x : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 200000)) (PreH4 : (increasing values)) ,
  forall (i : Int), ((((0 : Int) <= i) ∧ (i < (0 : Int))) -> ((Znth i values (0 : Int)) < x))

noncomputable def lower_bound_ll_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (l : Int) (r : Int) ,
forall (PreH1 : (l < r)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= l)) (PreH6 : (l <= r)) (PreH7 : (r <= n)) (PreH8 : (increasing values)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < l)) -> ((Znth i values (0 : Int)) < x))) (PreH10 : forall (i : Int), (((r <= i) ∧ (i < n)) -> (x <= (Znth i values (0 : Int))))) ,
  ((( &( "m" ) )) # Int |-> ((Z.quot (l + r) 2)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** (int64Array.seg a (0 : Int) n values)
|--
  “ ((0 : Int) <= (Z.quot (l + r) 2)) ” &&
  “ ((Z.quot (l + r) 2) < n) ” &&
  “ (x <= 9223372036854775807) ” &&
  “ (x >= (-9223372036854775808)) ” &&
  “ (r <= INT_MAX) ” &&
  “ (l <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (r >= INT_MIN) ” &&
  “ (l >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (l < r) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l <= r) ” &&
  “ (r <= n) ” &&
  “ (increasing values) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < l)) -> ((Znth i values (0 : Int)) < x)) ” &&
  “ forall (i : Int), (((r <= i) ∧ (i < n)) -> (x <= (Znth i values (0 : Int)))) ”
  &&  ((( &( "m" ) )) # Int |-> ((Z.quot (l + r) 2)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** (int64Array.seg a (0 : Int) n values)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (l : Int) (r : Int) ,
forall (PreH1 : (x <= 9223372036854775807)) (PreH2 : (x >= (-9223372036854775808))) (PreH3 : (r <= INT_MAX)) (PreH4 : (l <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((Z.quot (l + r) 2) <= INT_MAX)) (PreH7 : (r >= INT_MIN)) (PreH8 : (l >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : ((Z.quot (l + r) 2) >= INT_MIN)) (PreH11 : (l < r)) (PreH12 : (n = ((@Zlength Int) (values)))) (PreH13 : ((0 : Int) <= n)) (PreH14 : (n <= 200000)) (PreH15 : ((0 : Int) <= l)) (PreH16 : (l <= r)) (PreH17 : (r <= n)) (PreH18 : (increasing values)) (PreH19 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < l)) -> ((Znth i values (0 : Int)) < x))) (PreH20 : forall (i : Int), (((r <= i) ∧ (i < n)) -> (x <= (Znth i values (0 : Int))))) ,
  TT && emp 
|--
  “ ((Z.quot (l + r) 2) < n) ” &&
  “ ((0 : Int) <= (Z.quot (l + r) 2)) ”
  &&  emp
)

noncomputable def lower_bound_ll_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (x : Int) (l : Int) (r : Int) ,
forall (PreH1 : (x <= 9223372036854775807)) (PreH2 : (x >= (-9223372036854775808))) (PreH3 : (r <= INT_MAX)) (PreH4 : (l <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((Z.quot (l + r) 2) <= INT_MAX)) (PreH7 : (r >= INT_MIN)) (PreH8 : (l >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : ((Z.quot (l + r) 2) >= INT_MIN)) (PreH11 : (l < r)) (PreH12 : (n = ((@Zlength Int) (values)))) (PreH13 : ((0 : Int) <= n)) (PreH14 : (n <= 200000)) (PreH15 : ((0 : Int) <= l)) (PreH16 : (l <= r)) (PreH17 : (r <= n)) (PreH18 : (increasing values)) (PreH19 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < l)) -> ((Znth i values (0 : Int)) < x))) (PreH20 : forall (i : Int), (((r <= i) ∧ (i < n)) -> (x <= (Znth i values (0 : Int))))) ,
  ((Z.quot (l + r) 2) < n)

noncomputable def lower_bound_ll_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (x : Int) (l : Int) (r : Int) ,
forall (PreH1 : (x <= 9223372036854775807)) (PreH2 : (x >= (-9223372036854775808))) (PreH3 : (r <= INT_MAX)) (PreH4 : (l <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((Z.quot (l + r) 2) <= INT_MAX)) (PreH7 : (r >= INT_MIN)) (PreH8 : (l >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : ((Z.quot (l + r) 2) >= INT_MIN)) (PreH11 : (l < r)) (PreH12 : (n = ((@Zlength Int) (values)))) (PreH13 : ((0 : Int) <= n)) (PreH14 : (n <= 200000)) (PreH15 : ((0 : Int) <= l)) (PreH16 : (l <= r)) (PreH17 : (r <= n)) (PreH18 : (increasing values)) (PreH19 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < l)) -> ((Znth i values (0 : Int)) < x))) (PreH20 : forall (i : Int), (((r <= i) ∧ (i < n)) -> (x <= (Znth i values (0 : Int))))) ,
  ((0 : Int) <= (Z.quot (l + r) 2))

noncomputable def lower_bound_ll_entail_wit_3_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (l : Int) (r : Int) ,
forall (PreH1 : ((Znth ((Z.quot (l + r) 2) - (0 : Int)) values (0 : Int)) < x)) (PreH2 : ((0 : Int) <= (Z.quot (l + r) 2))) (PreH3 : ((Z.quot (l + r) 2) < n)) (PreH4 : (x <= 9223372036854775807)) (PreH5 : (x >= (-9223372036854775808))) (PreH6 : (r <= INT_MAX)) (PreH7 : (l <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (r >= INT_MIN)) (PreH10 : (l >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (l < r)) (PreH13 : (n = ((@Zlength Int) (values)))) (PreH14 : ((0 : Int) <= n)) (PreH15 : (n <= 200000)) (PreH16 : ((0 : Int) <= l)) (PreH17 : (l <= r)) (PreH18 : (r <= n)) (PreH19 : (increasing values)) (PreH20 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < l)) -> ((Znth i values (0 : Int)) < x))) (PreH21 : forall (i : Int), (((r <= i) ∧ (i < n)) -> (x <= (Znth i values (0 : Int))))) ,
  (int64Array.seg a (0 : Int) n values)
|--
  “ (n = ((@Zlength Int) (values))) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= ((Z.quot (l + r) 2) + 1)) ” &&
  “ (((Z.quot (l + r) 2) + 1) <= r) ” &&
  “ (r <= n) ” &&
  “ (increasing values) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((Z.quot (l + r) 2) + 1))) -> ((Znth i values (0 : Int)) < x)) ” &&
  “ forall (i : Int), (((r <= i) ∧ (i < n)) -> (x <= (Znth i values (0 : Int)))) ”
  &&  (int64Array.seg a (0 : Int) n values)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (l : Int) (r : Int) ,
forall (PreH1 : ((Znth ((Z.quot (l + r) 2) - (0 : Int)) values (0 : Int)) < x)) (PreH2 : ((0 : Int) <= (Z.quot (l + r) 2))) (PreH3 : ((Z.quot (l + r) 2) < n)) (PreH4 : (x <= 9223372036854775807)) (PreH5 : (x >= (-9223372036854775808))) (PreH6 : (r <= INT_MAX)) (PreH7 : (l <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (r >= INT_MIN)) (PreH10 : (l >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (l < r)) (PreH13 : (n = ((@Zlength Int) (values)))) (PreH14 : ((0 : Int) <= n)) (PreH15 : (n <= 200000)) (PreH16 : ((0 : Int) <= l)) (PreH17 : (l <= r)) (PreH18 : (r <= n)) (PreH19 : (increasing values)) (PreH20 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < l)) -> ((Znth i values (0 : Int)) < x))) (PreH21 : forall (i : Int), (((r <= i) ∧ (i < n)) -> (x <= (Znth i values (0 : Int))))) ,
  TT && emp 
|--
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((Z.quot (l + r) 2) + 1))) -> ((Znth i values (0 : Int)) < x)) ” &&
  “ (((Z.quot (l + r) 2) + 1) <= r) ”
  &&  emp
)

noncomputable def lower_bound_ll_entail_wit_3_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (x : Int) (l : Int) (r : Int) ,
forall (PreH1 : ((Znth ((Z.quot (l + r) 2) - (0 : Int)) values (0 : Int)) < x)) (PreH2 : ((0 : Int) <= (Z.quot (l + r) 2))) (PreH3 : ((Z.quot (l + r) 2) < n)) (PreH4 : (x <= 9223372036854775807)) (PreH5 : (x >= (-9223372036854775808))) (PreH6 : (r <= INT_MAX)) (PreH7 : (l <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (r >= INT_MIN)) (PreH10 : (l >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (l < r)) (PreH13 : (n = ((@Zlength Int) (values)))) (PreH14 : ((0 : Int) <= n)) (PreH15 : (n <= 200000)) (PreH16 : ((0 : Int) <= l)) (PreH17 : (l <= r)) (PreH18 : (r <= n)) (PreH19 : (increasing values)) (PreH20 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < l)) -> ((Znth i values (0 : Int)) < x))) (PreH21 : forall (i : Int), (((r <= i) ∧ (i < n)) -> (x <= (Znth i values (0 : Int))))) ,
  forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((Z.quot (l + r) 2) + 1))) -> ((Znth i values (0 : Int)) < x))

noncomputable def lower_bound_ll_entail_wit_3_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (x : Int) (l : Int) (r : Int) ,
forall (PreH1 : ((Znth ((Z.quot (l + r) 2) - (0 : Int)) values (0 : Int)) < x)) (PreH2 : ((0 : Int) <= (Z.quot (l + r) 2))) (PreH3 : ((Z.quot (l + r) 2) < n)) (PreH4 : (x <= 9223372036854775807)) (PreH5 : (x >= (-9223372036854775808))) (PreH6 : (r <= INT_MAX)) (PreH7 : (l <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (r >= INT_MIN)) (PreH10 : (l >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (l < r)) (PreH13 : (n = ((@Zlength Int) (values)))) (PreH14 : ((0 : Int) <= n)) (PreH15 : (n <= 200000)) (PreH16 : ((0 : Int) <= l)) (PreH17 : (l <= r)) (PreH18 : (r <= n)) (PreH19 : (increasing values)) (PreH20 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < l)) -> ((Znth i values (0 : Int)) < x))) (PreH21 : forall (i : Int), (((r <= i) ∧ (i < n)) -> (x <= (Znth i values (0 : Int))))) ,
  (((Z.quot (l + r) 2) + 1) <= r)

noncomputable def lower_bound_ll_entail_wit_3_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (l : Int) (r : Int) ,
forall (PreH1 : ((Znth ((Z.quot (l + r) 2) - (0 : Int)) values (0 : Int)) >= x)) (PreH2 : ((0 : Int) <= (Z.quot (l + r) 2))) (PreH3 : ((Z.quot (l + r) 2) < n)) (PreH4 : (x <= 9223372036854775807)) (PreH5 : (x >= (-9223372036854775808))) (PreH6 : (r <= INT_MAX)) (PreH7 : (l <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (r >= INT_MIN)) (PreH10 : (l >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (l < r)) (PreH13 : (n = ((@Zlength Int) (values)))) (PreH14 : ((0 : Int) <= n)) (PreH15 : (n <= 200000)) (PreH16 : ((0 : Int) <= l)) (PreH17 : (l <= r)) (PreH18 : (r <= n)) (PreH19 : (increasing values)) (PreH20 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < l)) -> ((Znth i values (0 : Int)) < x))) (PreH21 : forall (i : Int), (((r <= i) ∧ (i < n)) -> (x <= (Znth i values (0 : Int))))) ,
  (int64Array.seg a (0 : Int) n values)
|--
  “ (n = ((@Zlength Int) (values))) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l <= (Z.quot (l + r) 2)) ” &&
  “ ((Z.quot (l + r) 2) <= n) ” &&
  “ (increasing values) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < l)) -> ((Znth i values (0 : Int)) < x)) ” &&
  “ forall (i : Int), ((((Z.quot (l + r) 2) <= i) ∧ (i < n)) -> (x <= (Znth i values (0 : Int)))) ”
  &&  (int64Array.seg a (0 : Int) n values)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (l : Int) (r : Int) ,
forall (PreH1 : ((Znth ((Z.quot (l + r) 2) - (0 : Int)) values (0 : Int)) >= x)) (PreH2 : ((0 : Int) <= (Z.quot (l + r) 2))) (PreH3 : ((Z.quot (l + r) 2) < n)) (PreH4 : (x <= 9223372036854775807)) (PreH5 : (x >= (-9223372036854775808))) (PreH6 : (r <= INT_MAX)) (PreH7 : (l <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (r >= INT_MIN)) (PreH10 : (l >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (l < r)) (PreH13 : (n = ((@Zlength Int) (values)))) (PreH14 : ((0 : Int) <= n)) (PreH15 : (n <= 200000)) (PreH16 : ((0 : Int) <= l)) (PreH17 : (l <= r)) (PreH18 : (r <= n)) (PreH19 : (increasing values)) (PreH20 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < l)) -> ((Znth i values (0 : Int)) < x))) (PreH21 : forall (i : Int), (((r <= i) ∧ (i < n)) -> (x <= (Znth i values (0 : Int))))) ,
  TT && emp 
|--
  “ forall (i : Int), ((((Z.quot (l + r) 2) <= i) ∧ (i < n)) -> (x <= (Znth i values (0 : Int)))) ” &&
  “ (l <= (Z.quot (l + r) 2)) ”
  &&  emp
)

noncomputable def lower_bound_ll_entail_wit_3_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (x : Int) (l : Int) (r : Int) ,
forall (PreH1 : ((Znth ((Z.quot (l + r) 2) - (0 : Int)) values (0 : Int)) >= x)) (PreH2 : ((0 : Int) <= (Z.quot (l + r) 2))) (PreH3 : ((Z.quot (l + r) 2) < n)) (PreH4 : (x <= 9223372036854775807)) (PreH5 : (x >= (-9223372036854775808))) (PreH6 : (r <= INT_MAX)) (PreH7 : (l <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (r >= INT_MIN)) (PreH10 : (l >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (l < r)) (PreH13 : (n = ((@Zlength Int) (values)))) (PreH14 : ((0 : Int) <= n)) (PreH15 : (n <= 200000)) (PreH16 : ((0 : Int) <= l)) (PreH17 : (l <= r)) (PreH18 : (r <= n)) (PreH19 : (increasing values)) (PreH20 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < l)) -> ((Znth i values (0 : Int)) < x))) (PreH21 : forall (i : Int), (((r <= i) ∧ (i < n)) -> (x <= (Znth i values (0 : Int))))) ,
  forall (i : Int), ((((Z.quot (l + r) 2) <= i) ∧ (i < n)) -> (x <= (Znth i values (0 : Int))))

noncomputable def lower_bound_ll_entail_wit_3_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (x : Int) (l : Int) (r : Int) ,
forall (PreH1 : ((Znth ((Z.quot (l + r) 2) - (0 : Int)) values (0 : Int)) >= x)) (PreH2 : ((0 : Int) <= (Z.quot (l + r) 2))) (PreH3 : ((Z.quot (l + r) 2) < n)) (PreH4 : (x <= 9223372036854775807)) (PreH5 : (x >= (-9223372036854775808))) (PreH6 : (r <= INT_MAX)) (PreH7 : (l <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (r >= INT_MIN)) (PreH10 : (l >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (l < r)) (PreH13 : (n = ((@Zlength Int) (values)))) (PreH14 : ((0 : Int) <= n)) (PreH15 : (n <= 200000)) (PreH16 : ((0 : Int) <= l)) (PreH17 : (l <= r)) (PreH18 : (r <= n)) (PreH19 : (increasing values)) (PreH20 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < l)) -> ((Znth i values (0 : Int)) < x))) (PreH21 : forall (i : Int), (((r <= i) ∧ (i < n)) -> (x <= (Znth i values (0 : Int))))) ,
  (l <= (Z.quot (l + r) 2))

noncomputable def lower_bound_ll_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (l : Int) (r : Int) ,
forall (PreH1 : (l >= r)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= l)) (PreH6 : (l <= r)) (PreH7 : (r <= n)) (PreH8 : (increasing values)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < l)) -> ((Znth i values (0 : Int)) < x))) (PreH10 : forall (i : Int), (((r <= i) ∧ (i < n)) -> (x <= (Znth i values (0 : Int))))) ,
  (int64Array.seg a (0 : Int) n values)
|--
  “ ((0 : Int) <= l) ” &&
  “ (l <= n) ” &&
  “ (LowerBoundResult values x l) ”
  &&  (int64Array.seg a (0 : Int) n values)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (l : Int) (r : Int) ,
forall (PreH1 : (l >= r)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= l)) (PreH6 : (l <= r)) (PreH7 : (r <= n)) (PreH8 : (increasing values)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < l)) -> ((Znth i values (0 : Int)) < x))) (PreH10 : forall (i : Int), (((r <= i) ∧ (i < n)) -> (x <= (Znth i values (0 : Int))))) ,
  TT && emp 
|--
  “ (LowerBoundResult values x l) ”
  &&  emp
)

noncomputable def lower_bound_ll_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (x : Int) (l : Int) (r : Int) ,
forall (PreH1 : (l >= r)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= l)) (PreH6 : (l <= r)) (PreH7 : (r <= n)) (PreH8 : (increasing values)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < l)) -> ((Znth i values (0 : Int)) < x))) (PreH10 : forall (i : Int), (((r <= i) ∧ (i < n)) -> (x <= (Znth i values (0 : Int))))) ,
  (LowerBoundResult values x l)

noncomputable def lower_bound_ll_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (l : Int) (r : Int) ,
forall (PreH1 : ((0 : Int) <= (Z.quot (l + r) 2))) (PreH2 : ((Z.quot (l + r) 2) < n)) (PreH3 : (x <= 9223372036854775807)) (PreH4 : (x >= (-9223372036854775808))) (PreH5 : (r <= INT_MAX)) (PreH6 : (l <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (r >= INT_MIN)) (PreH9 : (l >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (l < r)) (PreH12 : (n = ((@Zlength Int) (values)))) (PreH13 : ((0 : Int) <= n)) (PreH14 : (n <= 200000)) (PreH15 : ((0 : Int) <= l)) (PreH16 : (l <= r)) (PreH17 : (r <= n)) (PreH18 : (increasing values)) (PreH19 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < l)) -> ((Znth i values (0 : Int)) < x))) (PreH20 : forall (i : Int), (((r <= i) ∧ (i < n)) -> (x <= (Znth i values (0 : Int))))) ,
  (int64Array.seg a (0 : Int) n values)
|--
  “ ((0 : Int) <= (Z.quot (l + r) 2)) ” &&
  “ ((Z.quot (l + r) 2) < n) ” &&
  “ (x <= 9223372036854775807) ” &&
  “ (x >= (-9223372036854775808)) ” &&
  “ (r <= INT_MAX) ” &&
  “ (l <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (r >= INT_MIN) ” &&
  “ (l >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (l < r) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l <= r) ” &&
  “ (r <= n) ” &&
  “ (increasing values) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < l)) -> ((Znth i values (0 : Int)) < x)) ” &&
  “ forall (i : Int), (((r <= i) ∧ (i < n)) -> (x <= (Znth i values (0 : Int)))) ”
  &&  (((a + ((Z.quot (l + r) 2) * sizeof(INT64)))) # Int64 |-> ((Znth ((Z.quot (l + r) 2) - (0 : Int)) values (0 : Int))))
  ** (int64Array.missing_i a (Z.quot (l + r) 2) (0 : Int) n values)

noncomputable def solver_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (1 <= k)) (PreH4 : (k <= 200000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((-1000000000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** (int64Array.undef_full retval_2 n)
  ** ((( &( "vals" ) )) # Ptr |-> (retval_2))
  ** (int64Array.undef_full retval n)
  ** ((( &( "a" ) )) # Ptr |-> (retval))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** (int64Array.full input n values)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (a : Int) (vals : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= 200000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) ,
  (int64Array.seg vals (0 : Int) (i + 1) (((@sublist Int) ((0 : Int)) (i) (values)) ++ ((Znth i values (0 : Int)) :: (@List.nil Int))))
  ** (int64Array.undef_seg vals (i + 1) n)
  ** (int64Array.full input n values)
  ** (int64Array.seg a (0 : Int) (i + 1) (((@sublist Int) ((0 : Int)) (i) (values)) ++ ((Znth i values (0 : Int)) :: (@List.nil Int))))
  ** (int64Array.undef_seg a (i + 1) n)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (a : Int) (vals : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= 200000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) ,
  (int64Array.seg vals (0 : Int) (i + 1) (((@sublist Int) ((0 : Int)) (i) (values)) ++ ((Znth i values (0 : Int)) :: (@List.nil Int))))
  ** (int64Array.undef_seg vals (i + 1) n)
  ** (int64Array.full input n values)
  ** (int64Array.seg a (0 : Int) (i + 1) (((@sublist Int) ((0 : Int)) (i) (values)) ++ ((Znth i values (0 : Int)) :: (@List.nil Int))))
  ** (int64Array.undef_seg a (i + 1) n)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (a : Int) (vals : Int) (sorted : (List Int)) ,
forall (PreH1 : (Permutation values sorted)) (PreH2 : (increasing sorted)) (PreH3 : (((@Zlength Int) (sorted)) = n)) (PreH4 : (a ≠ (0 : Int))) (PreH5 : (vals ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) ,
(  ((( &( "un" ) )) # Int |->_)
  ** (int64Array.full vals n sorted)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** (int64Array.full input n values)
  ** (int64Array.full a n values) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_ll" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int64 |-> (vx))
  ** ((y) # Int64 |-> (vy))))
(fun ((x, y) : Int × Int) (retval : Int) =>
  (“ (CompareResult vx vy retval) ”
  &&  ((x) # Int64 |-> (vx))
  ** ((y) # Int64 |-> (vy)))) F)))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (a : Int) (vals : Int) (sorted : (List Int)) ,
forall (PreH1 : (Permutation values sorted)) (PreH2 : (increasing sorted)) (PreH3 : (((@Zlength Int) (sorted)) = n)) (PreH4 : (a ≠ (0 : Int))) (PreH5 : (vals ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) ,
(  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "un" ) )) # Int |-> ((0 : Int)))
  ** (int64Array.full vals n sorted)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** (int64Array.full input n values)
  ** (int64Array.full a n values) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_ll" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int64 |-> (vx))
  ** ((y) # Int64 |-> (vy))))
(fun ((x, y) : Int × Int) (retval : Int) =>
  (“ (CompareResult vx vy retval) ”
  &&  ((x) # Int64 |-> (vx))
  ** ((y) # Int64 |-> (vy)))) F)))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (storage : (List Int)) (a : Int) (vals : Int) (i : Int) (un : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= 200000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (((@Zlength Int) (sorted)) = n)) (PreH11 : (((@Zlength Int) (storage)) = n)) (PreH12 : (Permutation values sorted)) (PreH13 : (increasing sorted)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= un)) (PreH17 : (un <= i)) (PreH18 : (CompressionState sorted i un storage)) ,
  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** (int64Array.full input n values)
  ** (int64Array.full a n values)
  ** (int64Array.full vals n storage)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (storage : (List Int)) (a : Int) (vals : Int) (i : Int) (un : Int) ,
forall (PreH1 : (i ≠ (0 : Int))) (PreH2 : (i < n)) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (vals ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH11 : (((@Zlength Int) (sorted)) = n)) (PreH12 : (((@Zlength Int) (storage)) = n)) (PreH13 : (Permutation values sorted)) (PreH14 : (increasing sorted)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= n)) (PreH17 : ((0 : Int) <= un)) (PreH18 : (un <= i)) (PreH19 : (CompressionState sorted i un storage)) ,
  (int64Array.full vals n storage)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** (int64Array.full input n values)
  ** (int64Array.full a n values)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (storage : (List Int)) (a : Int) (vals : Int) (i : Int) (un : Int) ,
forall (PreH1 : (i ≠ (0 : Int))) (PreH2 : (i < n)) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (vals ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH11 : (((@Zlength Int) (sorted)) = n)) (PreH12 : (((@Zlength Int) (storage)) = n)) (PreH13 : (Permutation values sorted)) (PreH14 : (increasing sorted)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= n)) (PreH17 : ((0 : Int) <= un)) (PreH18 : (un <= i)) (PreH19 : (CompressionState sorted i un storage)) ,
  (int64Array.full vals n storage)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** (int64Array.full input n values)
  ** (int64Array.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (storage : (List Int)) (a : Int) (vals : Int) (i : Int) (un : Int) ,
forall (PreH1 : (i = (0 : Int))) (PreH2 : (i < n)) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (vals ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH11 : (((@Zlength Int) (sorted)) = n)) (PreH12 : (((@Zlength Int) (storage)) = n)) (PreH13 : (Permutation values sorted)) (PreH14 : (increasing sorted)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= n)) (PreH17 : ((0 : Int) <= un)) (PreH18 : (un <= i)) (PreH19 : (CompressionState sorted i un storage)) ,
  (int64Array.full vals n ((@replace_Znth Int) (un) ((Znth i storage (0 : Int))) (storage)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** (int64Array.full input n values)
  ** (int64Array.full a n values)
|--
  “ ((un + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (un + 1)) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (storage : (List Int)) (a : Int) (vals : Int) (i : Int) (un : Int) ,
forall (PreH1 : (i = (0 : Int))) (PreH2 : (i < n)) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (vals ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH11 : (((@Zlength Int) (sorted)) = n)) (PreH12 : (((@Zlength Int) (storage)) = n)) (PreH13 : (Permutation values sorted)) (PreH14 : (increasing sorted)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= n)) (PreH17 : ((0 : Int) <= un)) (PreH18 : (un <= i)) (PreH19 : (CompressionState sorted i un storage)) ,
  (int64Array.full vals n ((@replace_Znth Int) (un) ((Znth i storage (0 : Int))) (storage)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** (int64Array.full input n values)
  ** (int64Array.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (storage : (List Int)) (a : Int) (vals : Int) (i : Int) (un : Int) ,
forall (PreH1 : ((Znth i storage (0 : Int)) ≠ (Znth (i - 1) storage (0 : Int)))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : (a ≠ (0 : Int))) (PreH5 : (vals ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (((@Zlength Int) (sorted)) = n)) (PreH13 : (((@Zlength Int) (storage)) = n)) (PreH14 : (Permutation values sorted)) (PreH15 : (increasing sorted)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : ((0 : Int) <= un)) (PreH19 : (un <= i)) (PreH20 : (CompressionState sorted i un storage)) ,
  (int64Array.full vals n ((@replace_Znth Int) (un) ((Znth i storage (0 : Int))) (storage)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** (int64Array.full input n values)
  ** (int64Array.full a n values)
|--
  “ ((un + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (un + 1)) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (storage : (List Int)) (a : Int) (vals : Int) (i : Int) (un : Int) ,
forall (PreH1 : ((Znth i storage (0 : Int)) ≠ (Znth (i - 1) storage (0 : Int)))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : (a ≠ (0 : Int))) (PreH5 : (vals ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (((@Zlength Int) (sorted)) = n)) (PreH13 : (((@Zlength Int) (storage)) = n)) (PreH14 : (Permutation values sorted)) (PreH15 : (increasing sorted)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : ((0 : Int) <= un)) (PreH19 : (un <= i)) (PreH20 : (CompressionState sorted i un storage)) ,
  (int64Array.full vals n ((@replace_Znth Int) (un) ((Znth i storage (0 : Int))) (storage)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** (int64Array.full input n values)
  ** (int64Array.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (storage : (List Int)) (a : Int) (vals : Int) (i : Int) (un : Int) ,
forall (PreH1 : (i = (0 : Int))) (PreH2 : (i < n)) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (vals ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH11 : (((@Zlength Int) (sorted)) = n)) (PreH12 : (((@Zlength Int) (storage)) = n)) (PreH13 : (Permutation values sorted)) (PreH14 : (increasing sorted)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= n)) (PreH17 : ((0 : Int) <= un)) (PreH18 : (un <= i)) (PreH19 : (CompressionState sorted i un storage)) ,
  (int64Array.full vals n ((@replace_Znth Int) (un) ((Znth i storage (0 : Int))) (storage)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "un" ) )) # Int |-> ((un + 1)))
  ** (int64Array.full input n values)
  ** (int64Array.full a n values)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (storage : (List Int)) (a : Int) (vals : Int) (i : Int) (un : Int) ,
forall (PreH1 : (i = (0 : Int))) (PreH2 : (i < n)) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (vals ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH11 : (((@Zlength Int) (sorted)) = n)) (PreH12 : (((@Zlength Int) (storage)) = n)) (PreH13 : (Permutation values sorted)) (PreH14 : (increasing sorted)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= n)) (PreH17 : ((0 : Int) <= un)) (PreH18 : (un <= i)) (PreH19 : (CompressionState sorted i un storage)) ,
  (int64Array.full vals n ((@replace_Znth Int) (un) ((Znth i storage (0 : Int))) (storage)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "un" ) )) # Int |-> ((un + 1)))
  ** (int64Array.full input n values)
  ** (int64Array.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (storage : (List Int)) (a : Int) (vals : Int) (i : Int) (un : Int) ,
forall (PreH1 : ((Znth i storage (0 : Int)) ≠ (Znth (i - 1) storage (0 : Int)))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : (a ≠ (0 : Int))) (PreH5 : (vals ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (((@Zlength Int) (sorted)) = n)) (PreH13 : (((@Zlength Int) (storage)) = n)) (PreH14 : (Permutation values sorted)) (PreH15 : (increasing sorted)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : ((0 : Int) <= un)) (PreH19 : (un <= i)) (PreH20 : (CompressionState sorted i un storage)) ,
  (int64Array.full vals n ((@replace_Znth Int) (un) ((Znth i storage (0 : Int))) (storage)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "un" ) )) # Int |-> ((un + 1)))
  ** (int64Array.full input n values)
  ** (int64Array.full a n values)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (storage : (List Int)) (a : Int) (vals : Int) (i : Int) (un : Int) ,
forall (PreH1 : ((Znth i storage (0 : Int)) ≠ (Znth (i - 1) storage (0 : Int)))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : (a ≠ (0 : Int))) (PreH5 : (vals ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (((@Zlength Int) (sorted)) = n)) (PreH13 : (((@Zlength Int) (storage)) = n)) (PreH14 : (Permutation values sorted)) (PreH15 : (increasing sorted)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : ((0 : Int) <= un)) (PreH19 : (un <= i)) (PreH20 : (CompressionState sorted i un storage)) ,
  (int64Array.full vals n ((@replace_Znth Int) (un) ((Znth i storage (0 : Int))) (storage)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "un" ) )) # Int |-> ((un + 1)))
  ** (int64Array.full input n values)
  ** (int64Array.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (storage : (List Int)) (a : Int) (vals : Int) (i : Int) (un : Int) ,
forall (PreH1 : ((Znth i storage (0 : Int)) = (Znth (i - 1) storage (0 : Int)))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : (a ≠ (0 : Int))) (PreH5 : (vals ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (((@Zlength Int) (sorted)) = n)) (PreH13 : (((@Zlength Int) (storage)) = n)) (PreH14 : (Permutation values sorted)) (PreH15 : (increasing sorted)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : ((0 : Int) <= un)) (PreH19 : (un <= i)) (PreH20 : (CompressionState sorted i un storage)) ,
  (int64Array.full vals n storage)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** (int64Array.full input n values)
  ** (int64Array.full a n values)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (storage : (List Int)) (a : Int) (vals : Int) (i : Int) (un : Int) ,
forall (PreH1 : ((Znth i storage (0 : Int)) = (Znth (i - 1) storage (0 : Int)))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : (a ≠ (0 : Int))) (PreH5 : (vals ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (((@Zlength Int) (sorted)) = n)) (PreH13 : (((@Zlength Int) (storage)) = n)) (PreH14 : (Permutation values sorted)) (PreH15 : (increasing sorted)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : ((0 : Int) <= un)) (PreH19 : (un <= i)) (PreH20 : (CompressionState sorted i un storage)) ,
  (int64Array.full vals n storage)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** (int64Array.full input n values)
  ** (int64Array.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (a : Int) (vals : Int) (un : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (vals ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : (((@Zlength Int) (sorted)) = n)) (PreH13 : (((@Zlength Int) (keys)) = un)) (PreH14 : (((@Zlength Int) (tail)) = (n - un))) (PreH15 : (Permutation values sorted)) (PreH16 : (increasing sorted)) (PreH17 : (UniqueKeys sorted keys)) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** (int64Array.full retval_2 un ((@repeat_Z Int) ((0 : Int)) (un)))
  ** ((( &( "right" ) )) # Ptr |-> (retval_2))
  ** (int64Array.full retval un ((@repeat_Z Int) ((0 : Int)) (un)))
  ** ((( &( "left" ) )) # Ptr |-> (retval))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** (int64Array.full input n values)
  ** (int64Array.full a n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (index : Int) ,
forall (PreH1 : (a ≠ (0 : Int))) (PreH2 : (vals ≠ (0 : Int))) (PreH3 : (left ≠ (0 : Int))) (PreH4 : (right ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (((@Zlength Int) (sorted)) = n)) (PreH15 : (((@Zlength Int) (keys)) = un)) (PreH16 : (((@Zlength Int) (tail)) = (n - un))) (PreH17 : (((@Zlength Int) (left_data)) = un)) (PreH18 : (((@Zlength Int) (right_data)) = un)) (PreH19 : (Permutation values sorted)) (PreH20 : (increasing sorted)) (PreH21 : (UniqueKeys sorted keys)) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH23 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH24 : ((0 : Int) <= index)) (PreH25 : (index < un)) (PreH26 : (KeyAt keys (Znth i values (0 : Int)) index)) (PreH27 : (RightBuildState values i keys right_data)) (PreH28 : (left_data = ((@repeat_Z Int) ((0 : Int)) (un)))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= i)))) ,
  (int64Array.full right un right_data)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "index" ) )) # Int |-> (index))
  ** (int64Array.full input n values)
  ** (int64Array.full a n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)
|--
  “ (((Znth index right_data (0 : Int)) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth index right_data (0 : Int)) + 1)) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (index : Int) ,
forall (PreH1 : (a ≠ (0 : Int))) (PreH2 : (vals ≠ (0 : Int))) (PreH3 : (left ≠ (0 : Int))) (PreH4 : (right ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (((@Zlength Int) (sorted)) = n)) (PreH15 : (((@Zlength Int) (keys)) = un)) (PreH16 : (((@Zlength Int) (tail)) = (n - un))) (PreH17 : (((@Zlength Int) (left_data)) = un)) (PreH18 : (((@Zlength Int) (right_data)) = un)) (PreH19 : (Permutation values sorted)) (PreH20 : (increasing sorted)) (PreH21 : (UniqueKeys sorted keys)) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH23 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH24 : ((0 : Int) <= index)) (PreH25 : (index < un)) (PreH26 : (KeyAt keys (Znth i values (0 : Int)) index)) (PreH27 : (RightBuildState values i keys right_data)) (PreH28 : (left_data = ((@repeat_Z Int) ((0 : Int)) (un)))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= i)))) ,
  (int64Array.full right un right_data)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "index" ) )) # Int |-> (index))
  ** (int64Array.full input n values)
  ** (int64Array.full a n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (index : Int) ,
forall (PreH1 : (a ≠ (0 : Int))) (PreH2 : (vals ≠ (0 : Int))) (PreH3 : (left ≠ (0 : Int))) (PreH4 : (right ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (((@Zlength Int) (sorted)) = n)) (PreH15 : (((@Zlength Int) (keys)) = un)) (PreH16 : (((@Zlength Int) (tail)) = (n - un))) (PreH17 : (((@Zlength Int) (left_data)) = un)) (PreH18 : (((@Zlength Int) (right_data)) = un)) (PreH19 : (Permutation values sorted)) (PreH20 : (increasing sorted)) (PreH21 : (UniqueKeys sorted keys)) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH23 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH24 : ((0 : Int) <= index)) (PreH25 : (index < un)) (PreH26 : (KeyAt keys (Znth i values (0 : Int)) index)) (PreH27 : (RightBuildState values i keys right_data)) (PreH28 : (left_data = ((@repeat_Z Int) ((0 : Int)) (un)))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= i)))) ,
  (int64Array.full right un ((@replace_Znth Int) (index) (((Znth index right_data (0 : Int)) + 1)) (right_data)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full input n values)
  ** (int64Array.full a n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (index : Int) ,
forall (PreH1 : (a ≠ (0 : Int))) (PreH2 : (vals ≠ (0 : Int))) (PreH3 : (left ≠ (0 : Int))) (PreH4 : (right ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (((@Zlength Int) (sorted)) = n)) (PreH15 : (((@Zlength Int) (keys)) = un)) (PreH16 : (((@Zlength Int) (tail)) = (n - un))) (PreH17 : (((@Zlength Int) (left_data)) = un)) (PreH18 : (((@Zlength Int) (right_data)) = un)) (PreH19 : (Permutation values sorted)) (PreH20 : (increasing sorted)) (PreH21 : (UniqueKeys sorted keys)) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH23 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH24 : ((0 : Int) <= index)) (PreH25 : (index < un)) (PreH26 : (KeyAt keys (Znth i values (0 : Int)) index)) (PreH27 : (RightBuildState values i keys right_data)) (PreH28 : (left_data = ((@repeat_Z Int) ((0 : Int)) (un)))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= i)))) ,
  (int64Array.full right un ((@replace_Znth Int) (index) (((Znth index right_data (0 : Int)) + 1)) (right_data)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full input n values)
  ** (int64Array.full a n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (left ≠ (0 : Int))) (PreH5 : (right ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (((@Zlength Int) (sorted)) = n)) (PreH14 : (((@Zlength Int) (keys)) = un)) (PreH15 : (((@Zlength Int) (tail)) = (n - un))) (PreH16 : (((@Zlength Int) (left_data)) = un)) (PreH17 : (((@Zlength Int) (right_data)) = un)) (PreH18 : (Permutation values sorted)) (PreH19 : (increasing sorted)) (PreH20 : (UniqueKeys sorted keys)) (PreH21 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= n)) (PreH25 : (RightBuildState values i keys right_data)) (PreH26 : (left_data = ((@repeat_Z Int) ((0 : Int)) (un)))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= i)))) ,
  ((( &( "ans" ) )) # Int64 |->_)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** (int64Array.full input n values)
  ** (int64Array.full a n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)
  ** (int64Array.full right un right_data)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (left ≠ (0 : Int))) (PreH5 : (right ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (((@Zlength Int) (sorted)) = n)) (PreH14 : (((@Zlength Int) (keys)) = un)) (PreH15 : (((@Zlength Int) (tail)) = (n - un))) (PreH16 : (((@Zlength Int) (left_data)) = un)) (PreH17 : (((@Zlength Int) (right_data)) = un)) (PreH18 : (Permutation values sorted)) (PreH19 : (increasing sorted)) (PreH20 : (UniqueKeys sorted keys)) (PreH21 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= n)) (PreH25 : (RightBuildState values i keys right_data)) (PreH26 : (left_data = ((@repeat_Z Int) ((0 : Int)) (un)))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= i)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "ans" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** (int64Array.full input n values)
  ** (int64Array.full a n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)
  ** (int64Array.full right un right_data)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) ,
forall (PreH1 : (a ≠ (0 : Int))) (PreH2 : (vals ≠ (0 : Int))) (PreH3 : (left ≠ (0 : Int))) (PreH4 : (right ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= ((n * n) * n))) (PreH16 : (((@Zlength Int) (sorted)) = n)) (PreH17 : (((@Zlength Int) (keys)) = un)) (PreH18 : (((@Zlength Int) (tail)) = (n - un))) (PreH19 : (((@Zlength Int) (left_data)) = un)) (PreH20 : (((@Zlength Int) (right_data)) = un)) (PreH21 : (Permutation values sorted)) (PreH22 : (increasing sorted)) (PreH23 : (UniqueKeys sorted keys)) (PreH24 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH26 : ((0 : Int) <= ix)) (PreH27 : (ix < un)) (PreH28 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH29 : (CountingState k values i keys left_data right_data ans)) (PreH30 : (1 <= (Znth ix right_data (0 : Int)))) (PreH31 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH32 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full right un right_data)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
  ** ((( &( "ix" ) )) # Int |-> (ix))
  ** (int64Array.full input n values)
  ** (int64Array.full a n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)
|--
  “ (((Znth ix right_data (0 : Int)) - 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ix right_data (0 : Int)) - 1)) ”

noncomputable def solver_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) ,
forall (PreH1 : (a ≠ (0 : Int))) (PreH2 : (vals ≠ (0 : Int))) (PreH3 : (left ≠ (0 : Int))) (PreH4 : (right ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= ((n * n) * n))) (PreH16 : (((@Zlength Int) (sorted)) = n)) (PreH17 : (((@Zlength Int) (keys)) = un)) (PreH18 : (((@Zlength Int) (tail)) = (n - un))) (PreH19 : (((@Zlength Int) (left_data)) = un)) (PreH20 : (((@Zlength Int) (right_data)) = un)) (PreH21 : (Permutation values sorted)) (PreH22 : (increasing sorted)) (PreH23 : (UniqueKeys sorted keys)) (PreH24 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH26 : ((0 : Int) <= ix)) (PreH27 : (ix < un)) (PreH28 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH29 : (CountingState k values i keys left_data right_data ans)) (PreH30 : (1 <= (Znth ix right_data (0 : Int)))) (PreH31 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH32 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full right un right_data)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
  ** ((( &( "ix" ) )) # Int |-> (ix))
  ** (int64Array.full input n values)
  ** (int64Array.full a n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) ,
forall (PreH1 : (a ≠ (0 : Int))) (PreH2 : (vals ≠ (0 : Int))) (PreH3 : (left ≠ (0 : Int))) (PreH4 : (right ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= ((n * n) * n))) (PreH16 : (((@Zlength Int) (sorted)) = n)) (PreH17 : (((@Zlength Int) (keys)) = un)) (PreH18 : (((@Zlength Int) (tail)) = (n - un))) (PreH19 : (((@Zlength Int) (left_data)) = un)) (PreH20 : (((@Zlength Int) (right_data)) = un)) (PreH21 : (Permutation values sorted)) (PreH22 : (increasing sorted)) (PreH23 : (UniqueKeys sorted keys)) (PreH24 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH26 : ((0 : Int) <= ix)) (PreH27 : (ix < un)) (PreH28 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH29 : (CountingState k values i keys left_data right_data ans)) (PreH30 : (1 <= (Znth ix right_data (0 : Int)))) (PreH31 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH32 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
  ** ((( &( "ix" ) )) # Int |-> (ix))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)
|--
  “ (((Znth i values (0 : Int)) ≠ (-9223372036854775808)) ∨ (k ≠ (-1))) ” &&
  “ (k ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) ,
forall (PreH1 : (a ≠ (0 : Int))) (PreH2 : (vals ≠ (0 : Int))) (PreH3 : (left ≠ (0 : Int))) (PreH4 : (right ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= ((n * n) * n))) (PreH16 : (((@Zlength Int) (sorted)) = n)) (PreH17 : (((@Zlength Int) (keys)) = un)) (PreH18 : (((@Zlength Int) (tail)) = (n - un))) (PreH19 : (((@Zlength Int) (left_data)) = un)) (PreH20 : (((@Zlength Int) (right_data)) = un)) (PreH21 : (Permutation values sorted)) (PreH22 : (increasing sorted)) (PreH23 : (UniqueKeys sorted keys)) (PreH24 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH26 : ((0 : Int) <= ix)) (PreH27 : (ix < un)) (PreH28 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH29 : (CountingState k values i keys left_data right_data ans)) (PreH30 : (1 <= (Znth ix right_data (0 : Int)))) (PreH31 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH32 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
  ** ((( &( "ix" ) )) # Int |-> (ix))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) ,
forall (PreH1 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (left ≠ (0 : Int))) (PreH5 : (right ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= ans)) (PreH16 : (ans <= ((n * n) * n))) (PreH17 : (((@Zlength Int) (sorted)) = n)) (PreH18 : (((@Zlength Int) (keys)) = un)) (PreH19 : (((@Zlength Int) (tail)) = (n - un))) (PreH20 : (((@Zlength Int) (left_data)) = un)) (PreH21 : (((@Zlength Int) (right_data)) = un)) (PreH22 : (Permutation values sorted)) (PreH23 : (increasing sorted)) (PreH24 : (UniqueKeys sorted keys)) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH27 : ((0 : Int) <= ix)) (PreH28 : (ix < un)) (PreH29 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH30 : (CountingState k values i keys left_data right_data ans)) (PreH31 : (1 <= (Znth ix right_data (0 : Int)))) (PreH32 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full a n values)
  ** ((( &( "lo" ) )) # Int64 |->_)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
  ** ((( &( "ix" ) )) # Int |-> (ix))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)
|--
  “ (((Znth i values (0 : Int)) ≠ (-9223372036854775808)) ∨ (k ≠ (-1))) ” &&
  “ (k ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) ,
forall (PreH1 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (left ≠ (0 : Int))) (PreH5 : (right ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= ans)) (PreH16 : (ans <= ((n * n) * n))) (PreH17 : (((@Zlength Int) (sorted)) = n)) (PreH18 : (((@Zlength Int) (keys)) = un)) (PreH19 : (((@Zlength Int) (tail)) = (n - un))) (PreH20 : (((@Zlength Int) (left_data)) = un)) (PreH21 : (((@Zlength Int) (right_data)) = un)) (PreH22 : (Permutation values sorted)) (PreH23 : (increasing sorted)) (PreH24 : (UniqueKeys sorted keys)) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH27 : ((0 : Int) <= ix)) (PreH28 : (ix < un)) (PreH29 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH30 : (CountingState k values i keys left_data right_data ans)) (PreH31 : (1 <= (Znth ix right_data (0 : Int)))) (PreH32 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full a n values)
  ** ((( &( "hi" ) )) # Int64 |->_)
  ** ((( &( "lo" ) )) # Int64 |-> ((Z.quot (Znth i values (0 : Int)) k)))
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
  ** ((( &( "ix" ) )) # Int |-> (ix))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)
|--
  “ (((Znth i values (0 : Int)) * k) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth i values (0 : Int)) * k)) ”

noncomputable def solver_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) = ((Znth i values (0 : Int)) * k))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH4 : (retval < un)) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH11 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH12 : (a ≠ (0 : Int))) (PreH13 : (vals ≠ (0 : Int))) (PreH14 : (left ≠ (0 : Int))) (PreH15 : (right ≠ (0 : Int))) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (((@Zlength Int) (sorted)) = n)) (PreH28 : (((@Zlength Int) (keys)) = un)) (PreH29 : (((@Zlength Int) (tail)) = (n - un))) (PreH30 : (((@Zlength Int) (left_data)) = un)) (PreH31 : (((@Zlength Int) (right_data)) = un)) (PreH32 : (Permutation values sorted)) (PreH33 : (increasing sorted)) (PreH34 : (UniqueKeys sorted keys)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH37 : ((0 : Int) <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH40 : (CountingState k values i keys left_data right_data ans)) (PreH41 : (1 <= (Znth ix right_data (0 : Int)))) (PreH42 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.full left un left_data)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** ((( &( "ri" ) )) # Int |-> (retval_2))
  ** ((( &( "li" ) )) # Int |-> (retval))
  ** (int64Array.full a n values)
  ** ((( &( "hi" ) )) # Int64 |-> (((Znth i values (0 : Int)) * k)))
  ** ((( &( "lo" ) )) # Int64 |-> ((Z.quot (Znth i values (0 : Int)) k)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
  ** ((( &( "ix" ) )) # Int |-> (ix))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
|--
  “ ((ans + ((Znth retval left_data (0 : Int)) * (Znth retval_2 ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int)))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (ans + ((Znth retval left_data (0 : Int)) * (Znth retval_2 ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int))))) ”
) ∨
(
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) = ((Znth i values (0 : Int)) * k))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH4 : (retval < un)) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH11 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH12 : (a ≠ (0 : Int))) (PreH13 : (vals ≠ (0 : Int))) (PreH14 : (left ≠ (0 : Int))) (PreH15 : (right ≠ (0 : Int))) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (((@Zlength Int) (sorted)) = n)) (PreH28 : (((@Zlength Int) (keys)) = un)) (PreH29 : (((@Zlength Int) (tail)) = (n - un))) (PreH30 : (((@Zlength Int) (left_data)) = un)) (PreH31 : (((@Zlength Int) (right_data)) = un)) (PreH32 : (Permutation values sorted)) (PreH33 : (increasing sorted)) (PreH34 : (UniqueKeys sorted keys)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH37 : ((0 : Int) <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH40 : (CountingState k values i keys left_data right_data ans)) (PreH41 : (1 <= (Znth ix right_data (0 : Int)))) (PreH42 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.full left un left_data)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** ((( &( "ri" ) )) # Int |-> (retval_2))
  ** ((( &( "li" ) )) # Int |-> (retval))
  ** (int64Array.full a n values)
  ** ((( &( "hi" ) )) # Int64 |-> (((Znth i values (0 : Int)) * k)))
  ** ((( &( "lo" ) )) # Int64 |-> ((Z.quot (Znth i values (0 : Int)) k)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
  ** ((( &( "ix" ) )) # Int |-> (ix))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
|--
  “ ((ans + ((Znth retval left_data (0 : Int)) * (Znth retval_2 ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int)))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (ans + ((Znth retval left_data (0 : Int)) * (Znth retval_2 ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int))))) ”
)

noncomputable def solver_safety_wit_32_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) = ((Znth i values (0 : Int)) * k))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH4 : (retval < un)) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH11 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH12 : (a ≠ (0 : Int))) (PreH13 : (vals ≠ (0 : Int))) (PreH14 : (left ≠ (0 : Int))) (PreH15 : (right ≠ (0 : Int))) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (((@Zlength Int) (sorted)) = n)) (PreH28 : (((@Zlength Int) (keys)) = un)) (PreH29 : (((@Zlength Int) (tail)) = (n - un))) (PreH30 : (((@Zlength Int) (left_data)) = un)) (PreH31 : (((@Zlength Int) (right_data)) = un)) (PreH32 : (Permutation values sorted)) (PreH33 : (increasing sorted)) (PreH34 : (UniqueKeys sorted keys)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH37 : ((0 : Int) <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH40 : (CountingState k values i keys left_data right_data ans)) (PreH41 : (1 <= (Znth ix right_data (0 : Int)))) (PreH42 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.full left un left_data)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** ((( &( "ri" ) )) # Int |-> (retval_2))
  ** ((( &( "li" ) )) # Int |-> (retval))
  ** (int64Array.full a n values)
  ** ((( &( "hi" ) )) # Int64 |-> (((Znth i values (0 : Int)) * k)))
  ** ((( &( "lo" ) )) # Int64 |-> ((Z.quot (Znth i values (0 : Int)) k)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
  ** ((( &( "ix" ) )) # Int |-> (ix))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
|--
  “ ((ans + ((Znth retval left_data (0 : Int)) * (Znth retval_2 ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int)))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_32_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) = ((Znth i values (0 : Int)) * k))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH4 : (retval < un)) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH11 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH12 : (a ≠ (0 : Int))) (PreH13 : (vals ≠ (0 : Int))) (PreH14 : (left ≠ (0 : Int))) (PreH15 : (right ≠ (0 : Int))) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (((@Zlength Int) (sorted)) = n)) (PreH28 : (((@Zlength Int) (keys)) = un)) (PreH29 : (((@Zlength Int) (tail)) = (n - un))) (PreH30 : (((@Zlength Int) (left_data)) = un)) (PreH31 : (((@Zlength Int) (right_data)) = un)) (PreH32 : (Permutation values sorted)) (PreH33 : (increasing sorted)) (PreH34 : (UniqueKeys sorted keys)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH37 : ((0 : Int) <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH40 : (CountingState k values i keys left_data right_data ans)) (PreH41 : (1 <= (Znth ix right_data (0 : Int)))) (PreH42 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.full left un left_data)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** ((( &( "ri" ) )) # Int |-> (retval_2))
  ** ((( &( "li" ) )) # Int |-> (retval))
  ** (int64Array.full a n values)
  ** ((( &( "hi" ) )) # Int64 |-> (((Znth i values (0 : Int)) * k)))
  ** ((( &( "lo" ) )) # Int64 |-> ((Z.quot (Znth i values (0 : Int)) k)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
  ** ((( &( "ix" ) )) # Int |-> (ix))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
|--
  “ ((-9223372036854775808) <= (ans + ((Znth retval left_data (0 : Int)) * (Znth retval_2 ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int))))) ”

noncomputable def solver_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) = ((Znth i values (0 : Int)) * k))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH4 : (retval < un)) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH11 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH12 : (a ≠ (0 : Int))) (PreH13 : (vals ≠ (0 : Int))) (PreH14 : (left ≠ (0 : Int))) (PreH15 : (right ≠ (0 : Int))) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (((@Zlength Int) (sorted)) = n)) (PreH28 : (((@Zlength Int) (keys)) = un)) (PreH29 : (((@Zlength Int) (tail)) = (n - un))) (PreH30 : (((@Zlength Int) (left_data)) = un)) (PreH31 : (((@Zlength Int) (right_data)) = un)) (PreH32 : (Permutation values sorted)) (PreH33 : (increasing sorted)) (PreH34 : (UniqueKeys sorted keys)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH37 : ((0 : Int) <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH40 : (CountingState k values i keys left_data right_data ans)) (PreH41 : (1 <= (Znth ix right_data (0 : Int)))) (PreH42 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.full left un left_data)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** ((( &( "ri" ) )) # Int |-> (retval_2))
  ** ((( &( "li" ) )) # Int |-> (retval))
  ** (int64Array.full a n values)
  ** ((( &( "hi" ) )) # Int64 |-> (((Znth i values (0 : Int)) * k)))
  ** ((( &( "lo" ) )) # Int64 |-> ((Z.quot (Znth i values (0 : Int)) k)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
  ** ((( &( "ix" ) )) # Int |-> (ix))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
|--
  “ (((Znth retval left_data (0 : Int)) * (Znth retval_2 ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth retval left_data (0 : Int)) * (Znth retval_2 ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int)))) ”
) ∨
(
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) = ((Znth i values (0 : Int)) * k))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH4 : (retval < un)) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH11 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH12 : (a ≠ (0 : Int))) (PreH13 : (vals ≠ (0 : Int))) (PreH14 : (left ≠ (0 : Int))) (PreH15 : (right ≠ (0 : Int))) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (((@Zlength Int) (sorted)) = n)) (PreH28 : (((@Zlength Int) (keys)) = un)) (PreH29 : (((@Zlength Int) (tail)) = (n - un))) (PreH30 : (((@Zlength Int) (left_data)) = un)) (PreH31 : (((@Zlength Int) (right_data)) = un)) (PreH32 : (Permutation values sorted)) (PreH33 : (increasing sorted)) (PreH34 : (UniqueKeys sorted keys)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH37 : ((0 : Int) <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH40 : (CountingState k values i keys left_data right_data ans)) (PreH41 : (1 <= (Znth ix right_data (0 : Int)))) (PreH42 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.full left un left_data)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** ((( &( "ri" ) )) # Int |-> (retval_2))
  ** ((( &( "li" ) )) # Int |-> (retval))
  ** (int64Array.full a n values)
  ** ((( &( "hi" ) )) # Int64 |-> (((Znth i values (0 : Int)) * k)))
  ** ((( &( "lo" ) )) # Int64 |-> ((Z.quot (Znth i values (0 : Int)) k)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
  ** ((( &( "ix" ) )) # Int |-> (ix))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
|--
  “ (((Znth retval left_data (0 : Int)) * (Znth retval_2 ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth retval left_data (0 : Int)) * (Znth retval_2 ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int)))) ”
)

noncomputable def solver_safety_wit_33_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) = ((Znth i values (0 : Int)) * k))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH4 : (retval < un)) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH11 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH12 : (a ≠ (0 : Int))) (PreH13 : (vals ≠ (0 : Int))) (PreH14 : (left ≠ (0 : Int))) (PreH15 : (right ≠ (0 : Int))) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (((@Zlength Int) (sorted)) = n)) (PreH28 : (((@Zlength Int) (keys)) = un)) (PreH29 : (((@Zlength Int) (tail)) = (n - un))) (PreH30 : (((@Zlength Int) (left_data)) = un)) (PreH31 : (((@Zlength Int) (right_data)) = un)) (PreH32 : (Permutation values sorted)) (PreH33 : (increasing sorted)) (PreH34 : (UniqueKeys sorted keys)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH37 : ((0 : Int) <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH40 : (CountingState k values i keys left_data right_data ans)) (PreH41 : (1 <= (Znth ix right_data (0 : Int)))) (PreH42 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.full left un left_data)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** ((( &( "ri" ) )) # Int |-> (retval_2))
  ** ((( &( "li" ) )) # Int |-> (retval))
  ** (int64Array.full a n values)
  ** ((( &( "hi" ) )) # Int64 |-> (((Znth i values (0 : Int)) * k)))
  ** ((( &( "lo" ) )) # Int64 |-> ((Z.quot (Znth i values (0 : Int)) k)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
  ** ((( &( "ix" ) )) # Int |-> (ix))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
|--
  “ (((Znth retval left_data (0 : Int)) * (Znth retval_2 ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_33_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) = ((Znth i values (0 : Int)) * k))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH4 : (retval < un)) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH11 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH12 : (a ≠ (0 : Int))) (PreH13 : (vals ≠ (0 : Int))) (PreH14 : (left ≠ (0 : Int))) (PreH15 : (right ≠ (0 : Int))) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (((@Zlength Int) (sorted)) = n)) (PreH28 : (((@Zlength Int) (keys)) = un)) (PreH29 : (((@Zlength Int) (tail)) = (n - un))) (PreH30 : (((@Zlength Int) (left_data)) = un)) (PreH31 : (((@Zlength Int) (right_data)) = un)) (PreH32 : (Permutation values sorted)) (PreH33 : (increasing sorted)) (PreH34 : (UniqueKeys sorted keys)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH37 : ((0 : Int) <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH40 : (CountingState k values i keys left_data right_data ans)) (PreH41 : (1 <= (Znth ix right_data (0 : Int)))) (PreH42 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.full left un left_data)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** ((( &( "ri" ) )) # Int |-> (retval_2))
  ** ((( &( "li" ) )) # Int |-> (retval))
  ** (int64Array.full a n values)
  ** ((( &( "hi" ) )) # Int64 |-> (((Znth i values (0 : Int)) * k)))
  ** ((( &( "lo" ) )) # Int64 |-> ((Z.quot (Znth i values (0 : Int)) k)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
  ** ((( &( "ix" ) )) # Int |-> (ix))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
|--
  “ ((-9223372036854775808) <= ((Znth retval left_data (0 : Int)) * (Znth retval_2 ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int)))) ”

noncomputable def solver_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) = ((Znth i values (0 : Int)) * k))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH4 : (retval < un)) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH11 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH12 : (a ≠ (0 : Int))) (PreH13 : (vals ≠ (0 : Int))) (PreH14 : (left ≠ (0 : Int))) (PreH15 : (right ≠ (0 : Int))) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (((@Zlength Int) (sorted)) = n)) (PreH28 : (((@Zlength Int) (keys)) = un)) (PreH29 : (((@Zlength Int) (tail)) = (n - un))) (PreH30 : (((@Zlength Int) (left_data)) = un)) (PreH31 : (((@Zlength Int) (right_data)) = un)) (PreH32 : (Permutation values sorted)) (PreH33 : (increasing sorted)) (PreH34 : (UniqueKeys sorted keys)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH37 : ((0 : Int) <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH40 : (CountingState k values i keys left_data right_data ans)) (PreH41 : (1 <= (Znth ix right_data (0 : Int)))) (PreH42 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full left un left_data)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> ((ans + ((Znth retval left_data (0 : Int)) * (Znth retval_2 ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int))))))
  ** ((( &( "ix" ) )) # Int |-> (ix))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
|--
  “ (((Znth ix left_data (0 : Int)) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ix left_data (0 : Int)) + 1)) ”

noncomputable def solver_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) = ((Znth i values (0 : Int)) * k))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH4 : (retval < un)) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH11 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH12 : (a ≠ (0 : Int))) (PreH13 : (vals ≠ (0 : Int))) (PreH14 : (left ≠ (0 : Int))) (PreH15 : (right ≠ (0 : Int))) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (((@Zlength Int) (sorted)) = n)) (PreH28 : (((@Zlength Int) (keys)) = un)) (PreH29 : (((@Zlength Int) (tail)) = (n - un))) (PreH30 : (((@Zlength Int) (left_data)) = un)) (PreH31 : (((@Zlength Int) (right_data)) = un)) (PreH32 : (Permutation values sorted)) (PreH33 : (increasing sorted)) (PreH34 : (UniqueKeys sorted keys)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH37 : ((0 : Int) <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH40 : (CountingState k values i keys left_data right_data ans)) (PreH41 : (1 <= (Znth ix right_data (0 : Int)))) (PreH42 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full left un left_data)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> ((ans + ((Znth retval left_data (0 : Int)) * (Znth retval_2 ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int))))))
  ** ((( &( "ix" ) )) # Int |-> (ix))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 >= un)) (PreH2 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH3 : (retval < un)) (PreH4 : ((0 : Int) <= retval_2)) (PreH5 : (retval_2 <= un)) (PreH6 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH7 : ((0 : Int) <= retval)) (PreH8 : (retval <= un)) (PreH9 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH10 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH11 : (a ≠ (0 : Int))) (PreH12 : (vals ≠ (0 : Int))) (PreH13 : (left ≠ (0 : Int))) (PreH14 : (right ≠ (0 : Int))) (PreH15 : (n = ((@Zlength Int) (values)))) (PreH16 : (1 <= k)) (PreH17 : (k <= 200000)) (PreH18 : (1 <= n)) (PreH19 : (n <= 200000)) (PreH20 : (1 <= un)) (PreH21 : (un <= n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i < n)) (PreH24 : ((0 : Int) <= ans)) (PreH25 : (ans <= ((n * n) * n))) (PreH26 : (((@Zlength Int) (sorted)) = n)) (PreH27 : (((@Zlength Int) (keys)) = un)) (PreH28 : (((@Zlength Int) (tail)) = (n - un))) (PreH29 : (((@Zlength Int) (left_data)) = un)) (PreH30 : (((@Zlength Int) (right_data)) = un)) (PreH31 : (Permutation values sorted)) (PreH32 : (increasing sorted)) (PreH33 : (UniqueKeys sorted keys)) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH36 : ((0 : Int) <= ix)) (PreH37 : (ix < un)) (PreH38 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH39 : (CountingState k values i keys left_data right_data ans)) (PreH40 : (1 <= (Znth ix right_data (0 : Int)))) (PreH41 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH42 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full left un left_data)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
  ** ((( &( "ix" ) )) # Int |-> (ix))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
|--
  “ (((Znth ix left_data (0 : Int)) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ix left_data (0 : Int)) + 1)) ”

noncomputable def solver_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 >= un)) (PreH2 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH3 : (retval < un)) (PreH4 : ((0 : Int) <= retval_2)) (PreH5 : (retval_2 <= un)) (PreH6 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH7 : ((0 : Int) <= retval)) (PreH8 : (retval <= un)) (PreH9 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH10 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH11 : (a ≠ (0 : Int))) (PreH12 : (vals ≠ (0 : Int))) (PreH13 : (left ≠ (0 : Int))) (PreH14 : (right ≠ (0 : Int))) (PreH15 : (n = ((@Zlength Int) (values)))) (PreH16 : (1 <= k)) (PreH17 : (k <= 200000)) (PreH18 : (1 <= n)) (PreH19 : (n <= 200000)) (PreH20 : (1 <= un)) (PreH21 : (un <= n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i < n)) (PreH24 : ((0 : Int) <= ans)) (PreH25 : (ans <= ((n * n) * n))) (PreH26 : (((@Zlength Int) (sorted)) = n)) (PreH27 : (((@Zlength Int) (keys)) = un)) (PreH28 : (((@Zlength Int) (tail)) = (n - un))) (PreH29 : (((@Zlength Int) (left_data)) = un)) (PreH30 : (((@Zlength Int) (right_data)) = un)) (PreH31 : (Permutation values sorted)) (PreH32 : (increasing sorted)) (PreH33 : (UniqueKeys sorted keys)) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH36 : ((0 : Int) <= ix)) (PreH37 : (ix < un)) (PreH38 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH39 : (CountingState k values i keys left_data right_data ans)) (PreH40 : (1 <= (Znth ix right_data (0 : Int)))) (PreH41 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH42 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full left un left_data)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
  ** ((( &( "ix" ) )) # Int |-> (ix))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval >= un)) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 <= un)) (PreH4 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH5 : ((0 : Int) <= retval)) (PreH6 : (retval <= un)) (PreH7 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH8 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH9 : (a ≠ (0 : Int))) (PreH10 : (vals ≠ (0 : Int))) (PreH11 : (left ≠ (0 : Int))) (PreH12 : (right ≠ (0 : Int))) (PreH13 : (n = ((@Zlength Int) (values)))) (PreH14 : (1 <= k)) (PreH15 : (k <= 200000)) (PreH16 : (1 <= n)) (PreH17 : (n <= 200000)) (PreH18 : (1 <= un)) (PreH19 : (un <= n)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < n)) (PreH22 : ((0 : Int) <= ans)) (PreH23 : (ans <= ((n * n) * n))) (PreH24 : (((@Zlength Int) (sorted)) = n)) (PreH25 : (((@Zlength Int) (keys)) = un)) (PreH26 : (((@Zlength Int) (tail)) = (n - un))) (PreH27 : (((@Zlength Int) (left_data)) = un)) (PreH28 : (((@Zlength Int) (right_data)) = un)) (PreH29 : (Permutation values sorted)) (PreH30 : (increasing sorted)) (PreH31 : (UniqueKeys sorted keys)) (PreH32 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH34 : ((0 : Int) <= ix)) (PreH35 : (ix < un)) (PreH36 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH37 : (CountingState k values i keys left_data right_data ans)) (PreH38 : (1 <= (Znth ix right_data (0 : Int)))) (PreH39 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH40 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full left un left_data)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
  ** ((( &( "ix" ) )) # Int |-> (ix))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
|--
  “ (((Znth ix left_data (0 : Int)) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ix left_data (0 : Int)) + 1)) ”

noncomputable def solver_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval >= un)) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 <= un)) (PreH4 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH5 : ((0 : Int) <= retval)) (PreH6 : (retval <= un)) (PreH7 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH8 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH9 : (a ≠ (0 : Int))) (PreH10 : (vals ≠ (0 : Int))) (PreH11 : (left ≠ (0 : Int))) (PreH12 : (right ≠ (0 : Int))) (PreH13 : (n = ((@Zlength Int) (values)))) (PreH14 : (1 <= k)) (PreH15 : (k <= 200000)) (PreH16 : (1 <= n)) (PreH17 : (n <= 200000)) (PreH18 : (1 <= un)) (PreH19 : (un <= n)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < n)) (PreH22 : ((0 : Int) <= ans)) (PreH23 : (ans <= ((n * n) * n))) (PreH24 : (((@Zlength Int) (sorted)) = n)) (PreH25 : (((@Zlength Int) (keys)) = un)) (PreH26 : (((@Zlength Int) (tail)) = (n - un))) (PreH27 : (((@Zlength Int) (left_data)) = un)) (PreH28 : (((@Zlength Int) (right_data)) = un)) (PreH29 : (Permutation values sorted)) (PreH30 : (increasing sorted)) (PreH31 : (UniqueKeys sorted keys)) (PreH32 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH34 : ((0 : Int) <= ix)) (PreH35 : (ix < un)) (PreH36 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH37 : (CountingState k values i keys left_data right_data ans)) (PreH38 : (1 <= (Znth ix right_data (0 : Int)))) (PreH39 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH40 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full left un left_data)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
  ** ((( &( "ix" ) )) # Int |-> (ix))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval - (0 : Int)) keys (0 : Int)) ≠ (Z.quot (Znth i values (0 : Int)) k))) (PreH2 : (retval < un)) (PreH3 : ((0 : Int) <= retval_2)) (PreH4 : (retval_2 <= un)) (PreH5 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval <= un)) (PreH8 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH9 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH10 : (a ≠ (0 : Int))) (PreH11 : (vals ≠ (0 : Int))) (PreH12 : (left ≠ (0 : Int))) (PreH13 : (right ≠ (0 : Int))) (PreH14 : (n = ((@Zlength Int) (values)))) (PreH15 : (1 <= k)) (PreH16 : (k <= 200000)) (PreH17 : (1 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (1 <= un)) (PreH20 : (un <= n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < n)) (PreH23 : ((0 : Int) <= ans)) (PreH24 : (ans <= ((n * n) * n))) (PreH25 : (((@Zlength Int) (sorted)) = n)) (PreH26 : (((@Zlength Int) (keys)) = un)) (PreH27 : (((@Zlength Int) (tail)) = (n - un))) (PreH28 : (((@Zlength Int) (left_data)) = un)) (PreH29 : (((@Zlength Int) (right_data)) = un)) (PreH30 : (Permutation values sorted)) (PreH31 : (increasing sorted)) (PreH32 : (UniqueKeys sorted keys)) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH35 : ((0 : Int) <= ix)) (PreH36 : (ix < un)) (PreH37 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH38 : (CountingState k values i keys left_data right_data ans)) (PreH39 : (1 <= (Znth ix right_data (0 : Int)))) (PreH40 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH42 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full left un left_data)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
  ** ((( &( "ix" ) )) # Int |-> (ix))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
|--
  “ (((Znth ix left_data (0 : Int)) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ix left_data (0 : Int)) + 1)) ”

noncomputable def solver_safety_wit_41 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval - (0 : Int)) keys (0 : Int)) ≠ (Z.quot (Znth i values (0 : Int)) k))) (PreH2 : (retval < un)) (PreH3 : ((0 : Int) <= retval_2)) (PreH4 : (retval_2 <= un)) (PreH5 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval <= un)) (PreH8 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH9 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH10 : (a ≠ (0 : Int))) (PreH11 : (vals ≠ (0 : Int))) (PreH12 : (left ≠ (0 : Int))) (PreH13 : (right ≠ (0 : Int))) (PreH14 : (n = ((@Zlength Int) (values)))) (PreH15 : (1 <= k)) (PreH16 : (k <= 200000)) (PreH17 : (1 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (1 <= un)) (PreH20 : (un <= n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < n)) (PreH23 : ((0 : Int) <= ans)) (PreH24 : (ans <= ((n * n) * n))) (PreH25 : (((@Zlength Int) (sorted)) = n)) (PreH26 : (((@Zlength Int) (keys)) = un)) (PreH27 : (((@Zlength Int) (tail)) = (n - un))) (PreH28 : (((@Zlength Int) (left_data)) = un)) (PreH29 : (((@Zlength Int) (right_data)) = un)) (PreH30 : (Permutation values sorted)) (PreH31 : (increasing sorted)) (PreH32 : (UniqueKeys sorted keys)) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH35 : ((0 : Int) <= ix)) (PreH36 : (ix < un)) (PreH37 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH38 : (CountingState k values i keys left_data right_data ans)) (PreH39 : (1 <= (Znth ix right_data (0 : Int)))) (PreH40 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH42 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full left un left_data)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
  ** ((( &( "ix" ) )) # Int |-> (ix))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_42 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) ≠ ((Znth i values (0 : Int)) * k))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH4 : (retval < un)) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH11 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH12 : (a ≠ (0 : Int))) (PreH13 : (vals ≠ (0 : Int))) (PreH14 : (left ≠ (0 : Int))) (PreH15 : (right ≠ (0 : Int))) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (((@Zlength Int) (sorted)) = n)) (PreH28 : (((@Zlength Int) (keys)) = un)) (PreH29 : (((@Zlength Int) (tail)) = (n - un))) (PreH30 : (((@Zlength Int) (left_data)) = un)) (PreH31 : (((@Zlength Int) (right_data)) = un)) (PreH32 : (Permutation values sorted)) (PreH33 : (increasing sorted)) (PreH34 : (UniqueKeys sorted keys)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH37 : ((0 : Int) <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH40 : (CountingState k values i keys left_data right_data ans)) (PreH41 : (1 <= (Znth ix right_data (0 : Int)))) (PreH42 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full left un left_data)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
  ** ((( &( "ix" ) )) # Int |-> (ix))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
|--
  “ (((Znth ix left_data (0 : Int)) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ix left_data (0 : Int)) + 1)) ”

noncomputable def solver_safety_wit_43 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) ≠ ((Znth i values (0 : Int)) * k))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH4 : (retval < un)) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH11 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH12 : (a ≠ (0 : Int))) (PreH13 : (vals ≠ (0 : Int))) (PreH14 : (left ≠ (0 : Int))) (PreH15 : (right ≠ (0 : Int))) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (((@Zlength Int) (sorted)) = n)) (PreH28 : (((@Zlength Int) (keys)) = un)) (PreH29 : (((@Zlength Int) (tail)) = (n - un))) (PreH30 : (((@Zlength Int) (left_data)) = un)) (PreH31 : (((@Zlength Int) (right_data)) = un)) (PreH32 : (Permutation values sorted)) (PreH33 : (increasing sorted)) (PreH34 : (UniqueKeys sorted keys)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH37 : ((0 : Int) <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH40 : (CountingState k values i keys left_data right_data ans)) (PreH41 : (1 <= (Znth ix right_data (0 : Int)))) (PreH42 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full left un left_data)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
  ** ((( &( "ix" ) )) # Int |-> (ix))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_44 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) ,
forall (PreH1 : ((Z.rem (Znth i values (0 : Int)) k) ≠ (0 : Int))) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (left ≠ (0 : Int))) (PreH5 : (right ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= ans)) (PreH16 : (ans <= ((n * n) * n))) (PreH17 : (((@Zlength Int) (sorted)) = n)) (PreH18 : (((@Zlength Int) (keys)) = un)) (PreH19 : (((@Zlength Int) (tail)) = (n - un))) (PreH20 : (((@Zlength Int) (left_data)) = un)) (PreH21 : (((@Zlength Int) (right_data)) = un)) (PreH22 : (Permutation values sorted)) (PreH23 : (increasing sorted)) (PreH24 : (UniqueKeys sorted keys)) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH27 : ((0 : Int) <= ix)) (PreH28 : (ix < un)) (PreH29 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH30 : (CountingState k values i keys left_data right_data ans)) (PreH31 : (1 <= (Znth ix right_data (0 : Int)))) (PreH32 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full left un left_data)
  ** (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
  ** ((( &( "ix" ) )) # Int |-> (ix))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
|--
  “ (((Znth ix left_data (0 : Int)) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ix left_data (0 : Int)) + 1)) ”

noncomputable def solver_safety_wit_45 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) ,
forall (PreH1 : ((Z.rem (Znth i values (0 : Int)) k) ≠ (0 : Int))) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (left ≠ (0 : Int))) (PreH5 : (right ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= ans)) (PreH16 : (ans <= ((n * n) * n))) (PreH17 : (((@Zlength Int) (sorted)) = n)) (PreH18 : (((@Zlength Int) (keys)) = un)) (PreH19 : (((@Zlength Int) (tail)) = (n - un))) (PreH20 : (((@Zlength Int) (left_data)) = un)) (PreH21 : (((@Zlength Int) (right_data)) = un)) (PreH22 : (Permutation values sorted)) (PreH23 : (increasing sorted)) (PreH24 : (UniqueKeys sorted keys)) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH27 : ((0 : Int) <= ix)) (PreH28 : (ix < un)) (PreH29 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH30 : (CountingState k values i keys left_data right_data ans)) (PreH31 : (1 <= (Znth ix right_data (0 : Int)))) (PreH32 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full left un left_data)
  ** (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
  ** ((( &( "ix" ) )) # Int |-> (ix))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_46 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) = ((Znth i values (0 : Int)) * k))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH4 : (retval < un)) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH11 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH12 : (a ≠ (0 : Int))) (PreH13 : (vals ≠ (0 : Int))) (PreH14 : (left ≠ (0 : Int))) (PreH15 : (right ≠ (0 : Int))) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (((@Zlength Int) (sorted)) = n)) (PreH28 : (((@Zlength Int) (keys)) = un)) (PreH29 : (((@Zlength Int) (tail)) = (n - un))) (PreH30 : (((@Zlength Int) (left_data)) = un)) (PreH31 : (((@Zlength Int) (right_data)) = un)) (PreH32 : (Permutation values sorted)) (PreH33 : (increasing sorted)) (PreH34 : (UniqueKeys sorted keys)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH37 : ((0 : Int) <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH40 : (CountingState k values i keys left_data right_data ans)) (PreH41 : (1 <= (Znth ix right_data (0 : Int)))) (PreH42 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full left un ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)))
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> ((ans + ((Znth retval left_data (0 : Int)) * (Znth retval_2 ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int))))))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_47 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) = ((Znth i values (0 : Int)) * k))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH4 : (retval < un)) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH11 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH12 : (a ≠ (0 : Int))) (PreH13 : (vals ≠ (0 : Int))) (PreH14 : (left ≠ (0 : Int))) (PreH15 : (right ≠ (0 : Int))) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (((@Zlength Int) (sorted)) = n)) (PreH28 : (((@Zlength Int) (keys)) = un)) (PreH29 : (((@Zlength Int) (tail)) = (n - un))) (PreH30 : (((@Zlength Int) (left_data)) = un)) (PreH31 : (((@Zlength Int) (right_data)) = un)) (PreH32 : (Permutation values sorted)) (PreH33 : (increasing sorted)) (PreH34 : (UniqueKeys sorted keys)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH37 : ((0 : Int) <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH40 : (CountingState k values i keys left_data right_data ans)) (PreH41 : (1 <= (Znth ix right_data (0 : Int)))) (PreH42 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full left un ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)))
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> ((ans + ((Znth retval left_data (0 : Int)) * (Znth retval_2 ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int))))))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_48 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 >= un)) (PreH2 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH3 : (retval < un)) (PreH4 : ((0 : Int) <= retval_2)) (PreH5 : (retval_2 <= un)) (PreH6 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH7 : ((0 : Int) <= retval)) (PreH8 : (retval <= un)) (PreH9 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH10 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH11 : (a ≠ (0 : Int))) (PreH12 : (vals ≠ (0 : Int))) (PreH13 : (left ≠ (0 : Int))) (PreH14 : (right ≠ (0 : Int))) (PreH15 : (n = ((@Zlength Int) (values)))) (PreH16 : (1 <= k)) (PreH17 : (k <= 200000)) (PreH18 : (1 <= n)) (PreH19 : (n <= 200000)) (PreH20 : (1 <= un)) (PreH21 : (un <= n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i < n)) (PreH24 : ((0 : Int) <= ans)) (PreH25 : (ans <= ((n * n) * n))) (PreH26 : (((@Zlength Int) (sorted)) = n)) (PreH27 : (((@Zlength Int) (keys)) = un)) (PreH28 : (((@Zlength Int) (tail)) = (n - un))) (PreH29 : (((@Zlength Int) (left_data)) = un)) (PreH30 : (((@Zlength Int) (right_data)) = un)) (PreH31 : (Permutation values sorted)) (PreH32 : (increasing sorted)) (PreH33 : (UniqueKeys sorted keys)) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH36 : ((0 : Int) <= ix)) (PreH37 : (ix < un)) (PreH38 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH39 : (CountingState k values i keys left_data right_data ans)) (PreH40 : (1 <= (Znth ix right_data (0 : Int)))) (PreH41 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH42 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full left un ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)))
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_49 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 >= un)) (PreH2 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH3 : (retval < un)) (PreH4 : ((0 : Int) <= retval_2)) (PreH5 : (retval_2 <= un)) (PreH6 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH7 : ((0 : Int) <= retval)) (PreH8 : (retval <= un)) (PreH9 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH10 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH11 : (a ≠ (0 : Int))) (PreH12 : (vals ≠ (0 : Int))) (PreH13 : (left ≠ (0 : Int))) (PreH14 : (right ≠ (0 : Int))) (PreH15 : (n = ((@Zlength Int) (values)))) (PreH16 : (1 <= k)) (PreH17 : (k <= 200000)) (PreH18 : (1 <= n)) (PreH19 : (n <= 200000)) (PreH20 : (1 <= un)) (PreH21 : (un <= n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i < n)) (PreH24 : ((0 : Int) <= ans)) (PreH25 : (ans <= ((n * n) * n))) (PreH26 : (((@Zlength Int) (sorted)) = n)) (PreH27 : (((@Zlength Int) (keys)) = un)) (PreH28 : (((@Zlength Int) (tail)) = (n - un))) (PreH29 : (((@Zlength Int) (left_data)) = un)) (PreH30 : (((@Zlength Int) (right_data)) = un)) (PreH31 : (Permutation values sorted)) (PreH32 : (increasing sorted)) (PreH33 : (UniqueKeys sorted keys)) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH36 : ((0 : Int) <= ix)) (PreH37 : (ix < un)) (PreH38 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH39 : (CountingState k values i keys left_data right_data ans)) (PreH40 : (1 <= (Znth ix right_data (0 : Int)))) (PreH41 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH42 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full left un ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)))
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_50 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval >= un)) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 <= un)) (PreH4 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH5 : ((0 : Int) <= retval)) (PreH6 : (retval <= un)) (PreH7 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH8 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH9 : (a ≠ (0 : Int))) (PreH10 : (vals ≠ (0 : Int))) (PreH11 : (left ≠ (0 : Int))) (PreH12 : (right ≠ (0 : Int))) (PreH13 : (n = ((@Zlength Int) (values)))) (PreH14 : (1 <= k)) (PreH15 : (k <= 200000)) (PreH16 : (1 <= n)) (PreH17 : (n <= 200000)) (PreH18 : (1 <= un)) (PreH19 : (un <= n)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < n)) (PreH22 : ((0 : Int) <= ans)) (PreH23 : (ans <= ((n * n) * n))) (PreH24 : (((@Zlength Int) (sorted)) = n)) (PreH25 : (((@Zlength Int) (keys)) = un)) (PreH26 : (((@Zlength Int) (tail)) = (n - un))) (PreH27 : (((@Zlength Int) (left_data)) = un)) (PreH28 : (((@Zlength Int) (right_data)) = un)) (PreH29 : (Permutation values sorted)) (PreH30 : (increasing sorted)) (PreH31 : (UniqueKeys sorted keys)) (PreH32 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH34 : ((0 : Int) <= ix)) (PreH35 : (ix < un)) (PreH36 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH37 : (CountingState k values i keys left_data right_data ans)) (PreH38 : (1 <= (Znth ix right_data (0 : Int)))) (PreH39 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH40 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full left un ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)))
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_51 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval >= un)) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 <= un)) (PreH4 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH5 : ((0 : Int) <= retval)) (PreH6 : (retval <= un)) (PreH7 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH8 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH9 : (a ≠ (0 : Int))) (PreH10 : (vals ≠ (0 : Int))) (PreH11 : (left ≠ (0 : Int))) (PreH12 : (right ≠ (0 : Int))) (PreH13 : (n = ((@Zlength Int) (values)))) (PreH14 : (1 <= k)) (PreH15 : (k <= 200000)) (PreH16 : (1 <= n)) (PreH17 : (n <= 200000)) (PreH18 : (1 <= un)) (PreH19 : (un <= n)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < n)) (PreH22 : ((0 : Int) <= ans)) (PreH23 : (ans <= ((n * n) * n))) (PreH24 : (((@Zlength Int) (sorted)) = n)) (PreH25 : (((@Zlength Int) (keys)) = un)) (PreH26 : (((@Zlength Int) (tail)) = (n - un))) (PreH27 : (((@Zlength Int) (left_data)) = un)) (PreH28 : (((@Zlength Int) (right_data)) = un)) (PreH29 : (Permutation values sorted)) (PreH30 : (increasing sorted)) (PreH31 : (UniqueKeys sorted keys)) (PreH32 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH34 : ((0 : Int) <= ix)) (PreH35 : (ix < un)) (PreH36 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH37 : (CountingState k values i keys left_data right_data ans)) (PreH38 : (1 <= (Znth ix right_data (0 : Int)))) (PreH39 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH40 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full left un ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)))
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_52 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval - (0 : Int)) keys (0 : Int)) ≠ (Z.quot (Znth i values (0 : Int)) k))) (PreH2 : (retval < un)) (PreH3 : ((0 : Int) <= retval_2)) (PreH4 : (retval_2 <= un)) (PreH5 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval <= un)) (PreH8 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH9 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH10 : (a ≠ (0 : Int))) (PreH11 : (vals ≠ (0 : Int))) (PreH12 : (left ≠ (0 : Int))) (PreH13 : (right ≠ (0 : Int))) (PreH14 : (n = ((@Zlength Int) (values)))) (PreH15 : (1 <= k)) (PreH16 : (k <= 200000)) (PreH17 : (1 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (1 <= un)) (PreH20 : (un <= n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < n)) (PreH23 : ((0 : Int) <= ans)) (PreH24 : (ans <= ((n * n) * n))) (PreH25 : (((@Zlength Int) (sorted)) = n)) (PreH26 : (((@Zlength Int) (keys)) = un)) (PreH27 : (((@Zlength Int) (tail)) = (n - un))) (PreH28 : (((@Zlength Int) (left_data)) = un)) (PreH29 : (((@Zlength Int) (right_data)) = un)) (PreH30 : (Permutation values sorted)) (PreH31 : (increasing sorted)) (PreH32 : (UniqueKeys sorted keys)) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH35 : ((0 : Int) <= ix)) (PreH36 : (ix < un)) (PreH37 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH38 : (CountingState k values i keys left_data right_data ans)) (PreH39 : (1 <= (Znth ix right_data (0 : Int)))) (PreH40 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH42 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full left un ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)))
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_53 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval - (0 : Int)) keys (0 : Int)) ≠ (Z.quot (Znth i values (0 : Int)) k))) (PreH2 : (retval < un)) (PreH3 : ((0 : Int) <= retval_2)) (PreH4 : (retval_2 <= un)) (PreH5 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval <= un)) (PreH8 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH9 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH10 : (a ≠ (0 : Int))) (PreH11 : (vals ≠ (0 : Int))) (PreH12 : (left ≠ (0 : Int))) (PreH13 : (right ≠ (0 : Int))) (PreH14 : (n = ((@Zlength Int) (values)))) (PreH15 : (1 <= k)) (PreH16 : (k <= 200000)) (PreH17 : (1 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (1 <= un)) (PreH20 : (un <= n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < n)) (PreH23 : ((0 : Int) <= ans)) (PreH24 : (ans <= ((n * n) * n))) (PreH25 : (((@Zlength Int) (sorted)) = n)) (PreH26 : (((@Zlength Int) (keys)) = un)) (PreH27 : (((@Zlength Int) (tail)) = (n - un))) (PreH28 : (((@Zlength Int) (left_data)) = un)) (PreH29 : (((@Zlength Int) (right_data)) = un)) (PreH30 : (Permutation values sorted)) (PreH31 : (increasing sorted)) (PreH32 : (UniqueKeys sorted keys)) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH35 : ((0 : Int) <= ix)) (PreH36 : (ix < un)) (PreH37 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH38 : (CountingState k values i keys left_data right_data ans)) (PreH39 : (1 <= (Znth ix right_data (0 : Int)))) (PreH40 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH42 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full left un ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)))
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_54 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) ≠ ((Znth i values (0 : Int)) * k))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH4 : (retval < un)) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH11 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH12 : (a ≠ (0 : Int))) (PreH13 : (vals ≠ (0 : Int))) (PreH14 : (left ≠ (0 : Int))) (PreH15 : (right ≠ (0 : Int))) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (((@Zlength Int) (sorted)) = n)) (PreH28 : (((@Zlength Int) (keys)) = un)) (PreH29 : (((@Zlength Int) (tail)) = (n - un))) (PreH30 : (((@Zlength Int) (left_data)) = un)) (PreH31 : (((@Zlength Int) (right_data)) = un)) (PreH32 : (Permutation values sorted)) (PreH33 : (increasing sorted)) (PreH34 : (UniqueKeys sorted keys)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH37 : ((0 : Int) <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH40 : (CountingState k values i keys left_data right_data ans)) (PreH41 : (1 <= (Znth ix right_data (0 : Int)))) (PreH42 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full left un ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)))
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_55 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) ≠ ((Znth i values (0 : Int)) * k))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH4 : (retval < un)) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH11 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH12 : (a ≠ (0 : Int))) (PreH13 : (vals ≠ (0 : Int))) (PreH14 : (left ≠ (0 : Int))) (PreH15 : (right ≠ (0 : Int))) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (((@Zlength Int) (sorted)) = n)) (PreH28 : (((@Zlength Int) (keys)) = un)) (PreH29 : (((@Zlength Int) (tail)) = (n - un))) (PreH30 : (((@Zlength Int) (left_data)) = un)) (PreH31 : (((@Zlength Int) (right_data)) = un)) (PreH32 : (Permutation values sorted)) (PreH33 : (increasing sorted)) (PreH34 : (UniqueKeys sorted keys)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH37 : ((0 : Int) <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH40 : (CountingState k values i keys left_data right_data ans)) (PreH41 : (1 <= (Znth ix right_data (0 : Int)))) (PreH42 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full left un ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)))
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_56 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) ,
forall (PreH1 : ((Z.rem (Znth i values (0 : Int)) k) ≠ (0 : Int))) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (left ≠ (0 : Int))) (PreH5 : (right ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= ans)) (PreH16 : (ans <= ((n * n) * n))) (PreH17 : (((@Zlength Int) (sorted)) = n)) (PreH18 : (((@Zlength Int) (keys)) = un)) (PreH19 : (((@Zlength Int) (tail)) = (n - un))) (PreH20 : (((@Zlength Int) (left_data)) = un)) (PreH21 : (((@Zlength Int) (right_data)) = un)) (PreH22 : (Permutation values sorted)) (PreH23 : (increasing sorted)) (PreH24 : (UniqueKeys sorted keys)) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH27 : ((0 : Int) <= ix)) (PreH28 : (ix < un)) (PreH29 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH30 : (CountingState k values i keys left_data right_data ans)) (PreH31 : (1 <= (Znth ix right_data (0 : Int)))) (PreH32 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full left un ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)))
  ** (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_57 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) ,
forall (PreH1 : ((Z.rem (Znth i values (0 : Int)) k) ≠ (0 : Int))) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (left ≠ (0 : Int))) (PreH5 : (right ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= ans)) (PreH16 : (ans <= ((n * n) * n))) (PreH17 : (((@Zlength Int) (sorted)) = n)) (PreH18 : (((@Zlength Int) (keys)) = un)) (PreH19 : (((@Zlength Int) (tail)) = (n - un))) (PreH20 : (((@Zlength Int) (left_data)) = un)) (PreH21 : (((@Zlength Int) (right_data)) = un)) (PreH22 : (Permutation values sorted)) (PreH23 : (increasing sorted)) (PreH24 : (UniqueKeys sorted keys)) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH27 : ((0 : Int) <= ix)) (PreH28 : (ix < un)) (PreH29 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH30 : (CountingState k values i keys left_data right_data ans)) (PreH31 : (1 <= (Znth ix right_data (0 : Int)))) (PreH32 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full left un ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)))
  ** (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (1 <= k)) (PreH4 : (k <= 200000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((-1000000000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) ,
  (int64Array.undef_full retval_2 n)
  ** (int64Array.undef_full retval n)
  ** (int64Array.full input n values)
|--
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ”
  &&  (int64Array.full input n values)
  ** (int64Array.seg retval (0 : Int) (0 : Int) ((@sublist Int) ((0 : Int)) ((0 : Int)) (values)))
  ** (int64Array.undef_seg retval (0 : Int) n)
  ** (int64Array.seg retval_2 (0 : Int) (0 : Int) ((@sublist Int) ((0 : Int)) ((0 : Int)) (values)))
  ** (int64Array.undef_seg retval_2 (0 : Int) n)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (1 <= k)) (PreH4 : (k <= 200000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((-1000000000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) ,
  TT && emp 
|--
  “ (((@sublist Int) ((0 : Int)) ((0 : Int)) (values)) = (@List.nil Int)) ” &&
  “ (((@sublist Int) ((0 : Int)) ((0 : Int)) (values)) = (@List.nil Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (1 <= k)) (PreH4 : (k <= 200000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((-1000000000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) ,
  (((@sublist Int) ((0 : Int)) ((0 : Int)) (values)) = (@List.nil Int))

noncomputable def solver_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (1 <= k)) (PreH4 : (k <= 200000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 200000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((-1000000000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) ,
  (((@sublist Int) ((0 : Int)) ((0 : Int)) (values)) = (@List.nil Int))

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (a : Int) (vals : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= 200000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) ,
  (int64Array.seg vals (0 : Int) (i + 1) (((@sublist Int) ((0 : Int)) (i) (values)) ++ ((Znth i values (0 : Int)) :: (@List.nil Int))))
  ** (int64Array.undef_seg vals (i + 1) n)
  ** (int64Array.full input n values)
  ** (int64Array.seg a (0 : Int) (i + 1) (((@sublist Int) ((0 : Int)) (i) (values)) ++ ((Znth i values (0 : Int)) :: (@List.nil Int))))
  ** (int64Array.undef_seg a (i + 1) n)
|--
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ”
  &&  (int64Array.full input n values)
  ** (int64Array.seg a (0 : Int) (i + 1) ((@sublist Int) ((0 : Int)) ((i + 1)) (values)))
  ** (int64Array.undef_seg a (i + 1) n)
  ** (int64Array.seg vals (0 : Int) (i + 1) ((@sublist Int) ((0 : Int)) ((i + 1)) (values)))
  ** (int64Array.undef_seg vals (i + 1) n)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (vals : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= 200000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) ,
  TT && emp 
|--
  “ ((((@sublist Int) ((0 : Int)) (i) (values)) ++ ((Znth i values (0 : Int)) :: (@List.nil Int))) = ((@sublist Int) ((0 : Int)) ((i + 1)) (values))) ” &&
  “ ((((@sublist Int) ((0 : Int)) (i) (values)) ++ ((Znth i values (0 : Int)) :: (@List.nil Int))) = ((@sublist Int) ((0 : Int)) ((i + 1)) (values))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (vals : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= 200000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) ,
  ((((@sublist Int) ((0 : Int)) (i) (values)) ++ ((Znth i values (0 : Int)) :: (@List.nil Int))) = ((@sublist Int) ((0 : Int)) ((i + 1)) (values)))

noncomputable def solver_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (vals : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= 200000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) ,
  ((((@sublist Int) ((0 : Int)) (i) (values)) ++ ((Znth i values (0 : Int)) :: (@List.nil Int))) = ((@sublist Int) ((0 : Int)) ((i + 1)) (values)))

noncomputable def solver_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (a : Int) (vals : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= 200000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) ,
  (int64Array.full input n values)
  ** (int64Array.seg a (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (values)))
  ** (int64Array.undef_seg a i n)
  ** (int64Array.seg vals (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (values)))
  ** (int64Array.undef_seg vals i n)
|--
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ”
  &&  (int64Array.full input n values)
  ** (int64Array.full a n values)
  ** (int64Array.full vals n values)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (vals : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= 200000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) ,
  TT && emp 
|--
  “ (((@sublist Int) ((0 : Int)) (i) (values)) = values) ” &&
  “ (((@sublist Int) ((0 : Int)) (i) (values)) = values) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (vals : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= 200000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) ,
  (((@sublist Int) ((0 : Int)) (i) (values)) = values)

noncomputable def solver_entail_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (vals : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= 200000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) ,
  (((@sublist Int) ((0 : Int)) (i) (values)) = values)

noncomputable def solver_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (a : Int) (vals : Int) (sorted : (List Int)) ,
forall (PreH1 : (Permutation values sorted)) (PreH2 : (increasing sorted)) (PreH3 : (((@Zlength Int) (sorted)) = n)) (PreH4 : (a ≠ (0 : Int))) (PreH5 : (vals ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) ,
(  (int64Array.full vals n sorted)
  ** (int64Array.full input n values)
  ** (int64Array.full a n values) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_ll" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int64 |-> (vx))
  ** ((y) # Int64 |-> (vy))))
(fun ((x, y) : Int × Int) (retval : Int) =>
  (“ (CompareResult vx vy retval) ”
  &&  ((x) # Int64 |-> (vx))
  ** ((y) # Int64 |-> (vy)))) F)))
|--
  EX sorted_2 : (List Int), EX storage : (List Int),
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (sorted_2)) = n) ” &&
  “ (((@Zlength Int) (storage)) = n) ” &&
  “ (Permutation values sorted_2) ” &&
  “ (increasing sorted_2) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ (CompressionState sorted_2 (0 : Int) (0 : Int) storage) ”
  &&  (int64Array.full input n values)
  ** (int64Array.full a n values)
  ** (int64Array.full vals n storage)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (vals : Int) (sorted : (List Int)) ,
forall (PreH1 : (Permutation values sorted)) (PreH2 : (increasing sorted)) (PreH3 : (((@Zlength Int) (sorted)) = n)) (PreH4 : (a ≠ (0 : Int))) (PreH5 : (vals ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) ,
(  TT && emp  &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_ll" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int64 |-> (vx))
  ** ((y) # Int64 |-> (vy))))
(fun ((x, y) : Int × Int) (retval : Int) =>
  (“ (CompareResult vx vy retval) ”
  &&  ((x) # Int64 |-> (vx))
  ** ((y) # Int64 |-> (vy)))) F)))
|--
  “ (CompressionState sorted (0 : Int) (0 : Int) sorted) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (vals : Int) (sorted : (List Int)) ,
forall (PreH1 : (Permutation values sorted)) (PreH2 : (increasing sorted)) (PreH3 : (((@Zlength Int) (sorted)) = n)) (PreH4 : (a ≠ (0 : Int))) (PreH5 : (vals ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) ,
  (CompressionState sorted (0 : Int) (0 : Int) sorted)

noncomputable def solver_entail_wit_5_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (storage : (List Int)) (a : Int) (vals : Int) (i : Int) (un : Int) ,
forall (PreH1 : (i = (0 : Int))) (PreH2 : (i < n)) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (vals ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH11 : (((@Zlength Int) (sorted)) = n)) (PreH12 : (((@Zlength Int) (storage)) = n)) (PreH13 : (Permutation values sorted)) (PreH14 : (increasing sorted)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= n)) (PreH17 : ((0 : Int) <= un)) (PreH18 : (un <= i)) (PreH19 : (CompressionState sorted i un storage)) ,
  (int64Array.full vals n ((@replace_Znth Int) (un) ((Znth i storage (0 : Int))) (storage)))
  ** (int64Array.full input n values)
  ** (int64Array.full a n values)
|--
  EX sorted_2 : (List Int), EX storage_2 : (List Int),
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (sorted_2)) = n) ” &&
  “ (((@Zlength Int) (storage_2)) = n) ” &&
  “ (Permutation values sorted_2) ” &&
  “ (increasing sorted_2) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= (un + 1)) ” &&
  “ ((un + 1) <= (i + 1)) ” &&
  “ (CompressionState sorted_2 (i + 1) (un + 1) storage_2) ”
  &&  (int64Array.full input n values)
  ** (int64Array.full a n values)
  ** (int64Array.full vals n storage_2)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (storage : (List Int)) (a : Int) (vals : Int) (i : Int) (un : Int) ,
forall (PreH1 : (i = (0 : Int))) (PreH2 : (i < n)) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (vals ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH11 : (((@Zlength Int) (sorted)) = n)) (PreH12 : (((@Zlength Int) (storage)) = n)) (PreH13 : (Permutation values sorted)) (PreH14 : (increasing sorted)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= n)) (PreH17 : ((0 : Int) <= un)) (PreH18 : (un <= i)) (PreH19 : (CompressionState sorted i un storage)) ,
  TT && emp 
|--
  “ (CompressionState values ((0 : Int) + 1) (un + 1) ((@replace_Znth Int) (un) ((Znth (0 : Int) storage (0 : Int))) (storage))) ” &&
  “ (increasing values) ” &&
  “ (Permutation values values) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (un) ((Znth (0 : Int) storage (0 : Int))) (storage)))) = n) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (storage : (List Int)) (a : Int) (vals : Int) (i : Int) (un : Int) ,
forall (PreH1 : (i = (0 : Int))) (PreH2 : (i < n)) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (vals ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH11 : (((@Zlength Int) (sorted)) = n)) (PreH12 : (((@Zlength Int) (storage)) = n)) (PreH13 : (Permutation values sorted)) (PreH14 : (increasing sorted)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= n)) (PreH17 : ((0 : Int) <= un)) (PreH18 : (un <= i)) (PreH19 : (CompressionState sorted i un storage)) ,
  (CompressionState values ((0 : Int) + 1) (un + 1) ((@replace_Znth Int) (un) ((Znth (0 : Int) storage (0 : Int))) (storage)))

noncomputable def solver_entail_wit_5_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (storage : (List Int)) (a : Int) (vals : Int) (i : Int) (un : Int) ,
forall (PreH1 : (i = (0 : Int))) (PreH2 : (i < n)) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (vals ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH11 : (((@Zlength Int) (sorted)) = n)) (PreH12 : (((@Zlength Int) (storage)) = n)) (PreH13 : (Permutation values sorted)) (PreH14 : (increasing sorted)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= n)) (PreH17 : ((0 : Int) <= un)) (PreH18 : (un <= i)) (PreH19 : (CompressionState sorted i un storage)) ,
  (increasing values)

noncomputable def solver_entail_wit_5_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (storage : (List Int)) (a : Int) (vals : Int) (i : Int) (un : Int) ,
forall (PreH1 : (i = (0 : Int))) (PreH2 : (i < n)) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (vals ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH11 : (((@Zlength Int) (sorted)) = n)) (PreH12 : (((@Zlength Int) (storage)) = n)) (PreH13 : (Permutation values sorted)) (PreH14 : (increasing sorted)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= n)) (PreH17 : ((0 : Int) <= un)) (PreH18 : (un <= i)) (PreH19 : (CompressionState sorted i un storage)) ,
  (Permutation values values)

noncomputable def solver_entail_wit_5_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (storage : (List Int)) (a : Int) (vals : Int) (i : Int) (un : Int) ,
forall (PreH1 : (i = (0 : Int))) (PreH2 : (i < n)) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (vals ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH11 : (((@Zlength Int) (sorted)) = n)) (PreH12 : (((@Zlength Int) (storage)) = n)) (PreH13 : (Permutation values sorted)) (PreH14 : (increasing sorted)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= n)) (PreH17 : ((0 : Int) <= un)) (PreH18 : (un <= i)) (PreH19 : (CompressionState sorted i un storage)) ,
  (((@Zlength Int) (((@replace_Znth Int) (un) ((Znth (0 : Int) storage (0 : Int))) (storage)))) = n)

noncomputable def solver_entail_wit_5_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (storage : (List Int)) (a : Int) (vals : Int) (i : Int) (un : Int) ,
forall (PreH1 : ((Znth i storage (0 : Int)) ≠ (Znth (i - 1) storage (0 : Int)))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : (a ≠ (0 : Int))) (PreH5 : (vals ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (((@Zlength Int) (sorted)) = n)) (PreH13 : (((@Zlength Int) (storage)) = n)) (PreH14 : (Permutation values sorted)) (PreH15 : (increasing sorted)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : ((0 : Int) <= un)) (PreH19 : (un <= i)) (PreH20 : (CompressionState sorted i un storage)) ,
  (int64Array.full vals n ((@replace_Znth Int) (un) ((Znth i storage (0 : Int))) (storage)))
  ** (int64Array.full input n values)
  ** (int64Array.full a n values)
|--
  EX sorted_2 : (List Int), EX storage_2 : (List Int),
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (sorted_2)) = n) ” &&
  “ (((@Zlength Int) (storage_2)) = n) ” &&
  “ (Permutation values sorted_2) ” &&
  “ (increasing sorted_2) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= (un + 1)) ” &&
  “ ((un + 1) <= (i + 1)) ” &&
  “ (CompressionState sorted_2 (i + 1) (un + 1) storage_2) ”
  &&  (int64Array.full input n values)
  ** (int64Array.full a n values)
  ** (int64Array.full vals n storage_2)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (storage : (List Int)) (a : Int) (vals : Int) (i : Int) (un : Int) ,
forall (PreH1 : ((Znth i storage (0 : Int)) ≠ (Znth (i - 1) storage (0 : Int)))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : (a ≠ (0 : Int))) (PreH5 : (vals ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (((@Zlength Int) (sorted)) = n)) (PreH13 : (((@Zlength Int) (storage)) = n)) (PreH14 : (Permutation values sorted)) (PreH15 : (increasing sorted)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : ((0 : Int) <= un)) (PreH19 : (un <= i)) (PreH20 : (CompressionState sorted i un storage)) ,
  TT && emp 
|--
  “ (CompressionState values (i + 1) (un + 1) ((@replace_Znth Int) (un) ((Znth i storage (0 : Int))) (storage))) ” &&
  “ (increasing values) ” &&
  “ (Permutation values values) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (un) ((Znth i storage (0 : Int))) (storage)))) = n) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (storage : (List Int)) (a : Int) (vals : Int) (i : Int) (un : Int) ,
forall (PreH1 : ((Znth i storage (0 : Int)) ≠ (Znth (i - 1) storage (0 : Int)))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : (a ≠ (0 : Int))) (PreH5 : (vals ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (((@Zlength Int) (sorted)) = n)) (PreH13 : (((@Zlength Int) (storage)) = n)) (PreH14 : (Permutation values sorted)) (PreH15 : (increasing sorted)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : ((0 : Int) <= un)) (PreH19 : (un <= i)) (PreH20 : (CompressionState sorted i un storage)) ,
  (CompressionState values (i + 1) (un + 1) ((@replace_Znth Int) (un) ((Znth i storage (0 : Int))) (storage)))

noncomputable def solver_entail_wit_5_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (storage : (List Int)) (a : Int) (vals : Int) (i : Int) (un : Int) ,
forall (PreH1 : ((Znth i storage (0 : Int)) ≠ (Znth (i - 1) storage (0 : Int)))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : (a ≠ (0 : Int))) (PreH5 : (vals ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (((@Zlength Int) (sorted)) = n)) (PreH13 : (((@Zlength Int) (storage)) = n)) (PreH14 : (Permutation values sorted)) (PreH15 : (increasing sorted)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : ((0 : Int) <= un)) (PreH19 : (un <= i)) (PreH20 : (CompressionState sorted i un storage)) ,
  (increasing values)

noncomputable def solver_entail_wit_5_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (storage : (List Int)) (a : Int) (vals : Int) (i : Int) (un : Int) ,
forall (PreH1 : ((Znth i storage (0 : Int)) ≠ (Znth (i - 1) storage (0 : Int)))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : (a ≠ (0 : Int))) (PreH5 : (vals ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (((@Zlength Int) (sorted)) = n)) (PreH13 : (((@Zlength Int) (storage)) = n)) (PreH14 : (Permutation values sorted)) (PreH15 : (increasing sorted)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : ((0 : Int) <= un)) (PreH19 : (un <= i)) (PreH20 : (CompressionState sorted i un storage)) ,
  (Permutation values values)

noncomputable def solver_entail_wit_5_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (storage : (List Int)) (a : Int) (vals : Int) (i : Int) (un : Int) ,
forall (PreH1 : ((Znth i storage (0 : Int)) ≠ (Znth (i - 1) storage (0 : Int)))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : (a ≠ (0 : Int))) (PreH5 : (vals ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (((@Zlength Int) (sorted)) = n)) (PreH13 : (((@Zlength Int) (storage)) = n)) (PreH14 : (Permutation values sorted)) (PreH15 : (increasing sorted)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : ((0 : Int) <= un)) (PreH19 : (un <= i)) (PreH20 : (CompressionState sorted i un storage)) ,
  (((@Zlength Int) (((@replace_Znth Int) (un) ((Znth i storage (0 : Int))) (storage)))) = n)

noncomputable def solver_entail_wit_5_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (storage : (List Int)) (a : Int) (vals : Int) (i : Int) (un : Int) ,
forall (PreH1 : ((Znth i storage (0 : Int)) = (Znth (i - 1) storage (0 : Int)))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : (a ≠ (0 : Int))) (PreH5 : (vals ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (((@Zlength Int) (sorted)) = n)) (PreH13 : (((@Zlength Int) (storage)) = n)) (PreH14 : (Permutation values sorted)) (PreH15 : (increasing sorted)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : ((0 : Int) <= un)) (PreH19 : (un <= i)) (PreH20 : (CompressionState sorted i un storage)) ,
  (int64Array.full vals n storage)
  ** (int64Array.full input n values)
  ** (int64Array.full a n values)
|--
  EX sorted_2 : (List Int), EX storage_2 : (List Int),
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (sorted_2)) = n) ” &&
  “ (((@Zlength Int) (storage_2)) = n) ” &&
  “ (Permutation values sorted_2) ” &&
  “ (increasing sorted_2) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= un) ” &&
  “ (un <= (i + 1)) ” &&
  “ (CompressionState sorted_2 (i + 1) un storage_2) ”
  &&  (int64Array.full input n values)
  ** (int64Array.full a n values)
  ** (int64Array.full vals n storage_2)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (storage : (List Int)) (a : Int) (vals : Int) (i : Int) (un : Int) ,
forall (PreH1 : ((Znth i storage (0 : Int)) = (Znth (i - 1) storage (0 : Int)))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : (a ≠ (0 : Int))) (PreH5 : (vals ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (((@Zlength Int) (sorted)) = n)) (PreH13 : (((@Zlength Int) (storage)) = n)) (PreH14 : (Permutation values sorted)) (PreH15 : (increasing sorted)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : ((0 : Int) <= un)) (PreH19 : (un <= i)) (PreH20 : (CompressionState sorted i un storage)) ,
  TT && emp 
|--
  “ (CompressionState values (i + 1) un storage) ” &&
  “ (increasing values) ” &&
  “ (Permutation values values) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (storage : (List Int)) (a : Int) (vals : Int) (i : Int) (un : Int) ,
forall (PreH1 : ((Znth i storage (0 : Int)) = (Znth (i - 1) storage (0 : Int)))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : (a ≠ (0 : Int))) (PreH5 : (vals ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (((@Zlength Int) (sorted)) = n)) (PreH13 : (((@Zlength Int) (storage)) = n)) (PreH14 : (Permutation values sorted)) (PreH15 : (increasing sorted)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : ((0 : Int) <= un)) (PreH19 : (un <= i)) (PreH20 : (CompressionState sorted i un storage)) ,
  (CompressionState values (i + 1) un storage)

noncomputable def solver_entail_wit_5_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (storage : (List Int)) (a : Int) (vals : Int) (i : Int) (un : Int) ,
forall (PreH1 : ((Znth i storage (0 : Int)) = (Znth (i - 1) storage (0 : Int)))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : (a ≠ (0 : Int))) (PreH5 : (vals ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (((@Zlength Int) (sorted)) = n)) (PreH13 : (((@Zlength Int) (storage)) = n)) (PreH14 : (Permutation values sorted)) (PreH15 : (increasing sorted)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : ((0 : Int) <= un)) (PreH19 : (un <= i)) (PreH20 : (CompressionState sorted i un storage)) ,
  (increasing values)

noncomputable def solver_entail_wit_5_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (storage : (List Int)) (a : Int) (vals : Int) (i : Int) (un : Int) ,
forall (PreH1 : ((Znth i storage (0 : Int)) = (Znth (i - 1) storage (0 : Int)))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : (a ≠ (0 : Int))) (PreH5 : (vals ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (((@Zlength Int) (sorted)) = n)) (PreH13 : (((@Zlength Int) (storage)) = n)) (PreH14 : (Permutation values sorted)) (PreH15 : (increasing sorted)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : ((0 : Int) <= un)) (PreH19 : (un <= i)) (PreH20 : (CompressionState sorted i un storage)) ,
  (Permutation values values)

noncomputable def solver_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (storage : (List Int)) (a : Int) (vals : Int) (i : Int) (un : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= 200000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (((@Zlength Int) (sorted)) = n)) (PreH11 : (((@Zlength Int) (storage)) = n)) (PreH12 : (Permutation values sorted)) (PreH13 : (increasing sorted)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= un)) (PreH17 : (un <= i)) (PreH18 : (CompressionState sorted i un storage)) ,
  (int64Array.full input n values)
  ** (int64Array.full a n values)
  ** (int64Array.full vals n storage)
|--
  EX sorted_2 : (List Int), EX keys : (List Int), EX tail : (List Int),
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ (((@Zlength Int) (sorted_2)) = n) ” &&
  “ (((@Zlength Int) (keys)) = un) ” &&
  “ (((@Zlength Int) (tail)) = (n - un)) ” &&
  “ (Permutation values sorted_2) ” &&
  “ (increasing sorted_2) ” &&
  “ (UniqueKeys sorted_2 keys) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000))) ”
  &&  (int64Array.full input n values)
  ** (int64Array.full a n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (storage : (List Int)) (a : Int) (vals : Int) (i : Int) (un : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= 200000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (((@Zlength Int) (sorted)) = n)) (PreH11 : (((@Zlength Int) (storage)) = n)) (PreH12 : (Permutation values sorted)) (PreH13 : (increasing sorted)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= un)) (PreH17 : (un <= i)) (PreH18 : (CompressionState sorted i un storage)) ,
  (int64Array.full vals n storage)
|--
  EX sorted_2 : (List Int), EX keys : (List Int), EX tail : (List Int),
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ (((@Zlength Int) (sorted_2)) = n) ” &&
  “ (((@Zlength Int) (keys)) = un) ” &&
  “ (((@Zlength Int) (tail)) = (n - un)) ” &&
  “ (Permutation values sorted_2) ” &&
  “ (increasing sorted_2) ” &&
  “ (UniqueKeys sorted_2 keys) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000))) ”
  &&  (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
)

noncomputable def solver_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (a : Int) (vals : Int) (un : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (vals ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : (((@Zlength Int) (sorted)) = n)) (PreH13 : (((@Zlength Int) (keys)) = un)) (PreH14 : (((@Zlength Int) (tail)) = (n - un))) (PreH15 : (Permutation values sorted)) (PreH16 : (increasing sorted)) (PreH17 : (UniqueKeys sorted keys)) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) ,
  (int64Array.full retval_2 un ((@repeat_Z Int) ((0 : Int)) (un)))
  ** (int64Array.full retval un ((@repeat_Z Int) ((0 : Int)) (un)))
  ** (int64Array.full input n values)
  ** (int64Array.full a n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
|--
  EX sorted_2 : (List Int), EX keys_2 : (List Int), EX tail_2 : (List Int), EX left_data : (List Int), EX right_data : (List Int),
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ (((@Zlength Int) (sorted_2)) = n) ” &&
  “ (((@Zlength Int) (keys_2)) = un) ” &&
  “ (((@Zlength Int) (tail_2)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data)) = un) ” &&
  “ (((@Zlength Int) (right_data)) = un) ” &&
  “ (Permutation values sorted_2) ” &&
  “ (increasing sorted_2) ” &&
  “ (UniqueKeys sorted_2 keys_2) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys_2 (0 : Int))) ∧ ((Znth j keys_2 (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (RightBuildState values (0 : Int) keys_2 right_data) ” &&
  “ (left_data = ((@repeat_Z Int) ((0 : Int)) (un))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (0 : Int)))) ”
  &&  (int64Array.full input n values)
  ** (int64Array.full a n values)
  ** (int64Array.seg vals (0 : Int) un keys_2)
  ** (int64Array.seg vals un n tail_2)
  ** (int64Array.full retval un left_data)
  ** (int64Array.full retval_2 un right_data)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (a : Int) (vals : Int) (un : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (vals ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : (((@Zlength Int) (sorted)) = n)) (PreH13 : (((@Zlength Int) (keys)) = un)) (PreH14 : (((@Zlength Int) (tail)) = (n - un))) (PreH15 : (Permutation values sorted)) (PreH16 : (increasing sorted)) (PreH17 : (UniqueKeys sorted keys)) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) ,
  TT && emp 
|--
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@repeat_Z Int) ((0 : Int)) (((@Zlength Int) (keys)))) (0 : Int))) ∧ ((Znth j ((@repeat_Z Int) ((0 : Int)) (((@Zlength Int) (keys)))) (0 : Int)) <= (0 : Int)))) ” &&
  “ (RightBuildState values (0 : Int) keys ((@repeat_Z Int) ((0 : Int)) (un))) ” &&
  “ (UniqueKeys values keys) ” &&
  “ (increasing values) ” &&
  “ (Permutation values values) ” &&
  “ (((@Zlength Int) (((@repeat_Z Int) ((0 : Int)) (un)))) = un) ” &&
  “ (((@Zlength Int) (((@repeat_Z Int) ((0 : Int)) (un)))) = un) ”
  &&  emp
)

noncomputable def solver_entail_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (a : Int) (vals : Int) (un : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (vals ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : (((@Zlength Int) (sorted)) = n)) (PreH13 : (((@Zlength Int) (keys)) = un)) (PreH14 : (((@Zlength Int) (tail)) = (n - un))) (PreH15 : (Permutation values sorted)) (PreH16 : (increasing sorted)) (PreH17 : (UniqueKeys sorted keys)) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) ,
  forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@repeat_Z Int) ((0 : Int)) (((@Zlength Int) (keys)))) (0 : Int))) ∧ ((Znth j ((@repeat_Z Int) ((0 : Int)) (((@Zlength Int) (keys)))) (0 : Int)) <= (0 : Int))))

noncomputable def solver_entail_wit_7_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (a : Int) (vals : Int) (un : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (vals ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : (((@Zlength Int) (sorted)) = n)) (PreH13 : (((@Zlength Int) (keys)) = un)) (PreH14 : (((@Zlength Int) (tail)) = (n - un))) (PreH15 : (Permutation values sorted)) (PreH16 : (increasing sorted)) (PreH17 : (UniqueKeys sorted keys)) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) ,
  (RightBuildState values (0 : Int) keys ((@repeat_Z Int) ((0 : Int)) (un)))

noncomputable def solver_entail_wit_7_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (a : Int) (vals : Int) (un : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (vals ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : (((@Zlength Int) (sorted)) = n)) (PreH13 : (((@Zlength Int) (keys)) = un)) (PreH14 : (((@Zlength Int) (tail)) = (n - un))) (PreH15 : (Permutation values sorted)) (PreH16 : (increasing sorted)) (PreH17 : (UniqueKeys sorted keys)) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) ,
  (UniqueKeys values keys)

noncomputable def solver_entail_wit_7_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (a : Int) (vals : Int) (un : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (vals ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : (((@Zlength Int) (sorted)) = n)) (PreH13 : (((@Zlength Int) (keys)) = un)) (PreH14 : (((@Zlength Int) (tail)) = (n - un))) (PreH15 : (Permutation values sorted)) (PreH16 : (increasing sorted)) (PreH17 : (UniqueKeys sorted keys)) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) ,
  (increasing values)

noncomputable def solver_entail_wit_7_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (a : Int) (vals : Int) (un : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (vals ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : (((@Zlength Int) (sorted)) = n)) (PreH13 : (((@Zlength Int) (keys)) = un)) (PreH14 : (((@Zlength Int) (tail)) = (n - un))) (PreH15 : (Permutation values sorted)) (PreH16 : (increasing sorted)) (PreH17 : (UniqueKeys sorted keys)) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) ,
  (Permutation values values)

noncomputable def solver_entail_wit_7_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (a : Int) (vals : Int) (un : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (vals ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : (((@Zlength Int) (sorted)) = n)) (PreH13 : (((@Zlength Int) (keys)) = un)) (PreH14 : (((@Zlength Int) (tail)) = (n - un))) (PreH15 : (Permutation values sorted)) (PreH16 : (increasing sorted)) (PreH17 : (UniqueKeys sorted keys)) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) ,
  (((@Zlength Int) (((@repeat_Z Int) ((0 : Int)) (un)))) = un)

noncomputable def solver_entail_wit_7_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (a : Int) (vals : Int) (un : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (vals ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : (((@Zlength Int) (sorted)) = n)) (PreH13 : (((@Zlength Int) (keys)) = un)) (PreH14 : (((@Zlength Int) (tail)) = (n - un))) (PreH15 : (Permutation values sorted)) (PreH16 : (increasing sorted)) (PreH17 : (UniqueKeys sorted keys)) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) ,
  (((@Zlength Int) (((@repeat_Z Int) ((0 : Int)) (un)))) = un)

noncomputable def solver_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= un)) (PreH3 : (LowerBoundResult keys (Znth i values (0 : Int)) retval)) (PreH4 : (i < n)) (PreH5 : (a ≠ (0 : Int))) (PreH6 : (vals ≠ (0 : Int))) (PreH7 : (left ≠ (0 : Int))) (PreH8 : (right ≠ (0 : Int))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (1 <= k)) (PreH11 : (k <= 200000)) (PreH12 : (1 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (1 <= un)) (PreH15 : (un <= n)) (PreH16 : (((@Zlength Int) (sorted)) = n)) (PreH17 : (((@Zlength Int) (keys)) = un)) (PreH18 : (((@Zlength Int) (tail)) = (n - un))) (PreH19 : (((@Zlength Int) (left_data)) = un)) (PreH20 : (((@Zlength Int) (right_data)) = un)) (PreH21 : (Permutation values sorted)) (PreH22 : (increasing sorted)) (PreH23 : (UniqueKeys sorted keys)) (PreH24 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH26 : ((0 : Int) <= i)) (PreH27 : (i <= n)) (PreH28 : (RightBuildState values i keys right_data)) (PreH29 : (left_data = ((@repeat_Z Int) ((0 : Int)) (un)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= i)))) ,
  (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)
  ** (int64Array.full right un right_data)
|--
  EX sorted_2 : (List Int), EX keys_2 : (List Int), EX tail_2 : (List Int), EX left_data_2 : (List Int), EX right_data_2 : (List Int),
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (left ≠ (0 : Int)) ” &&
  “ (right ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (((@Zlength Int) (sorted_2)) = n) ” &&
  “ (((@Zlength Int) (keys_2)) = un) ” &&
  “ (((@Zlength Int) (tail_2)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data_2)) = un) ” &&
  “ (((@Zlength Int) (right_data_2)) = un) ” &&
  “ (Permutation values sorted_2) ” &&
  “ (increasing sorted_2) ” &&
  “ (UniqueKeys sorted_2 keys_2) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys_2 (0 : Int))) ∧ ((Znth j keys_2 (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < un) ” &&
  “ (KeyAt keys_2 (Znth i values (0 : Int)) retval) ” &&
  “ (RightBuildState values i keys_2 right_data_2) ” &&
  “ (left_data_2 = ((@repeat_Z Int) ((0 : Int)) (un))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data_2 (0 : Int))) ∧ ((Znth j right_data_2 (0 : Int)) <= i))) ”
  &&  (int64Array.full input n values)
  ** (int64Array.full a n values)
  ** (int64Array.seg vals (0 : Int) un keys_2)
  ** (int64Array.seg vals un n tail_2)
  ** (int64Array.full left un left_data_2)
  ** (int64Array.full right un right_data_2)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= un)) (PreH3 : (LowerBoundResult keys (Znth i values (0 : Int)) retval)) (PreH4 : (i < n)) (PreH5 : (a ≠ (0 : Int))) (PreH6 : (vals ≠ (0 : Int))) (PreH7 : (left ≠ (0 : Int))) (PreH8 : (right ≠ (0 : Int))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (1 <= k)) (PreH11 : (k <= 200000)) (PreH12 : (1 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (1 <= un)) (PreH15 : (un <= n)) (PreH16 : (((@Zlength Int) (sorted)) = n)) (PreH17 : (((@Zlength Int) (keys)) = un)) (PreH18 : (((@Zlength Int) (tail)) = (n - un))) (PreH19 : (((@Zlength Int) (left_data)) = un)) (PreH20 : (((@Zlength Int) (right_data)) = un)) (PreH21 : (Permutation values sorted)) (PreH22 : (increasing sorted)) (PreH23 : (UniqueKeys sorted keys)) (PreH24 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH26 : ((0 : Int) <= i)) (PreH27 : (i <= n)) (PreH28 : (RightBuildState values i keys right_data)) (PreH29 : (left_data = ((@repeat_Z Int) ((0 : Int)) (un)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= i)))) ,
  TT && emp 
|--
  “ (KeyAt keys (Znth i values (0 : Int)) retval) ” &&
  “ (retval < un) ” &&
  “ (UniqueKeys values keys) ” &&
  “ (increasing values) ” &&
  “ (Permutation values values) ” &&
  “ (((@Zlength Int) (left_data)) = un) ”
  &&  emp
)

noncomputable def solver_entail_wit_8_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= un)) (PreH3 : (LowerBoundResult keys (Znth i values (0 : Int)) retval)) (PreH4 : (i < n)) (PreH5 : (a ≠ (0 : Int))) (PreH6 : (vals ≠ (0 : Int))) (PreH7 : (left ≠ (0 : Int))) (PreH8 : (right ≠ (0 : Int))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (1 <= k)) (PreH11 : (k <= 200000)) (PreH12 : (1 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (1 <= un)) (PreH15 : (un <= n)) (PreH16 : (((@Zlength Int) (sorted)) = n)) (PreH17 : (((@Zlength Int) (keys)) = un)) (PreH18 : (((@Zlength Int) (tail)) = (n - un))) (PreH19 : (((@Zlength Int) (left_data)) = un)) (PreH20 : (((@Zlength Int) (right_data)) = un)) (PreH21 : (Permutation values sorted)) (PreH22 : (increasing sorted)) (PreH23 : (UniqueKeys sorted keys)) (PreH24 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH26 : ((0 : Int) <= i)) (PreH27 : (i <= n)) (PreH28 : (RightBuildState values i keys right_data)) (PreH29 : (left_data = ((@repeat_Z Int) ((0 : Int)) (un)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= i)))) ,
  (KeyAt keys (Znth i values (0 : Int)) retval)

noncomputable def solver_entail_wit_8_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= un)) (PreH3 : (LowerBoundResult keys (Znth i values (0 : Int)) retval)) (PreH4 : (i < n)) (PreH5 : (a ≠ (0 : Int))) (PreH6 : (vals ≠ (0 : Int))) (PreH7 : (left ≠ (0 : Int))) (PreH8 : (right ≠ (0 : Int))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (1 <= k)) (PreH11 : (k <= 200000)) (PreH12 : (1 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (1 <= un)) (PreH15 : (un <= n)) (PreH16 : (((@Zlength Int) (sorted)) = n)) (PreH17 : (((@Zlength Int) (keys)) = un)) (PreH18 : (((@Zlength Int) (tail)) = (n - un))) (PreH19 : (((@Zlength Int) (left_data)) = un)) (PreH20 : (((@Zlength Int) (right_data)) = un)) (PreH21 : (Permutation values sorted)) (PreH22 : (increasing sorted)) (PreH23 : (UniqueKeys sorted keys)) (PreH24 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH26 : ((0 : Int) <= i)) (PreH27 : (i <= n)) (PreH28 : (RightBuildState values i keys right_data)) (PreH29 : (left_data = ((@repeat_Z Int) ((0 : Int)) (un)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= i)))) ,
  (retval < un)

noncomputable def solver_entail_wit_8_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= un)) (PreH3 : (LowerBoundResult keys (Znth i values (0 : Int)) retval)) (PreH4 : (i < n)) (PreH5 : (a ≠ (0 : Int))) (PreH6 : (vals ≠ (0 : Int))) (PreH7 : (left ≠ (0 : Int))) (PreH8 : (right ≠ (0 : Int))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (1 <= k)) (PreH11 : (k <= 200000)) (PreH12 : (1 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (1 <= un)) (PreH15 : (un <= n)) (PreH16 : (((@Zlength Int) (sorted)) = n)) (PreH17 : (((@Zlength Int) (keys)) = un)) (PreH18 : (((@Zlength Int) (tail)) = (n - un))) (PreH19 : (((@Zlength Int) (left_data)) = un)) (PreH20 : (((@Zlength Int) (right_data)) = un)) (PreH21 : (Permutation values sorted)) (PreH22 : (increasing sorted)) (PreH23 : (UniqueKeys sorted keys)) (PreH24 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH26 : ((0 : Int) <= i)) (PreH27 : (i <= n)) (PreH28 : (RightBuildState values i keys right_data)) (PreH29 : (left_data = ((@repeat_Z Int) ((0 : Int)) (un)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= i)))) ,
  (UniqueKeys values keys)

noncomputable def solver_entail_wit_8_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= un)) (PreH3 : (LowerBoundResult keys (Znth i values (0 : Int)) retval)) (PreH4 : (i < n)) (PreH5 : (a ≠ (0 : Int))) (PreH6 : (vals ≠ (0 : Int))) (PreH7 : (left ≠ (0 : Int))) (PreH8 : (right ≠ (0 : Int))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (1 <= k)) (PreH11 : (k <= 200000)) (PreH12 : (1 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (1 <= un)) (PreH15 : (un <= n)) (PreH16 : (((@Zlength Int) (sorted)) = n)) (PreH17 : (((@Zlength Int) (keys)) = un)) (PreH18 : (((@Zlength Int) (tail)) = (n - un))) (PreH19 : (((@Zlength Int) (left_data)) = un)) (PreH20 : (((@Zlength Int) (right_data)) = un)) (PreH21 : (Permutation values sorted)) (PreH22 : (increasing sorted)) (PreH23 : (UniqueKeys sorted keys)) (PreH24 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH26 : ((0 : Int) <= i)) (PreH27 : (i <= n)) (PreH28 : (RightBuildState values i keys right_data)) (PreH29 : (left_data = ((@repeat_Z Int) ((0 : Int)) (un)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= i)))) ,
  (increasing values)

noncomputable def solver_entail_wit_8_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= un)) (PreH3 : (LowerBoundResult keys (Znth i values (0 : Int)) retval)) (PreH4 : (i < n)) (PreH5 : (a ≠ (0 : Int))) (PreH6 : (vals ≠ (0 : Int))) (PreH7 : (left ≠ (0 : Int))) (PreH8 : (right ≠ (0 : Int))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (1 <= k)) (PreH11 : (k <= 200000)) (PreH12 : (1 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (1 <= un)) (PreH15 : (un <= n)) (PreH16 : (((@Zlength Int) (sorted)) = n)) (PreH17 : (((@Zlength Int) (keys)) = un)) (PreH18 : (((@Zlength Int) (tail)) = (n - un))) (PreH19 : (((@Zlength Int) (left_data)) = un)) (PreH20 : (((@Zlength Int) (right_data)) = un)) (PreH21 : (Permutation values sorted)) (PreH22 : (increasing sorted)) (PreH23 : (UniqueKeys sorted keys)) (PreH24 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH26 : ((0 : Int) <= i)) (PreH27 : (i <= n)) (PreH28 : (RightBuildState values i keys right_data)) (PreH29 : (left_data = ((@repeat_Z Int) ((0 : Int)) (un)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= i)))) ,
  (Permutation values values)

noncomputable def solver_entail_wit_8_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= un)) (PreH3 : (LowerBoundResult keys (Znth i values (0 : Int)) retval)) (PreH4 : (i < n)) (PreH5 : (a ≠ (0 : Int))) (PreH6 : (vals ≠ (0 : Int))) (PreH7 : (left ≠ (0 : Int))) (PreH8 : (right ≠ (0 : Int))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (1 <= k)) (PreH11 : (k <= 200000)) (PreH12 : (1 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (1 <= un)) (PreH15 : (un <= n)) (PreH16 : (((@Zlength Int) (sorted)) = n)) (PreH17 : (((@Zlength Int) (keys)) = un)) (PreH18 : (((@Zlength Int) (tail)) = (n - un))) (PreH19 : (((@Zlength Int) (left_data)) = un)) (PreH20 : (((@Zlength Int) (right_data)) = un)) (PreH21 : (Permutation values sorted)) (PreH22 : (increasing sorted)) (PreH23 : (UniqueKeys sorted keys)) (PreH24 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH26 : ((0 : Int) <= i)) (PreH27 : (i <= n)) (PreH28 : (RightBuildState values i keys right_data)) (PreH29 : (left_data = ((@repeat_Z Int) ((0 : Int)) (un)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= i)))) ,
  (((@Zlength Int) (left_data)) = un)

noncomputable def solver_entail_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (index : Int) ,
forall (PreH1 : (a ≠ (0 : Int))) (PreH2 : (vals ≠ (0 : Int))) (PreH3 : (left ≠ (0 : Int))) (PreH4 : (right ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (((@Zlength Int) (sorted)) = n)) (PreH15 : (((@Zlength Int) (keys)) = un)) (PreH16 : (((@Zlength Int) (tail)) = (n - un))) (PreH17 : (((@Zlength Int) (left_data)) = un)) (PreH18 : (((@Zlength Int) (right_data)) = un)) (PreH19 : (Permutation values sorted)) (PreH20 : (increasing sorted)) (PreH21 : (UniqueKeys sorted keys)) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH23 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH24 : ((0 : Int) <= index)) (PreH25 : (index < un)) (PreH26 : (KeyAt keys (Znth i values (0 : Int)) index)) (PreH27 : (RightBuildState values i keys right_data)) (PreH28 : (left_data = ((@repeat_Z Int) ((0 : Int)) (un)))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= i)))) ,
  (int64Array.full right un ((@replace_Znth Int) (index) (((Znth index right_data (0 : Int)) + 1)) (right_data)))
  ** (int64Array.full input n values)
  ** (int64Array.full a n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)
|--
  EX sorted_2 : (List Int), EX keys_2 : (List Int), EX tail_2 : (List Int), EX left_data_2 : (List Int), EX right_data_2 : (List Int),
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (left ≠ (0 : Int)) ” &&
  “ (right ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ (((@Zlength Int) (sorted_2)) = n) ” &&
  “ (((@Zlength Int) (keys_2)) = un) ” &&
  “ (((@Zlength Int) (tail_2)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data_2)) = un) ” &&
  “ (((@Zlength Int) (right_data_2)) = un) ” &&
  “ (Permutation values sorted_2) ” &&
  “ (increasing sorted_2) ” &&
  “ (UniqueKeys sorted_2 keys_2) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys_2 (0 : Int))) ∧ ((Znth j keys_2 (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (RightBuildState values (i + 1) keys_2 right_data_2) ” &&
  “ (left_data_2 = ((@repeat_Z Int) ((0 : Int)) (un))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data_2 (0 : Int))) ∧ ((Znth j right_data_2 (0 : Int)) <= (i + 1)))) ”
  &&  (int64Array.full input n values)
  ** (int64Array.full a n values)
  ** (int64Array.seg vals (0 : Int) un keys_2)
  ** (int64Array.seg vals un n tail_2)
  ** (int64Array.full left un left_data_2)
  ** (int64Array.full right un right_data_2)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (index : Int) ,
forall (PreH1 : (a ≠ (0 : Int))) (PreH2 : (vals ≠ (0 : Int))) (PreH3 : (left ≠ (0 : Int))) (PreH4 : (right ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (((@Zlength Int) (sorted)) = n)) (PreH15 : (((@Zlength Int) (keys)) = un)) (PreH16 : (((@Zlength Int) (tail)) = (n - un))) (PreH17 : (((@Zlength Int) (left_data)) = un)) (PreH18 : (((@Zlength Int) (right_data)) = un)) (PreH19 : (Permutation values sorted)) (PreH20 : (increasing sorted)) (PreH21 : (UniqueKeys sorted keys)) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH23 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH24 : ((0 : Int) <= index)) (PreH25 : (index < un)) (PreH26 : (KeyAt keys (Znth i values (0 : Int)) index)) (PreH27 : (RightBuildState values i keys right_data)) (PreH28 : (left_data = ((@repeat_Z Int) ((0 : Int)) (un)))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= i)))) ,
  TT && emp 
|--
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) (index) (((Znth index right_data (0 : Int)) + 1)) (right_data)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) (index) (((Znth index right_data (0 : Int)) + 1)) (right_data)) (0 : Int)) <= (i + 1)))) ” &&
  “ (RightBuildState values (i + 1) keys ((@replace_Znth Int) (index) (((Znth index right_data (0 : Int)) + 1)) (right_data))) ” &&
  “ (UniqueKeys values keys) ” &&
  “ (increasing values) ” &&
  “ (Permutation values values) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (index) (((Znth index right_data (0 : Int)) + 1)) (right_data)))) = un) ” &&
  “ (((@Zlength Int) (left_data)) = un) ”
  &&  emp
)

noncomputable def solver_entail_wit_9_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (index : Int) ,
forall (PreH1 : (a ≠ (0 : Int))) (PreH2 : (vals ≠ (0 : Int))) (PreH3 : (left ≠ (0 : Int))) (PreH4 : (right ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (((@Zlength Int) (sorted)) = n)) (PreH15 : (((@Zlength Int) (keys)) = un)) (PreH16 : (((@Zlength Int) (tail)) = (n - un))) (PreH17 : (((@Zlength Int) (left_data)) = un)) (PreH18 : (((@Zlength Int) (right_data)) = un)) (PreH19 : (Permutation values sorted)) (PreH20 : (increasing sorted)) (PreH21 : (UniqueKeys sorted keys)) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH23 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH24 : ((0 : Int) <= index)) (PreH25 : (index < un)) (PreH26 : (KeyAt keys (Znth i values (0 : Int)) index)) (PreH27 : (RightBuildState values i keys right_data)) (PreH28 : (left_data = ((@repeat_Z Int) ((0 : Int)) (un)))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= i)))) ,
  forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) (index) (((Znth index right_data (0 : Int)) + 1)) (right_data)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) (index) (((Znth index right_data (0 : Int)) + 1)) (right_data)) (0 : Int)) <= (i + 1))))

noncomputable def solver_entail_wit_9_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (index : Int) ,
forall (PreH1 : (a ≠ (0 : Int))) (PreH2 : (vals ≠ (0 : Int))) (PreH3 : (left ≠ (0 : Int))) (PreH4 : (right ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (((@Zlength Int) (sorted)) = n)) (PreH15 : (((@Zlength Int) (keys)) = un)) (PreH16 : (((@Zlength Int) (tail)) = (n - un))) (PreH17 : (((@Zlength Int) (left_data)) = un)) (PreH18 : (((@Zlength Int) (right_data)) = un)) (PreH19 : (Permutation values sorted)) (PreH20 : (increasing sorted)) (PreH21 : (UniqueKeys sorted keys)) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH23 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH24 : ((0 : Int) <= index)) (PreH25 : (index < un)) (PreH26 : (KeyAt keys (Znth i values (0 : Int)) index)) (PreH27 : (RightBuildState values i keys right_data)) (PreH28 : (left_data = ((@repeat_Z Int) ((0 : Int)) (un)))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= i)))) ,
  (RightBuildState values (i + 1) keys ((@replace_Znth Int) (index) (((Znth index right_data (0 : Int)) + 1)) (right_data)))

noncomputable def solver_entail_wit_9_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (index : Int) ,
forall (PreH1 : (a ≠ (0 : Int))) (PreH2 : (vals ≠ (0 : Int))) (PreH3 : (left ≠ (0 : Int))) (PreH4 : (right ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (((@Zlength Int) (sorted)) = n)) (PreH15 : (((@Zlength Int) (keys)) = un)) (PreH16 : (((@Zlength Int) (tail)) = (n - un))) (PreH17 : (((@Zlength Int) (left_data)) = un)) (PreH18 : (((@Zlength Int) (right_data)) = un)) (PreH19 : (Permutation values sorted)) (PreH20 : (increasing sorted)) (PreH21 : (UniqueKeys sorted keys)) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH23 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH24 : ((0 : Int) <= index)) (PreH25 : (index < un)) (PreH26 : (KeyAt keys (Znth i values (0 : Int)) index)) (PreH27 : (RightBuildState values i keys right_data)) (PreH28 : (left_data = ((@repeat_Z Int) ((0 : Int)) (un)))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= i)))) ,
  (UniqueKeys values keys)

noncomputable def solver_entail_wit_9_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (index : Int) ,
forall (PreH1 : (a ≠ (0 : Int))) (PreH2 : (vals ≠ (0 : Int))) (PreH3 : (left ≠ (0 : Int))) (PreH4 : (right ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (((@Zlength Int) (sorted)) = n)) (PreH15 : (((@Zlength Int) (keys)) = un)) (PreH16 : (((@Zlength Int) (tail)) = (n - un))) (PreH17 : (((@Zlength Int) (left_data)) = un)) (PreH18 : (((@Zlength Int) (right_data)) = un)) (PreH19 : (Permutation values sorted)) (PreH20 : (increasing sorted)) (PreH21 : (UniqueKeys sorted keys)) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH23 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH24 : ((0 : Int) <= index)) (PreH25 : (index < un)) (PreH26 : (KeyAt keys (Znth i values (0 : Int)) index)) (PreH27 : (RightBuildState values i keys right_data)) (PreH28 : (left_data = ((@repeat_Z Int) ((0 : Int)) (un)))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= i)))) ,
  (increasing values)

noncomputable def solver_entail_wit_9_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (index : Int) ,
forall (PreH1 : (a ≠ (0 : Int))) (PreH2 : (vals ≠ (0 : Int))) (PreH3 : (left ≠ (0 : Int))) (PreH4 : (right ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (((@Zlength Int) (sorted)) = n)) (PreH15 : (((@Zlength Int) (keys)) = un)) (PreH16 : (((@Zlength Int) (tail)) = (n - un))) (PreH17 : (((@Zlength Int) (left_data)) = un)) (PreH18 : (((@Zlength Int) (right_data)) = un)) (PreH19 : (Permutation values sorted)) (PreH20 : (increasing sorted)) (PreH21 : (UniqueKeys sorted keys)) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH23 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH24 : ((0 : Int) <= index)) (PreH25 : (index < un)) (PreH26 : (KeyAt keys (Znth i values (0 : Int)) index)) (PreH27 : (RightBuildState values i keys right_data)) (PreH28 : (left_data = ((@repeat_Z Int) ((0 : Int)) (un)))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= i)))) ,
  (Permutation values values)

noncomputable def solver_entail_wit_9_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (index : Int) ,
forall (PreH1 : (a ≠ (0 : Int))) (PreH2 : (vals ≠ (0 : Int))) (PreH3 : (left ≠ (0 : Int))) (PreH4 : (right ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (((@Zlength Int) (sorted)) = n)) (PreH15 : (((@Zlength Int) (keys)) = un)) (PreH16 : (((@Zlength Int) (tail)) = (n - un))) (PreH17 : (((@Zlength Int) (left_data)) = un)) (PreH18 : (((@Zlength Int) (right_data)) = un)) (PreH19 : (Permutation values sorted)) (PreH20 : (increasing sorted)) (PreH21 : (UniqueKeys sorted keys)) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH23 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH24 : ((0 : Int) <= index)) (PreH25 : (index < un)) (PreH26 : (KeyAt keys (Znth i values (0 : Int)) index)) (PreH27 : (RightBuildState values i keys right_data)) (PreH28 : (left_data = ((@repeat_Z Int) ((0 : Int)) (un)))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= i)))) ,
  (((@Zlength Int) (((@replace_Znth Int) (index) (((Znth index right_data (0 : Int)) + 1)) (right_data)))) = un)

noncomputable def solver_entail_wit_9_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (index : Int) ,
forall (PreH1 : (a ≠ (0 : Int))) (PreH2 : (vals ≠ (0 : Int))) (PreH3 : (left ≠ (0 : Int))) (PreH4 : (right ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (((@Zlength Int) (sorted)) = n)) (PreH15 : (((@Zlength Int) (keys)) = un)) (PreH16 : (((@Zlength Int) (tail)) = (n - un))) (PreH17 : (((@Zlength Int) (left_data)) = un)) (PreH18 : (((@Zlength Int) (right_data)) = un)) (PreH19 : (Permutation values sorted)) (PreH20 : (increasing sorted)) (PreH21 : (UniqueKeys sorted keys)) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH23 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH24 : ((0 : Int) <= index)) (PreH25 : (index < un)) (PreH26 : (KeyAt keys (Znth i values (0 : Int)) index)) (PreH27 : (RightBuildState values i keys right_data)) (PreH28 : (left_data = ((@repeat_Z Int) ((0 : Int)) (un)))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= i)))) ,
  (((@Zlength Int) (left_data)) = un)

noncomputable def solver_entail_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (left ≠ (0 : Int))) (PreH5 : (right ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (((@Zlength Int) (sorted)) = n)) (PreH14 : (((@Zlength Int) (keys)) = un)) (PreH15 : (((@Zlength Int) (tail)) = (n - un))) (PreH16 : (((@Zlength Int) (left_data)) = un)) (PreH17 : (((@Zlength Int) (right_data)) = un)) (PreH18 : (Permutation values sorted)) (PreH19 : (increasing sorted)) (PreH20 : (UniqueKeys sorted keys)) (PreH21 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= n)) (PreH25 : (RightBuildState values i keys right_data)) (PreH26 : (left_data = ((@repeat_Z Int) ((0 : Int)) (un)))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= i)))) ,
  (int64Array.full input n values)
  ** (int64Array.full a n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)
  ** (int64Array.full right un right_data)
|--
  EX sorted_2 : (List Int), EX keys_2 : (List Int), EX tail_2 : (List Int), EX left_data_2 : (List Int), EX right_data_2 : (List Int),
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (left ≠ (0 : Int)) ” &&
  “ (right ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ (((@Zlength Int) (sorted_2)) = n) ” &&
  “ (((@Zlength Int) (keys_2)) = un) ” &&
  “ (((@Zlength Int) (tail_2)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data_2)) = un) ” &&
  “ (((@Zlength Int) (right_data_2)) = un) ” &&
  “ (Permutation values sorted_2) ” &&
  “ (increasing sorted_2) ” &&
  “ (UniqueKeys sorted_2 keys_2) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys_2 (0 : Int))) ∧ ((Znth j keys_2 (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((n * n) * n)) ” &&
  “ (CountingState k values (0 : Int) keys_2 left_data_2 right_data_2 (0 : Int)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data_2 (0 : Int))) ∧ ((Znth j left_data_2 (0 : Int)) <= (0 : Int)))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data_2 (0 : Int))) ∧ ((Znth j right_data_2 (0 : Int)) <= (n - (0 : Int))))) ”
  &&  (int64Array.full input n values)
  ** (int64Array.full a n values)
  ** (int64Array.seg vals (0 : Int) un keys_2)
  ** (int64Array.seg vals un n tail_2)
  ** (int64Array.full left un left_data_2)
  ** (int64Array.full right un right_data_2)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (left ≠ (0 : Int))) (PreH5 : (right ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (((@Zlength Int) (sorted)) = n)) (PreH14 : (((@Zlength Int) (keys)) = un)) (PreH15 : (((@Zlength Int) (tail)) = (n - un))) (PreH16 : (((@Zlength Int) (left_data)) = un)) (PreH17 : (((@Zlength Int) (right_data)) = un)) (PreH18 : (Permutation values sorted)) (PreH19 : (increasing sorted)) (PreH20 : (UniqueKeys sorted keys)) (PreH21 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= n)) (PreH25 : (RightBuildState values i keys right_data)) (PreH26 : (left_data = ((@repeat_Z Int) ((0 : Int)) (un)))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= i)))) ,
  TT && emp 
|--
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (((@Zlength Int) (values)) - (0 : Int))))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@repeat_Z Int) ((0 : Int)) (un)) (0 : Int))) ∧ ((Znth j ((@repeat_Z Int) ((0 : Int)) (un)) (0 : Int)) <= (0 : Int)))) ” &&
  “ (CountingState k values (0 : Int) keys left_data right_data (0 : Int)) ” &&
  “ (UniqueKeys values keys) ” &&
  “ (increasing values) ” &&
  “ (Permutation values values) ”
  &&  emp
)

noncomputable def solver_entail_wit_10_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (left ≠ (0 : Int))) (PreH5 : (right ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (((@Zlength Int) (sorted)) = n)) (PreH14 : (((@Zlength Int) (keys)) = un)) (PreH15 : (((@Zlength Int) (tail)) = (n - un))) (PreH16 : (((@Zlength Int) (left_data)) = un)) (PreH17 : (((@Zlength Int) (right_data)) = un)) (PreH18 : (Permutation values sorted)) (PreH19 : (increasing sorted)) (PreH20 : (UniqueKeys sorted keys)) (PreH21 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= n)) (PreH25 : (RightBuildState values i keys right_data)) (PreH26 : (left_data = ((@repeat_Z Int) ((0 : Int)) (un)))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= i)))) ,
  forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (((@Zlength Int) (values)) - (0 : Int)))))

noncomputable def solver_entail_wit_10_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (left ≠ (0 : Int))) (PreH5 : (right ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (((@Zlength Int) (sorted)) = n)) (PreH14 : (((@Zlength Int) (keys)) = un)) (PreH15 : (((@Zlength Int) (tail)) = (n - un))) (PreH16 : (((@Zlength Int) (left_data)) = un)) (PreH17 : (((@Zlength Int) (right_data)) = un)) (PreH18 : (Permutation values sorted)) (PreH19 : (increasing sorted)) (PreH20 : (UniqueKeys sorted keys)) (PreH21 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= n)) (PreH25 : (RightBuildState values i keys right_data)) (PreH26 : (left_data = ((@repeat_Z Int) ((0 : Int)) (un)))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= i)))) ,
  forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@repeat_Z Int) ((0 : Int)) (un)) (0 : Int))) ∧ ((Znth j ((@repeat_Z Int) ((0 : Int)) (un)) (0 : Int)) <= (0 : Int))))

noncomputable def solver_entail_wit_10_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (left ≠ (0 : Int))) (PreH5 : (right ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (((@Zlength Int) (sorted)) = n)) (PreH14 : (((@Zlength Int) (keys)) = un)) (PreH15 : (((@Zlength Int) (tail)) = (n - un))) (PreH16 : (((@Zlength Int) (left_data)) = un)) (PreH17 : (((@Zlength Int) (right_data)) = un)) (PreH18 : (Permutation values sorted)) (PreH19 : (increasing sorted)) (PreH20 : (UniqueKeys sorted keys)) (PreH21 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= n)) (PreH25 : (RightBuildState values i keys right_data)) (PreH26 : (left_data = ((@repeat_Z Int) ((0 : Int)) (un)))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= i)))) ,
  (CountingState k values (0 : Int) keys left_data right_data (0 : Int))

noncomputable def solver_entail_wit_10_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (left ≠ (0 : Int))) (PreH5 : (right ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (((@Zlength Int) (sorted)) = n)) (PreH14 : (((@Zlength Int) (keys)) = un)) (PreH15 : (((@Zlength Int) (tail)) = (n - un))) (PreH16 : (((@Zlength Int) (left_data)) = un)) (PreH17 : (((@Zlength Int) (right_data)) = un)) (PreH18 : (Permutation values sorted)) (PreH19 : (increasing sorted)) (PreH20 : (UniqueKeys sorted keys)) (PreH21 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= n)) (PreH25 : (RightBuildState values i keys right_data)) (PreH26 : (left_data = ((@repeat_Z Int) ((0 : Int)) (un)))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= i)))) ,
  (UniqueKeys values keys)

noncomputable def solver_entail_wit_10_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (left ≠ (0 : Int))) (PreH5 : (right ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (((@Zlength Int) (sorted)) = n)) (PreH14 : (((@Zlength Int) (keys)) = un)) (PreH15 : (((@Zlength Int) (tail)) = (n - un))) (PreH16 : (((@Zlength Int) (left_data)) = un)) (PreH17 : (((@Zlength Int) (right_data)) = un)) (PreH18 : (Permutation values sorted)) (PreH19 : (increasing sorted)) (PreH20 : (UniqueKeys sorted keys)) (PreH21 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= n)) (PreH25 : (RightBuildState values i keys right_data)) (PreH26 : (left_data = ((@repeat_Z Int) ((0 : Int)) (un)))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= i)))) ,
  (increasing values)

noncomputable def solver_entail_wit_10_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (left ≠ (0 : Int))) (PreH5 : (right ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (((@Zlength Int) (sorted)) = n)) (PreH14 : (((@Zlength Int) (keys)) = un)) (PreH15 : (((@Zlength Int) (tail)) = (n - un))) (PreH16 : (((@Zlength Int) (left_data)) = un)) (PreH17 : (((@Zlength Int) (right_data)) = un)) (PreH18 : (Permutation values sorted)) (PreH19 : (increasing sorted)) (PreH20 : (UniqueKeys sorted keys)) (PreH21 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= n)) (PreH25 : (RightBuildState values i keys right_data)) (PreH26 : (left_data = ((@repeat_Z Int) ((0 : Int)) (un)))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= i)))) ,
  (Permutation values values)

noncomputable def solver_entail_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= un)) (PreH3 : (LowerBoundResult keys (Znth i values (0 : Int)) retval)) (PreH4 : (i < n)) (PreH5 : (a ≠ (0 : Int))) (PreH6 : (vals ≠ (0 : Int))) (PreH7 : (left ≠ (0 : Int))) (PreH8 : (right ≠ (0 : Int))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (1 <= k)) (PreH11 : (k <= 200000)) (PreH12 : (1 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (1 <= un)) (PreH15 : (un <= n)) (PreH16 : (((@Zlength Int) (sorted)) = n)) (PreH17 : (((@Zlength Int) (keys)) = un)) (PreH18 : (((@Zlength Int) (tail)) = (n - un))) (PreH19 : (((@Zlength Int) (left_data)) = un)) (PreH20 : (((@Zlength Int) (right_data)) = un)) (PreH21 : (Permutation values sorted)) (PreH22 : (increasing sorted)) (PreH23 : (UniqueKeys sorted keys)) (PreH24 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH26 : ((0 : Int) <= i)) (PreH27 : (i <= n)) (PreH28 : ((0 : Int) <= ans)) (PreH29 : (ans <= ((n * n) * n))) (PreH30 : (CountingState k values i keys left_data right_data ans)) (PreH31 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH32 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)
  ** (int64Array.full right un right_data)
|--
  EX sorted_2 : (List Int), EX keys_2 : (List Int), EX tail_2 : (List Int), EX left_data_2 : (List Int), EX right_data_2 : (List Int),
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (left ≠ (0 : Int)) ” &&
  “ (right ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= ((n * n) * n)) ” &&
  “ (((@Zlength Int) (sorted_2)) = n) ” &&
  “ (((@Zlength Int) (keys_2)) = un) ” &&
  “ (((@Zlength Int) (tail_2)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data_2)) = un) ” &&
  “ (((@Zlength Int) (right_data_2)) = un) ” &&
  “ (Permutation values sorted_2) ” &&
  “ (increasing sorted_2) ” &&
  “ (UniqueKeys sorted_2 keys_2) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys_2 (0 : Int))) ∧ ((Znth j keys_2 (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < un) ” &&
  “ (KeyAt keys_2 (Znth i values (0 : Int)) retval) ” &&
  “ (CountingState k values i keys_2 left_data_2 right_data_2 ans) ” &&
  “ (1 <= (Znth retval right_data_2 (0 : Int))) ” &&
  “ ((Znth retval right_data_2 (0 : Int)) <= (n - i)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data_2 (0 : Int))) ∧ ((Znth j left_data_2 (0 : Int)) <= i))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data_2 (0 : Int))) ∧ ((Znth j right_data_2 (0 : Int)) <= (n - i)))) ”
  &&  (int64Array.full input n values)
  ** (int64Array.full a n values)
  ** (int64Array.seg vals (0 : Int) un keys_2)
  ** (int64Array.seg vals un n tail_2)
  ** (int64Array.full left un left_data_2)
  ** (int64Array.full right un right_data_2)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= un)) (PreH3 : (LowerBoundResult keys (Znth i values (0 : Int)) retval)) (PreH4 : (i < n)) (PreH5 : (a ≠ (0 : Int))) (PreH6 : (vals ≠ (0 : Int))) (PreH7 : (left ≠ (0 : Int))) (PreH8 : (right ≠ (0 : Int))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (1 <= k)) (PreH11 : (k <= 200000)) (PreH12 : (1 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (1 <= un)) (PreH15 : (un <= n)) (PreH16 : (((@Zlength Int) (sorted)) = n)) (PreH17 : (((@Zlength Int) (keys)) = un)) (PreH18 : (((@Zlength Int) (tail)) = (n - un))) (PreH19 : (((@Zlength Int) (left_data)) = un)) (PreH20 : (((@Zlength Int) (right_data)) = un)) (PreH21 : (Permutation values sorted)) (PreH22 : (increasing sorted)) (PreH23 : (UniqueKeys sorted keys)) (PreH24 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH26 : ((0 : Int) <= i)) (PreH27 : (i <= n)) (PreH28 : ((0 : Int) <= ans)) (PreH29 : (ans <= ((n * n) * n))) (PreH30 : (CountingState k values i keys left_data right_data ans)) (PreH31 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH32 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  TT && emp 
|--
  “ ((Znth retval right_data (0 : Int)) <= (n - i)) ” &&
  “ (1 <= (Znth retval right_data (0 : Int))) ” &&
  “ (KeyAt keys (Znth i values (0 : Int)) retval) ” &&
  “ (retval < un) ” &&
  “ (UniqueKeys values keys) ” &&
  “ (increasing values) ” &&
  “ (Permutation values values) ”
  &&  emp
)

noncomputable def solver_entail_wit_11_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= un)) (PreH3 : (LowerBoundResult keys (Znth i values (0 : Int)) retval)) (PreH4 : (i < n)) (PreH5 : (a ≠ (0 : Int))) (PreH6 : (vals ≠ (0 : Int))) (PreH7 : (left ≠ (0 : Int))) (PreH8 : (right ≠ (0 : Int))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (1 <= k)) (PreH11 : (k <= 200000)) (PreH12 : (1 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (1 <= un)) (PreH15 : (un <= n)) (PreH16 : (((@Zlength Int) (sorted)) = n)) (PreH17 : (((@Zlength Int) (keys)) = un)) (PreH18 : (((@Zlength Int) (tail)) = (n - un))) (PreH19 : (((@Zlength Int) (left_data)) = un)) (PreH20 : (((@Zlength Int) (right_data)) = un)) (PreH21 : (Permutation values sorted)) (PreH22 : (increasing sorted)) (PreH23 : (UniqueKeys sorted keys)) (PreH24 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH26 : ((0 : Int) <= i)) (PreH27 : (i <= n)) (PreH28 : ((0 : Int) <= ans)) (PreH29 : (ans <= ((n * n) * n))) (PreH30 : (CountingState k values i keys left_data right_data ans)) (PreH31 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH32 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  ((Znth retval right_data (0 : Int)) <= (n - i))

noncomputable def solver_entail_wit_11_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= un)) (PreH3 : (LowerBoundResult keys (Znth i values (0 : Int)) retval)) (PreH4 : (i < n)) (PreH5 : (a ≠ (0 : Int))) (PreH6 : (vals ≠ (0 : Int))) (PreH7 : (left ≠ (0 : Int))) (PreH8 : (right ≠ (0 : Int))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (1 <= k)) (PreH11 : (k <= 200000)) (PreH12 : (1 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (1 <= un)) (PreH15 : (un <= n)) (PreH16 : (((@Zlength Int) (sorted)) = n)) (PreH17 : (((@Zlength Int) (keys)) = un)) (PreH18 : (((@Zlength Int) (tail)) = (n - un))) (PreH19 : (((@Zlength Int) (left_data)) = un)) (PreH20 : (((@Zlength Int) (right_data)) = un)) (PreH21 : (Permutation values sorted)) (PreH22 : (increasing sorted)) (PreH23 : (UniqueKeys sorted keys)) (PreH24 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH26 : ((0 : Int) <= i)) (PreH27 : (i <= n)) (PreH28 : ((0 : Int) <= ans)) (PreH29 : (ans <= ((n * n) * n))) (PreH30 : (CountingState k values i keys left_data right_data ans)) (PreH31 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH32 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (1 <= (Znth retval right_data (0 : Int)))

noncomputable def solver_entail_wit_11_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= un)) (PreH3 : (LowerBoundResult keys (Znth i values (0 : Int)) retval)) (PreH4 : (i < n)) (PreH5 : (a ≠ (0 : Int))) (PreH6 : (vals ≠ (0 : Int))) (PreH7 : (left ≠ (0 : Int))) (PreH8 : (right ≠ (0 : Int))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (1 <= k)) (PreH11 : (k <= 200000)) (PreH12 : (1 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (1 <= un)) (PreH15 : (un <= n)) (PreH16 : (((@Zlength Int) (sorted)) = n)) (PreH17 : (((@Zlength Int) (keys)) = un)) (PreH18 : (((@Zlength Int) (tail)) = (n - un))) (PreH19 : (((@Zlength Int) (left_data)) = un)) (PreH20 : (((@Zlength Int) (right_data)) = un)) (PreH21 : (Permutation values sorted)) (PreH22 : (increasing sorted)) (PreH23 : (UniqueKeys sorted keys)) (PreH24 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH26 : ((0 : Int) <= i)) (PreH27 : (i <= n)) (PreH28 : ((0 : Int) <= ans)) (PreH29 : (ans <= ((n * n) * n))) (PreH30 : (CountingState k values i keys left_data right_data ans)) (PreH31 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH32 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (KeyAt keys (Znth i values (0 : Int)) retval)

noncomputable def solver_entail_wit_11_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= un)) (PreH3 : (LowerBoundResult keys (Znth i values (0 : Int)) retval)) (PreH4 : (i < n)) (PreH5 : (a ≠ (0 : Int))) (PreH6 : (vals ≠ (0 : Int))) (PreH7 : (left ≠ (0 : Int))) (PreH8 : (right ≠ (0 : Int))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (1 <= k)) (PreH11 : (k <= 200000)) (PreH12 : (1 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (1 <= un)) (PreH15 : (un <= n)) (PreH16 : (((@Zlength Int) (sorted)) = n)) (PreH17 : (((@Zlength Int) (keys)) = un)) (PreH18 : (((@Zlength Int) (tail)) = (n - un))) (PreH19 : (((@Zlength Int) (left_data)) = un)) (PreH20 : (((@Zlength Int) (right_data)) = un)) (PreH21 : (Permutation values sorted)) (PreH22 : (increasing sorted)) (PreH23 : (UniqueKeys sorted keys)) (PreH24 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH26 : ((0 : Int) <= i)) (PreH27 : (i <= n)) (PreH28 : ((0 : Int) <= ans)) (PreH29 : (ans <= ((n * n) * n))) (PreH30 : (CountingState k values i keys left_data right_data ans)) (PreH31 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH32 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (retval < un)

noncomputable def solver_entail_wit_11_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= un)) (PreH3 : (LowerBoundResult keys (Znth i values (0 : Int)) retval)) (PreH4 : (i < n)) (PreH5 : (a ≠ (0 : Int))) (PreH6 : (vals ≠ (0 : Int))) (PreH7 : (left ≠ (0 : Int))) (PreH8 : (right ≠ (0 : Int))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (1 <= k)) (PreH11 : (k <= 200000)) (PreH12 : (1 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (1 <= un)) (PreH15 : (un <= n)) (PreH16 : (((@Zlength Int) (sorted)) = n)) (PreH17 : (((@Zlength Int) (keys)) = un)) (PreH18 : (((@Zlength Int) (tail)) = (n - un))) (PreH19 : (((@Zlength Int) (left_data)) = un)) (PreH20 : (((@Zlength Int) (right_data)) = un)) (PreH21 : (Permutation values sorted)) (PreH22 : (increasing sorted)) (PreH23 : (UniqueKeys sorted keys)) (PreH24 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH26 : ((0 : Int) <= i)) (PreH27 : (i <= n)) (PreH28 : ((0 : Int) <= ans)) (PreH29 : (ans <= ((n * n) * n))) (PreH30 : (CountingState k values i keys left_data right_data ans)) (PreH31 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH32 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (UniqueKeys values keys)

noncomputable def solver_entail_wit_11_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= un)) (PreH3 : (LowerBoundResult keys (Znth i values (0 : Int)) retval)) (PreH4 : (i < n)) (PreH5 : (a ≠ (0 : Int))) (PreH6 : (vals ≠ (0 : Int))) (PreH7 : (left ≠ (0 : Int))) (PreH8 : (right ≠ (0 : Int))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (1 <= k)) (PreH11 : (k <= 200000)) (PreH12 : (1 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (1 <= un)) (PreH15 : (un <= n)) (PreH16 : (((@Zlength Int) (sorted)) = n)) (PreH17 : (((@Zlength Int) (keys)) = un)) (PreH18 : (((@Zlength Int) (tail)) = (n - un))) (PreH19 : (((@Zlength Int) (left_data)) = un)) (PreH20 : (((@Zlength Int) (right_data)) = un)) (PreH21 : (Permutation values sorted)) (PreH22 : (increasing sorted)) (PreH23 : (UniqueKeys sorted keys)) (PreH24 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH26 : ((0 : Int) <= i)) (PreH27 : (i <= n)) (PreH28 : ((0 : Int) <= ans)) (PreH29 : (ans <= ((n * n) * n))) (PreH30 : (CountingState k values i keys left_data right_data ans)) (PreH31 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH32 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (increasing values)

noncomputable def solver_entail_wit_11_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= un)) (PreH3 : (LowerBoundResult keys (Znth i values (0 : Int)) retval)) (PreH4 : (i < n)) (PreH5 : (a ≠ (0 : Int))) (PreH6 : (vals ≠ (0 : Int))) (PreH7 : (left ≠ (0 : Int))) (PreH8 : (right ≠ (0 : Int))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (1 <= k)) (PreH11 : (k <= 200000)) (PreH12 : (1 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (1 <= un)) (PreH15 : (un <= n)) (PreH16 : (((@Zlength Int) (sorted)) = n)) (PreH17 : (((@Zlength Int) (keys)) = un)) (PreH18 : (((@Zlength Int) (tail)) = (n - un))) (PreH19 : (((@Zlength Int) (left_data)) = un)) (PreH20 : (((@Zlength Int) (right_data)) = un)) (PreH21 : (Permutation values sorted)) (PreH22 : (increasing sorted)) (PreH23 : (UniqueKeys sorted keys)) (PreH24 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH26 : ((0 : Int) <= i)) (PreH27 : (i <= n)) (PreH28 : ((0 : Int) <= ans)) (PreH29 : (ans <= ((n * n) * n))) (PreH30 : (CountingState k values i keys left_data right_data ans)) (PreH31 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH32 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (Permutation values values)

noncomputable def solver_entail_wit_12_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) = ((Znth i values (0 : Int)) * k))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH4 : (retval < un)) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH11 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH12 : (a ≠ (0 : Int))) (PreH13 : (vals ≠ (0 : Int))) (PreH14 : (left ≠ (0 : Int))) (PreH15 : (right ≠ (0 : Int))) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (((@Zlength Int) (sorted)) = n)) (PreH28 : (((@Zlength Int) (keys)) = un)) (PreH29 : (((@Zlength Int) (tail)) = (n - un))) (PreH30 : (((@Zlength Int) (left_data)) = un)) (PreH31 : (((@Zlength Int) (right_data)) = un)) (PreH32 : (Permutation values sorted)) (PreH33 : (increasing sorted)) (PreH34 : (UniqueKeys sorted keys)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH37 : ((0 : Int) <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH40 : (CountingState k values i keys left_data right_data ans)) (PreH41 : (1 <= (Znth ix right_data (0 : Int)))) (PreH42 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full left un ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)))
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
|--
  EX sorted_2 : (List Int), EX keys_2 : (List Int), EX tail_2 : (List Int), EX left_data_2 : (List Int), EX right_data_2 : (List Int),
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (left ≠ (0 : Int)) ” &&
  “ (right ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ (((@Zlength Int) (sorted_2)) = n) ” &&
  “ (((@Zlength Int) (keys_2)) = un) ” &&
  “ (((@Zlength Int) (tail_2)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data_2)) = un) ” &&
  “ (((@Zlength Int) (right_data_2)) = un) ” &&
  “ (Permutation values sorted_2) ” &&
  “ (increasing sorted_2) ” &&
  “ (UniqueKeys sorted_2 keys_2) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys_2 (0 : Int))) ∧ ((Znth j keys_2 (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= (ans + ((Znth retval left_data (0 : Int)) * (Znth retval_2 ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int))))) ” &&
  “ ((ans + ((Znth retval left_data (0 : Int)) * (Znth retval_2 ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int)))) <= ((n * n) * n)) ” &&
  “ (CountingState k values (i + 1) keys_2 left_data_2 right_data_2 (ans + ((Znth retval left_data (0 : Int)) * (Znth retval_2 ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int))))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data_2 (0 : Int))) ∧ ((Znth j left_data_2 (0 : Int)) <= (i + 1)))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data_2 (0 : Int))) ∧ ((Znth j right_data_2 (0 : Int)) <= (n - (i + 1))))) ”
  &&  (int64Array.full input n values)
  ** (int64Array.full a n values)
  ** (int64Array.seg vals (0 : Int) un keys_2)
  ** (int64Array.seg vals un n tail_2)
  ** (int64Array.full left un left_data_2)
  ** (int64Array.full right un right_data_2)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) = ((Znth i values (0 : Int)) * k))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH4 : (retval < un)) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH11 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH12 : (a ≠ (0 : Int))) (PreH13 : (vals ≠ (0 : Int))) (PreH14 : (left ≠ (0 : Int))) (PreH15 : (right ≠ (0 : Int))) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (((@Zlength Int) (sorted)) = n)) (PreH28 : (((@Zlength Int) (keys)) = un)) (PreH29 : (((@Zlength Int) (tail)) = (n - un))) (PreH30 : (((@Zlength Int) (left_data)) = un)) (PreH31 : (((@Zlength Int) (right_data)) = un)) (PreH32 : (Permutation values sorted)) (PreH33 : (increasing sorted)) (PreH34 : (UniqueKeys sorted keys)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH37 : ((0 : Int) <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH40 : (CountingState k values i keys left_data right_data ans)) (PreH41 : (1 <= (Znth ix right_data (0 : Int)))) (PreH42 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  TT && emp 
|--
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int)) <= (((@Zlength Int) (values)) - (i + 1))))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) (0 : Int)) <= (i + 1)))) ” &&
  “ (CountingState k values (i + 1) keys ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (ans + ((Znth retval left_data (0 : Int)) * (Znth retval_2 ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int))))) ” &&
  “ ((ans + ((Znth retval left_data (0 : Int)) * (Znth retval_2 ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int)))) <= ((n * n) * n)) ” &&
  “ ((0 : Int) <= (ans + ((Znth retval left_data (0 : Int)) * (Znth retval_2 ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int))))) ” &&
  “ (UniqueKeys values keys) ” &&
  “ (increasing values) ” &&
  “ (Permutation values values) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))) = un) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)))) = un) ”
  &&  emp
)

noncomputable def solver_entail_wit_12_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) = ((Znth i values (0 : Int)) * k))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH4 : (retval < un)) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH11 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH12 : (a ≠ (0 : Int))) (PreH13 : (vals ≠ (0 : Int))) (PreH14 : (left ≠ (0 : Int))) (PreH15 : (right ≠ (0 : Int))) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (((@Zlength Int) (sorted)) = n)) (PreH28 : (((@Zlength Int) (keys)) = un)) (PreH29 : (((@Zlength Int) (tail)) = (n - un))) (PreH30 : (((@Zlength Int) (left_data)) = un)) (PreH31 : (((@Zlength Int) (right_data)) = un)) (PreH32 : (Permutation values sorted)) (PreH33 : (increasing sorted)) (PreH34 : (UniqueKeys sorted keys)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH37 : ((0 : Int) <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH40 : (CountingState k values i keys left_data right_data ans)) (PreH41 : (1 <= (Znth ix right_data (0 : Int)))) (PreH42 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int)) <= (((@Zlength Int) (values)) - (i + 1)))))

noncomputable def solver_entail_wit_12_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) = ((Znth i values (0 : Int)) * k))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH4 : (retval < un)) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH11 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH12 : (a ≠ (0 : Int))) (PreH13 : (vals ≠ (0 : Int))) (PreH14 : (left ≠ (0 : Int))) (PreH15 : (right ≠ (0 : Int))) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (((@Zlength Int) (sorted)) = n)) (PreH28 : (((@Zlength Int) (keys)) = un)) (PreH29 : (((@Zlength Int) (tail)) = (n - un))) (PreH30 : (((@Zlength Int) (left_data)) = un)) (PreH31 : (((@Zlength Int) (right_data)) = un)) (PreH32 : (Permutation values sorted)) (PreH33 : (increasing sorted)) (PreH34 : (UniqueKeys sorted keys)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH37 : ((0 : Int) <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH40 : (CountingState k values i keys left_data right_data ans)) (PreH41 : (1 <= (Znth ix right_data (0 : Int)))) (PreH42 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) (0 : Int)) <= (i + 1))))

noncomputable def solver_entail_wit_12_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) = ((Znth i values (0 : Int)) * k))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH4 : (retval < un)) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH11 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH12 : (a ≠ (0 : Int))) (PreH13 : (vals ≠ (0 : Int))) (PreH14 : (left ≠ (0 : Int))) (PreH15 : (right ≠ (0 : Int))) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (((@Zlength Int) (sorted)) = n)) (PreH28 : (((@Zlength Int) (keys)) = un)) (PreH29 : (((@Zlength Int) (tail)) = (n - un))) (PreH30 : (((@Zlength Int) (left_data)) = un)) (PreH31 : (((@Zlength Int) (right_data)) = un)) (PreH32 : (Permutation values sorted)) (PreH33 : (increasing sorted)) (PreH34 : (UniqueKeys sorted keys)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH37 : ((0 : Int) <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH40 : (CountingState k values i keys left_data right_data ans)) (PreH41 : (1 <= (Znth ix right_data (0 : Int)))) (PreH42 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (CountingState k values (i + 1) keys ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (ans + ((Znth retval left_data (0 : Int)) * (Znth retval_2 ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int)))))

noncomputable def solver_entail_wit_12_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) = ((Znth i values (0 : Int)) * k))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH4 : (retval < un)) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH11 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH12 : (a ≠ (0 : Int))) (PreH13 : (vals ≠ (0 : Int))) (PreH14 : (left ≠ (0 : Int))) (PreH15 : (right ≠ (0 : Int))) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (((@Zlength Int) (sorted)) = n)) (PreH28 : (((@Zlength Int) (keys)) = un)) (PreH29 : (((@Zlength Int) (tail)) = (n - un))) (PreH30 : (((@Zlength Int) (left_data)) = un)) (PreH31 : (((@Zlength Int) (right_data)) = un)) (PreH32 : (Permutation values sorted)) (PreH33 : (increasing sorted)) (PreH34 : (UniqueKeys sorted keys)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH37 : ((0 : Int) <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH40 : (CountingState k values i keys left_data right_data ans)) (PreH41 : (1 <= (Znth ix right_data (0 : Int)))) (PreH42 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  ((ans + ((Znth retval left_data (0 : Int)) * (Znth retval_2 ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int)))) <= ((n * n) * n))

noncomputable def solver_entail_wit_12_1_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) = ((Znth i values (0 : Int)) * k))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH4 : (retval < un)) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH11 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH12 : (a ≠ (0 : Int))) (PreH13 : (vals ≠ (0 : Int))) (PreH14 : (left ≠ (0 : Int))) (PreH15 : (right ≠ (0 : Int))) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (((@Zlength Int) (sorted)) = n)) (PreH28 : (((@Zlength Int) (keys)) = un)) (PreH29 : (((@Zlength Int) (tail)) = (n - un))) (PreH30 : (((@Zlength Int) (left_data)) = un)) (PreH31 : (((@Zlength Int) (right_data)) = un)) (PreH32 : (Permutation values sorted)) (PreH33 : (increasing sorted)) (PreH34 : (UniqueKeys sorted keys)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH37 : ((0 : Int) <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH40 : (CountingState k values i keys left_data right_data ans)) (PreH41 : (1 <= (Znth ix right_data (0 : Int)))) (PreH42 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  ((0 : Int) <= (ans + ((Znth retval left_data (0 : Int)) * (Znth retval_2 ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int)))))

noncomputable def solver_entail_wit_12_1_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) = ((Znth i values (0 : Int)) * k))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH4 : (retval < un)) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH11 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH12 : (a ≠ (0 : Int))) (PreH13 : (vals ≠ (0 : Int))) (PreH14 : (left ≠ (0 : Int))) (PreH15 : (right ≠ (0 : Int))) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (((@Zlength Int) (sorted)) = n)) (PreH28 : (((@Zlength Int) (keys)) = un)) (PreH29 : (((@Zlength Int) (tail)) = (n - un))) (PreH30 : (((@Zlength Int) (left_data)) = un)) (PreH31 : (((@Zlength Int) (right_data)) = un)) (PreH32 : (Permutation values sorted)) (PreH33 : (increasing sorted)) (PreH34 : (UniqueKeys sorted keys)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH37 : ((0 : Int) <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH40 : (CountingState k values i keys left_data right_data ans)) (PreH41 : (1 <= (Znth ix right_data (0 : Int)))) (PreH42 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (UniqueKeys values keys)

noncomputable def solver_entail_wit_12_1_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) = ((Znth i values (0 : Int)) * k))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH4 : (retval < un)) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH11 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH12 : (a ≠ (0 : Int))) (PreH13 : (vals ≠ (0 : Int))) (PreH14 : (left ≠ (0 : Int))) (PreH15 : (right ≠ (0 : Int))) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (((@Zlength Int) (sorted)) = n)) (PreH28 : (((@Zlength Int) (keys)) = un)) (PreH29 : (((@Zlength Int) (tail)) = (n - un))) (PreH30 : (((@Zlength Int) (left_data)) = un)) (PreH31 : (((@Zlength Int) (right_data)) = un)) (PreH32 : (Permutation values sorted)) (PreH33 : (increasing sorted)) (PreH34 : (UniqueKeys sorted keys)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH37 : ((0 : Int) <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH40 : (CountingState k values i keys left_data right_data ans)) (PreH41 : (1 <= (Znth ix right_data (0 : Int)))) (PreH42 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (increasing values)

noncomputable def solver_entail_wit_12_1_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) = ((Znth i values (0 : Int)) * k))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH4 : (retval < un)) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH11 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH12 : (a ≠ (0 : Int))) (PreH13 : (vals ≠ (0 : Int))) (PreH14 : (left ≠ (0 : Int))) (PreH15 : (right ≠ (0 : Int))) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (((@Zlength Int) (sorted)) = n)) (PreH28 : (((@Zlength Int) (keys)) = un)) (PreH29 : (((@Zlength Int) (tail)) = (n - un))) (PreH30 : (((@Zlength Int) (left_data)) = un)) (PreH31 : (((@Zlength Int) (right_data)) = un)) (PreH32 : (Permutation values sorted)) (PreH33 : (increasing sorted)) (PreH34 : (UniqueKeys sorted keys)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH37 : ((0 : Int) <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH40 : (CountingState k values i keys left_data right_data ans)) (PreH41 : (1 <= (Znth ix right_data (0 : Int)))) (PreH42 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (Permutation values values)

noncomputable def solver_entail_wit_12_1_split_goal_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) = ((Znth i values (0 : Int)) * k))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH4 : (retval < un)) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH11 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH12 : (a ≠ (0 : Int))) (PreH13 : (vals ≠ (0 : Int))) (PreH14 : (left ≠ (0 : Int))) (PreH15 : (right ≠ (0 : Int))) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (((@Zlength Int) (sorted)) = n)) (PreH28 : (((@Zlength Int) (keys)) = un)) (PreH29 : (((@Zlength Int) (tail)) = (n - un))) (PreH30 : (((@Zlength Int) (left_data)) = un)) (PreH31 : (((@Zlength Int) (right_data)) = un)) (PreH32 : (Permutation values sorted)) (PreH33 : (increasing sorted)) (PreH34 : (UniqueKeys sorted keys)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH37 : ((0 : Int) <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH40 : (CountingState k values i keys left_data right_data ans)) (PreH41 : (1 <= (Znth ix right_data (0 : Int)))) (PreH42 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (((@Zlength Int) (((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))) = un)

noncomputable def solver_entail_wit_12_1_split_goal_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) = ((Znth i values (0 : Int)) * k))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH4 : (retval < un)) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH11 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH12 : (a ≠ (0 : Int))) (PreH13 : (vals ≠ (0 : Int))) (PreH14 : (left ≠ (0 : Int))) (PreH15 : (right ≠ (0 : Int))) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (((@Zlength Int) (sorted)) = n)) (PreH28 : (((@Zlength Int) (keys)) = un)) (PreH29 : (((@Zlength Int) (tail)) = (n - un))) (PreH30 : (((@Zlength Int) (left_data)) = un)) (PreH31 : (((@Zlength Int) (right_data)) = un)) (PreH32 : (Permutation values sorted)) (PreH33 : (increasing sorted)) (PreH34 : (UniqueKeys sorted keys)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH37 : ((0 : Int) <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH40 : (CountingState k values i keys left_data right_data ans)) (PreH41 : (1 <= (Znth ix right_data (0 : Int)))) (PreH42 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (((@Zlength Int) (((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)))) = un)

noncomputable def solver_entail_wit_12_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 >= un)) (PreH2 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH3 : (retval < un)) (PreH4 : ((0 : Int) <= retval_2)) (PreH5 : (retval_2 <= un)) (PreH6 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH7 : ((0 : Int) <= retval)) (PreH8 : (retval <= un)) (PreH9 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH10 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH11 : (a ≠ (0 : Int))) (PreH12 : (vals ≠ (0 : Int))) (PreH13 : (left ≠ (0 : Int))) (PreH14 : (right ≠ (0 : Int))) (PreH15 : (n = ((@Zlength Int) (values)))) (PreH16 : (1 <= k)) (PreH17 : (k <= 200000)) (PreH18 : (1 <= n)) (PreH19 : (n <= 200000)) (PreH20 : (1 <= un)) (PreH21 : (un <= n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i < n)) (PreH24 : ((0 : Int) <= ans)) (PreH25 : (ans <= ((n * n) * n))) (PreH26 : (((@Zlength Int) (sorted)) = n)) (PreH27 : (((@Zlength Int) (keys)) = un)) (PreH28 : (((@Zlength Int) (tail)) = (n - un))) (PreH29 : (((@Zlength Int) (left_data)) = un)) (PreH30 : (((@Zlength Int) (right_data)) = un)) (PreH31 : (Permutation values sorted)) (PreH32 : (increasing sorted)) (PreH33 : (UniqueKeys sorted keys)) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH36 : ((0 : Int) <= ix)) (PreH37 : (ix < un)) (PreH38 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH39 : (CountingState k values i keys left_data right_data ans)) (PreH40 : (1 <= (Znth ix right_data (0 : Int)))) (PreH41 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH42 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full left un ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)))
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
|--
  EX sorted_2 : (List Int), EX keys_2 : (List Int), EX tail_2 : (List Int), EX left_data_2 : (List Int), EX right_data_2 : (List Int),
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (left ≠ (0 : Int)) ” &&
  “ (right ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ (((@Zlength Int) (sorted_2)) = n) ” &&
  “ (((@Zlength Int) (keys_2)) = un) ” &&
  “ (((@Zlength Int) (tail_2)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data_2)) = un) ” &&
  “ (((@Zlength Int) (right_data_2)) = un) ” &&
  “ (Permutation values sorted_2) ” &&
  “ (increasing sorted_2) ” &&
  “ (UniqueKeys sorted_2 keys_2) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys_2 (0 : Int))) ∧ ((Znth j keys_2 (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= ((n * n) * n)) ” &&
  “ (CountingState k values (i + 1) keys_2 left_data_2 right_data_2 ans) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data_2 (0 : Int))) ∧ ((Znth j left_data_2 (0 : Int)) <= (i + 1)))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data_2 (0 : Int))) ∧ ((Znth j right_data_2 (0 : Int)) <= (n - (i + 1))))) ”
  &&  (int64Array.full input n values)
  ** (int64Array.full a n values)
  ** (int64Array.seg vals (0 : Int) un keys_2)
  ** (int64Array.seg vals un n tail_2)
  ** (int64Array.full left un left_data_2)
  ** (int64Array.full right un right_data_2)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 >= un)) (PreH2 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH3 : (retval < un)) (PreH4 : ((0 : Int) <= retval_2)) (PreH5 : (retval_2 <= un)) (PreH6 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH7 : ((0 : Int) <= retval)) (PreH8 : (retval <= un)) (PreH9 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH10 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH11 : (a ≠ (0 : Int))) (PreH12 : (vals ≠ (0 : Int))) (PreH13 : (left ≠ (0 : Int))) (PreH14 : (right ≠ (0 : Int))) (PreH15 : (n = ((@Zlength Int) (values)))) (PreH16 : (1 <= k)) (PreH17 : (k <= 200000)) (PreH18 : (1 <= n)) (PreH19 : (n <= 200000)) (PreH20 : (1 <= un)) (PreH21 : (un <= n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i < n)) (PreH24 : ((0 : Int) <= ans)) (PreH25 : (ans <= ((n * n) * n))) (PreH26 : (((@Zlength Int) (sorted)) = n)) (PreH27 : (((@Zlength Int) (keys)) = un)) (PreH28 : (((@Zlength Int) (tail)) = (n - un))) (PreH29 : (((@Zlength Int) (left_data)) = un)) (PreH30 : (((@Zlength Int) (right_data)) = un)) (PreH31 : (Permutation values sorted)) (PreH32 : (increasing sorted)) (PreH33 : (UniqueKeys sorted keys)) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH36 : ((0 : Int) <= ix)) (PreH37 : (ix < un)) (PreH38 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH39 : (CountingState k values i keys left_data right_data ans)) (PreH40 : (1 <= (Znth ix right_data (0 : Int)))) (PreH41 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH42 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  TT && emp 
|--
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int)) <= (((@Zlength Int) (values)) - (i + 1))))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) (0 : Int)) <= (i + 1)))) ” &&
  “ (CountingState k values (i + 1) keys ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) ans) ” &&
  “ (UniqueKeys values keys) ” &&
  “ (increasing values) ” &&
  “ (Permutation values values) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))) = un) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)))) = un) ”
  &&  emp
)

noncomputable def solver_entail_wit_12_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 >= un)) (PreH2 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH3 : (retval < un)) (PreH4 : ((0 : Int) <= retval_2)) (PreH5 : (retval_2 <= un)) (PreH6 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH7 : ((0 : Int) <= retval)) (PreH8 : (retval <= un)) (PreH9 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH10 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH11 : (a ≠ (0 : Int))) (PreH12 : (vals ≠ (0 : Int))) (PreH13 : (left ≠ (0 : Int))) (PreH14 : (right ≠ (0 : Int))) (PreH15 : (n = ((@Zlength Int) (values)))) (PreH16 : (1 <= k)) (PreH17 : (k <= 200000)) (PreH18 : (1 <= n)) (PreH19 : (n <= 200000)) (PreH20 : (1 <= un)) (PreH21 : (un <= n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i < n)) (PreH24 : ((0 : Int) <= ans)) (PreH25 : (ans <= ((n * n) * n))) (PreH26 : (((@Zlength Int) (sorted)) = n)) (PreH27 : (((@Zlength Int) (keys)) = un)) (PreH28 : (((@Zlength Int) (tail)) = (n - un))) (PreH29 : (((@Zlength Int) (left_data)) = un)) (PreH30 : (((@Zlength Int) (right_data)) = un)) (PreH31 : (Permutation values sorted)) (PreH32 : (increasing sorted)) (PreH33 : (UniqueKeys sorted keys)) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH36 : ((0 : Int) <= ix)) (PreH37 : (ix < un)) (PreH38 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH39 : (CountingState k values i keys left_data right_data ans)) (PreH40 : (1 <= (Znth ix right_data (0 : Int)))) (PreH41 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH42 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int)) <= (((@Zlength Int) (values)) - (i + 1)))))

noncomputable def solver_entail_wit_12_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 >= un)) (PreH2 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH3 : (retval < un)) (PreH4 : ((0 : Int) <= retval_2)) (PreH5 : (retval_2 <= un)) (PreH6 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH7 : ((0 : Int) <= retval)) (PreH8 : (retval <= un)) (PreH9 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH10 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH11 : (a ≠ (0 : Int))) (PreH12 : (vals ≠ (0 : Int))) (PreH13 : (left ≠ (0 : Int))) (PreH14 : (right ≠ (0 : Int))) (PreH15 : (n = ((@Zlength Int) (values)))) (PreH16 : (1 <= k)) (PreH17 : (k <= 200000)) (PreH18 : (1 <= n)) (PreH19 : (n <= 200000)) (PreH20 : (1 <= un)) (PreH21 : (un <= n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i < n)) (PreH24 : ((0 : Int) <= ans)) (PreH25 : (ans <= ((n * n) * n))) (PreH26 : (((@Zlength Int) (sorted)) = n)) (PreH27 : (((@Zlength Int) (keys)) = un)) (PreH28 : (((@Zlength Int) (tail)) = (n - un))) (PreH29 : (((@Zlength Int) (left_data)) = un)) (PreH30 : (((@Zlength Int) (right_data)) = un)) (PreH31 : (Permutation values sorted)) (PreH32 : (increasing sorted)) (PreH33 : (UniqueKeys sorted keys)) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH36 : ((0 : Int) <= ix)) (PreH37 : (ix < un)) (PreH38 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH39 : (CountingState k values i keys left_data right_data ans)) (PreH40 : (1 <= (Znth ix right_data (0 : Int)))) (PreH41 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH42 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) (0 : Int)) <= (i + 1))))

noncomputable def solver_entail_wit_12_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 >= un)) (PreH2 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH3 : (retval < un)) (PreH4 : ((0 : Int) <= retval_2)) (PreH5 : (retval_2 <= un)) (PreH6 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH7 : ((0 : Int) <= retval)) (PreH8 : (retval <= un)) (PreH9 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH10 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH11 : (a ≠ (0 : Int))) (PreH12 : (vals ≠ (0 : Int))) (PreH13 : (left ≠ (0 : Int))) (PreH14 : (right ≠ (0 : Int))) (PreH15 : (n = ((@Zlength Int) (values)))) (PreH16 : (1 <= k)) (PreH17 : (k <= 200000)) (PreH18 : (1 <= n)) (PreH19 : (n <= 200000)) (PreH20 : (1 <= un)) (PreH21 : (un <= n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i < n)) (PreH24 : ((0 : Int) <= ans)) (PreH25 : (ans <= ((n * n) * n))) (PreH26 : (((@Zlength Int) (sorted)) = n)) (PreH27 : (((@Zlength Int) (keys)) = un)) (PreH28 : (((@Zlength Int) (tail)) = (n - un))) (PreH29 : (((@Zlength Int) (left_data)) = un)) (PreH30 : (((@Zlength Int) (right_data)) = un)) (PreH31 : (Permutation values sorted)) (PreH32 : (increasing sorted)) (PreH33 : (UniqueKeys sorted keys)) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH36 : ((0 : Int) <= ix)) (PreH37 : (ix < un)) (PreH38 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH39 : (CountingState k values i keys left_data right_data ans)) (PreH40 : (1 <= (Znth ix right_data (0 : Int)))) (PreH41 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH42 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (CountingState k values (i + 1) keys ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) ans)

noncomputable def solver_entail_wit_12_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 >= un)) (PreH2 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH3 : (retval < un)) (PreH4 : ((0 : Int) <= retval_2)) (PreH5 : (retval_2 <= un)) (PreH6 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH7 : ((0 : Int) <= retval)) (PreH8 : (retval <= un)) (PreH9 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH10 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH11 : (a ≠ (0 : Int))) (PreH12 : (vals ≠ (0 : Int))) (PreH13 : (left ≠ (0 : Int))) (PreH14 : (right ≠ (0 : Int))) (PreH15 : (n = ((@Zlength Int) (values)))) (PreH16 : (1 <= k)) (PreH17 : (k <= 200000)) (PreH18 : (1 <= n)) (PreH19 : (n <= 200000)) (PreH20 : (1 <= un)) (PreH21 : (un <= n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i < n)) (PreH24 : ((0 : Int) <= ans)) (PreH25 : (ans <= ((n * n) * n))) (PreH26 : (((@Zlength Int) (sorted)) = n)) (PreH27 : (((@Zlength Int) (keys)) = un)) (PreH28 : (((@Zlength Int) (tail)) = (n - un))) (PreH29 : (((@Zlength Int) (left_data)) = un)) (PreH30 : (((@Zlength Int) (right_data)) = un)) (PreH31 : (Permutation values sorted)) (PreH32 : (increasing sorted)) (PreH33 : (UniqueKeys sorted keys)) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH36 : ((0 : Int) <= ix)) (PreH37 : (ix < un)) (PreH38 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH39 : (CountingState k values i keys left_data right_data ans)) (PreH40 : (1 <= (Znth ix right_data (0 : Int)))) (PreH41 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH42 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (UniqueKeys values keys)

noncomputable def solver_entail_wit_12_2_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 >= un)) (PreH2 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH3 : (retval < un)) (PreH4 : ((0 : Int) <= retval_2)) (PreH5 : (retval_2 <= un)) (PreH6 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH7 : ((0 : Int) <= retval)) (PreH8 : (retval <= un)) (PreH9 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH10 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH11 : (a ≠ (0 : Int))) (PreH12 : (vals ≠ (0 : Int))) (PreH13 : (left ≠ (0 : Int))) (PreH14 : (right ≠ (0 : Int))) (PreH15 : (n = ((@Zlength Int) (values)))) (PreH16 : (1 <= k)) (PreH17 : (k <= 200000)) (PreH18 : (1 <= n)) (PreH19 : (n <= 200000)) (PreH20 : (1 <= un)) (PreH21 : (un <= n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i < n)) (PreH24 : ((0 : Int) <= ans)) (PreH25 : (ans <= ((n * n) * n))) (PreH26 : (((@Zlength Int) (sorted)) = n)) (PreH27 : (((@Zlength Int) (keys)) = un)) (PreH28 : (((@Zlength Int) (tail)) = (n - un))) (PreH29 : (((@Zlength Int) (left_data)) = un)) (PreH30 : (((@Zlength Int) (right_data)) = un)) (PreH31 : (Permutation values sorted)) (PreH32 : (increasing sorted)) (PreH33 : (UniqueKeys sorted keys)) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH36 : ((0 : Int) <= ix)) (PreH37 : (ix < un)) (PreH38 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH39 : (CountingState k values i keys left_data right_data ans)) (PreH40 : (1 <= (Znth ix right_data (0 : Int)))) (PreH41 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH42 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (increasing values)

noncomputable def solver_entail_wit_12_2_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 >= un)) (PreH2 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH3 : (retval < un)) (PreH4 : ((0 : Int) <= retval_2)) (PreH5 : (retval_2 <= un)) (PreH6 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH7 : ((0 : Int) <= retval)) (PreH8 : (retval <= un)) (PreH9 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH10 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH11 : (a ≠ (0 : Int))) (PreH12 : (vals ≠ (0 : Int))) (PreH13 : (left ≠ (0 : Int))) (PreH14 : (right ≠ (0 : Int))) (PreH15 : (n = ((@Zlength Int) (values)))) (PreH16 : (1 <= k)) (PreH17 : (k <= 200000)) (PreH18 : (1 <= n)) (PreH19 : (n <= 200000)) (PreH20 : (1 <= un)) (PreH21 : (un <= n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i < n)) (PreH24 : ((0 : Int) <= ans)) (PreH25 : (ans <= ((n * n) * n))) (PreH26 : (((@Zlength Int) (sorted)) = n)) (PreH27 : (((@Zlength Int) (keys)) = un)) (PreH28 : (((@Zlength Int) (tail)) = (n - un))) (PreH29 : (((@Zlength Int) (left_data)) = un)) (PreH30 : (((@Zlength Int) (right_data)) = un)) (PreH31 : (Permutation values sorted)) (PreH32 : (increasing sorted)) (PreH33 : (UniqueKeys sorted keys)) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH36 : ((0 : Int) <= ix)) (PreH37 : (ix < un)) (PreH38 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH39 : (CountingState k values i keys left_data right_data ans)) (PreH40 : (1 <= (Znth ix right_data (0 : Int)))) (PreH41 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH42 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (Permutation values values)

noncomputable def solver_entail_wit_12_2_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 >= un)) (PreH2 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH3 : (retval < un)) (PreH4 : ((0 : Int) <= retval_2)) (PreH5 : (retval_2 <= un)) (PreH6 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH7 : ((0 : Int) <= retval)) (PreH8 : (retval <= un)) (PreH9 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH10 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH11 : (a ≠ (0 : Int))) (PreH12 : (vals ≠ (0 : Int))) (PreH13 : (left ≠ (0 : Int))) (PreH14 : (right ≠ (0 : Int))) (PreH15 : (n = ((@Zlength Int) (values)))) (PreH16 : (1 <= k)) (PreH17 : (k <= 200000)) (PreH18 : (1 <= n)) (PreH19 : (n <= 200000)) (PreH20 : (1 <= un)) (PreH21 : (un <= n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i < n)) (PreH24 : ((0 : Int) <= ans)) (PreH25 : (ans <= ((n * n) * n))) (PreH26 : (((@Zlength Int) (sorted)) = n)) (PreH27 : (((@Zlength Int) (keys)) = un)) (PreH28 : (((@Zlength Int) (tail)) = (n - un))) (PreH29 : (((@Zlength Int) (left_data)) = un)) (PreH30 : (((@Zlength Int) (right_data)) = un)) (PreH31 : (Permutation values sorted)) (PreH32 : (increasing sorted)) (PreH33 : (UniqueKeys sorted keys)) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH36 : ((0 : Int) <= ix)) (PreH37 : (ix < un)) (PreH38 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH39 : (CountingState k values i keys left_data right_data ans)) (PreH40 : (1 <= (Znth ix right_data (0 : Int)))) (PreH41 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH42 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (((@Zlength Int) (((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))) = un)

noncomputable def solver_entail_wit_12_2_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 >= un)) (PreH2 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH3 : (retval < un)) (PreH4 : ((0 : Int) <= retval_2)) (PreH5 : (retval_2 <= un)) (PreH6 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH7 : ((0 : Int) <= retval)) (PreH8 : (retval <= un)) (PreH9 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH10 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH11 : (a ≠ (0 : Int))) (PreH12 : (vals ≠ (0 : Int))) (PreH13 : (left ≠ (0 : Int))) (PreH14 : (right ≠ (0 : Int))) (PreH15 : (n = ((@Zlength Int) (values)))) (PreH16 : (1 <= k)) (PreH17 : (k <= 200000)) (PreH18 : (1 <= n)) (PreH19 : (n <= 200000)) (PreH20 : (1 <= un)) (PreH21 : (un <= n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i < n)) (PreH24 : ((0 : Int) <= ans)) (PreH25 : (ans <= ((n * n) * n))) (PreH26 : (((@Zlength Int) (sorted)) = n)) (PreH27 : (((@Zlength Int) (keys)) = un)) (PreH28 : (((@Zlength Int) (tail)) = (n - un))) (PreH29 : (((@Zlength Int) (left_data)) = un)) (PreH30 : (((@Zlength Int) (right_data)) = un)) (PreH31 : (Permutation values sorted)) (PreH32 : (increasing sorted)) (PreH33 : (UniqueKeys sorted keys)) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH36 : ((0 : Int) <= ix)) (PreH37 : (ix < un)) (PreH38 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH39 : (CountingState k values i keys left_data right_data ans)) (PreH40 : (1 <= (Znth ix right_data (0 : Int)))) (PreH41 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH42 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (((@Zlength Int) (((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)))) = un)

noncomputable def solver_entail_wit_12_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval >= un)) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 <= un)) (PreH4 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH5 : ((0 : Int) <= retval)) (PreH6 : (retval <= un)) (PreH7 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH8 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH9 : (a ≠ (0 : Int))) (PreH10 : (vals ≠ (0 : Int))) (PreH11 : (left ≠ (0 : Int))) (PreH12 : (right ≠ (0 : Int))) (PreH13 : (n = ((@Zlength Int) (values)))) (PreH14 : (1 <= k)) (PreH15 : (k <= 200000)) (PreH16 : (1 <= n)) (PreH17 : (n <= 200000)) (PreH18 : (1 <= un)) (PreH19 : (un <= n)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < n)) (PreH22 : ((0 : Int) <= ans)) (PreH23 : (ans <= ((n * n) * n))) (PreH24 : (((@Zlength Int) (sorted)) = n)) (PreH25 : (((@Zlength Int) (keys)) = un)) (PreH26 : (((@Zlength Int) (tail)) = (n - un))) (PreH27 : (((@Zlength Int) (left_data)) = un)) (PreH28 : (((@Zlength Int) (right_data)) = un)) (PreH29 : (Permutation values sorted)) (PreH30 : (increasing sorted)) (PreH31 : (UniqueKeys sorted keys)) (PreH32 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH34 : ((0 : Int) <= ix)) (PreH35 : (ix < un)) (PreH36 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH37 : (CountingState k values i keys left_data right_data ans)) (PreH38 : (1 <= (Znth ix right_data (0 : Int)))) (PreH39 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH40 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full left un ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)))
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
|--
  EX sorted_2 : (List Int), EX keys_2 : (List Int), EX tail_2 : (List Int), EX left_data_2 : (List Int), EX right_data_2 : (List Int),
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (left ≠ (0 : Int)) ” &&
  “ (right ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ (((@Zlength Int) (sorted_2)) = n) ” &&
  “ (((@Zlength Int) (keys_2)) = un) ” &&
  “ (((@Zlength Int) (tail_2)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data_2)) = un) ” &&
  “ (((@Zlength Int) (right_data_2)) = un) ” &&
  “ (Permutation values sorted_2) ” &&
  “ (increasing sorted_2) ” &&
  “ (UniqueKeys sorted_2 keys_2) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys_2 (0 : Int))) ∧ ((Znth j keys_2 (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= ((n * n) * n)) ” &&
  “ (CountingState k values (i + 1) keys_2 left_data_2 right_data_2 ans) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data_2 (0 : Int))) ∧ ((Znth j left_data_2 (0 : Int)) <= (i + 1)))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data_2 (0 : Int))) ∧ ((Znth j right_data_2 (0 : Int)) <= (n - (i + 1))))) ”
  &&  (int64Array.full input n values)
  ** (int64Array.full a n values)
  ** (int64Array.seg vals (0 : Int) un keys_2)
  ** (int64Array.seg vals un n tail_2)
  ** (int64Array.full left un left_data_2)
  ** (int64Array.full right un right_data_2)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval >= un)) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 <= un)) (PreH4 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH5 : ((0 : Int) <= retval)) (PreH6 : (retval <= un)) (PreH7 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH8 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH9 : (a ≠ (0 : Int))) (PreH10 : (vals ≠ (0 : Int))) (PreH11 : (left ≠ (0 : Int))) (PreH12 : (right ≠ (0 : Int))) (PreH13 : (n = ((@Zlength Int) (values)))) (PreH14 : (1 <= k)) (PreH15 : (k <= 200000)) (PreH16 : (1 <= n)) (PreH17 : (n <= 200000)) (PreH18 : (1 <= un)) (PreH19 : (un <= n)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < n)) (PreH22 : ((0 : Int) <= ans)) (PreH23 : (ans <= ((n * n) * n))) (PreH24 : (((@Zlength Int) (sorted)) = n)) (PreH25 : (((@Zlength Int) (keys)) = un)) (PreH26 : (((@Zlength Int) (tail)) = (n - un))) (PreH27 : (((@Zlength Int) (left_data)) = un)) (PreH28 : (((@Zlength Int) (right_data)) = un)) (PreH29 : (Permutation values sorted)) (PreH30 : (increasing sorted)) (PreH31 : (UniqueKeys sorted keys)) (PreH32 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH34 : ((0 : Int) <= ix)) (PreH35 : (ix < un)) (PreH36 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH37 : (CountingState k values i keys left_data right_data ans)) (PreH38 : (1 <= (Znth ix right_data (0 : Int)))) (PreH39 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH40 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  TT && emp 
|--
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int)) <= (((@Zlength Int) (values)) - (i + 1))))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) (0 : Int)) <= (i + 1)))) ” &&
  “ (CountingState k values (i + 1) keys ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) ans) ” &&
  “ (UniqueKeys values keys) ” &&
  “ (increasing values) ” &&
  “ (Permutation values values) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))) = un) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)))) = un) ”
  &&  emp
)

noncomputable def solver_entail_wit_12_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval >= un)) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 <= un)) (PreH4 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH5 : ((0 : Int) <= retval)) (PreH6 : (retval <= un)) (PreH7 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH8 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH9 : (a ≠ (0 : Int))) (PreH10 : (vals ≠ (0 : Int))) (PreH11 : (left ≠ (0 : Int))) (PreH12 : (right ≠ (0 : Int))) (PreH13 : (n = ((@Zlength Int) (values)))) (PreH14 : (1 <= k)) (PreH15 : (k <= 200000)) (PreH16 : (1 <= n)) (PreH17 : (n <= 200000)) (PreH18 : (1 <= un)) (PreH19 : (un <= n)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < n)) (PreH22 : ((0 : Int) <= ans)) (PreH23 : (ans <= ((n * n) * n))) (PreH24 : (((@Zlength Int) (sorted)) = n)) (PreH25 : (((@Zlength Int) (keys)) = un)) (PreH26 : (((@Zlength Int) (tail)) = (n - un))) (PreH27 : (((@Zlength Int) (left_data)) = un)) (PreH28 : (((@Zlength Int) (right_data)) = un)) (PreH29 : (Permutation values sorted)) (PreH30 : (increasing sorted)) (PreH31 : (UniqueKeys sorted keys)) (PreH32 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH34 : ((0 : Int) <= ix)) (PreH35 : (ix < un)) (PreH36 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH37 : (CountingState k values i keys left_data right_data ans)) (PreH38 : (1 <= (Znth ix right_data (0 : Int)))) (PreH39 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH40 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int)) <= (((@Zlength Int) (values)) - (i + 1)))))

noncomputable def solver_entail_wit_12_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval >= un)) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 <= un)) (PreH4 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH5 : ((0 : Int) <= retval)) (PreH6 : (retval <= un)) (PreH7 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH8 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH9 : (a ≠ (0 : Int))) (PreH10 : (vals ≠ (0 : Int))) (PreH11 : (left ≠ (0 : Int))) (PreH12 : (right ≠ (0 : Int))) (PreH13 : (n = ((@Zlength Int) (values)))) (PreH14 : (1 <= k)) (PreH15 : (k <= 200000)) (PreH16 : (1 <= n)) (PreH17 : (n <= 200000)) (PreH18 : (1 <= un)) (PreH19 : (un <= n)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < n)) (PreH22 : ((0 : Int) <= ans)) (PreH23 : (ans <= ((n * n) * n))) (PreH24 : (((@Zlength Int) (sorted)) = n)) (PreH25 : (((@Zlength Int) (keys)) = un)) (PreH26 : (((@Zlength Int) (tail)) = (n - un))) (PreH27 : (((@Zlength Int) (left_data)) = un)) (PreH28 : (((@Zlength Int) (right_data)) = un)) (PreH29 : (Permutation values sorted)) (PreH30 : (increasing sorted)) (PreH31 : (UniqueKeys sorted keys)) (PreH32 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH34 : ((0 : Int) <= ix)) (PreH35 : (ix < un)) (PreH36 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH37 : (CountingState k values i keys left_data right_data ans)) (PreH38 : (1 <= (Znth ix right_data (0 : Int)))) (PreH39 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH40 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) (0 : Int)) <= (i + 1))))

noncomputable def solver_entail_wit_12_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval >= un)) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 <= un)) (PreH4 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH5 : ((0 : Int) <= retval)) (PreH6 : (retval <= un)) (PreH7 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH8 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH9 : (a ≠ (0 : Int))) (PreH10 : (vals ≠ (0 : Int))) (PreH11 : (left ≠ (0 : Int))) (PreH12 : (right ≠ (0 : Int))) (PreH13 : (n = ((@Zlength Int) (values)))) (PreH14 : (1 <= k)) (PreH15 : (k <= 200000)) (PreH16 : (1 <= n)) (PreH17 : (n <= 200000)) (PreH18 : (1 <= un)) (PreH19 : (un <= n)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < n)) (PreH22 : ((0 : Int) <= ans)) (PreH23 : (ans <= ((n * n) * n))) (PreH24 : (((@Zlength Int) (sorted)) = n)) (PreH25 : (((@Zlength Int) (keys)) = un)) (PreH26 : (((@Zlength Int) (tail)) = (n - un))) (PreH27 : (((@Zlength Int) (left_data)) = un)) (PreH28 : (((@Zlength Int) (right_data)) = un)) (PreH29 : (Permutation values sorted)) (PreH30 : (increasing sorted)) (PreH31 : (UniqueKeys sorted keys)) (PreH32 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH34 : ((0 : Int) <= ix)) (PreH35 : (ix < un)) (PreH36 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH37 : (CountingState k values i keys left_data right_data ans)) (PreH38 : (1 <= (Znth ix right_data (0 : Int)))) (PreH39 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH40 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (CountingState k values (i + 1) keys ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) ans)

noncomputable def solver_entail_wit_12_3_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval >= un)) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 <= un)) (PreH4 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH5 : ((0 : Int) <= retval)) (PreH6 : (retval <= un)) (PreH7 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH8 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH9 : (a ≠ (0 : Int))) (PreH10 : (vals ≠ (0 : Int))) (PreH11 : (left ≠ (0 : Int))) (PreH12 : (right ≠ (0 : Int))) (PreH13 : (n = ((@Zlength Int) (values)))) (PreH14 : (1 <= k)) (PreH15 : (k <= 200000)) (PreH16 : (1 <= n)) (PreH17 : (n <= 200000)) (PreH18 : (1 <= un)) (PreH19 : (un <= n)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < n)) (PreH22 : ((0 : Int) <= ans)) (PreH23 : (ans <= ((n * n) * n))) (PreH24 : (((@Zlength Int) (sorted)) = n)) (PreH25 : (((@Zlength Int) (keys)) = un)) (PreH26 : (((@Zlength Int) (tail)) = (n - un))) (PreH27 : (((@Zlength Int) (left_data)) = un)) (PreH28 : (((@Zlength Int) (right_data)) = un)) (PreH29 : (Permutation values sorted)) (PreH30 : (increasing sorted)) (PreH31 : (UniqueKeys sorted keys)) (PreH32 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH34 : ((0 : Int) <= ix)) (PreH35 : (ix < un)) (PreH36 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH37 : (CountingState k values i keys left_data right_data ans)) (PreH38 : (1 <= (Znth ix right_data (0 : Int)))) (PreH39 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH40 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (UniqueKeys values keys)

noncomputable def solver_entail_wit_12_3_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval >= un)) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 <= un)) (PreH4 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH5 : ((0 : Int) <= retval)) (PreH6 : (retval <= un)) (PreH7 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH8 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH9 : (a ≠ (0 : Int))) (PreH10 : (vals ≠ (0 : Int))) (PreH11 : (left ≠ (0 : Int))) (PreH12 : (right ≠ (0 : Int))) (PreH13 : (n = ((@Zlength Int) (values)))) (PreH14 : (1 <= k)) (PreH15 : (k <= 200000)) (PreH16 : (1 <= n)) (PreH17 : (n <= 200000)) (PreH18 : (1 <= un)) (PreH19 : (un <= n)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < n)) (PreH22 : ((0 : Int) <= ans)) (PreH23 : (ans <= ((n * n) * n))) (PreH24 : (((@Zlength Int) (sorted)) = n)) (PreH25 : (((@Zlength Int) (keys)) = un)) (PreH26 : (((@Zlength Int) (tail)) = (n - un))) (PreH27 : (((@Zlength Int) (left_data)) = un)) (PreH28 : (((@Zlength Int) (right_data)) = un)) (PreH29 : (Permutation values sorted)) (PreH30 : (increasing sorted)) (PreH31 : (UniqueKeys sorted keys)) (PreH32 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH34 : ((0 : Int) <= ix)) (PreH35 : (ix < un)) (PreH36 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH37 : (CountingState k values i keys left_data right_data ans)) (PreH38 : (1 <= (Znth ix right_data (0 : Int)))) (PreH39 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH40 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (increasing values)

noncomputable def solver_entail_wit_12_3_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval >= un)) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 <= un)) (PreH4 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH5 : ((0 : Int) <= retval)) (PreH6 : (retval <= un)) (PreH7 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH8 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH9 : (a ≠ (0 : Int))) (PreH10 : (vals ≠ (0 : Int))) (PreH11 : (left ≠ (0 : Int))) (PreH12 : (right ≠ (0 : Int))) (PreH13 : (n = ((@Zlength Int) (values)))) (PreH14 : (1 <= k)) (PreH15 : (k <= 200000)) (PreH16 : (1 <= n)) (PreH17 : (n <= 200000)) (PreH18 : (1 <= un)) (PreH19 : (un <= n)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < n)) (PreH22 : ((0 : Int) <= ans)) (PreH23 : (ans <= ((n * n) * n))) (PreH24 : (((@Zlength Int) (sorted)) = n)) (PreH25 : (((@Zlength Int) (keys)) = un)) (PreH26 : (((@Zlength Int) (tail)) = (n - un))) (PreH27 : (((@Zlength Int) (left_data)) = un)) (PreH28 : (((@Zlength Int) (right_data)) = un)) (PreH29 : (Permutation values sorted)) (PreH30 : (increasing sorted)) (PreH31 : (UniqueKeys sorted keys)) (PreH32 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH34 : ((0 : Int) <= ix)) (PreH35 : (ix < un)) (PreH36 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH37 : (CountingState k values i keys left_data right_data ans)) (PreH38 : (1 <= (Znth ix right_data (0 : Int)))) (PreH39 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH40 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (Permutation values values)

noncomputable def solver_entail_wit_12_3_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval >= un)) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 <= un)) (PreH4 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH5 : ((0 : Int) <= retval)) (PreH6 : (retval <= un)) (PreH7 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH8 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH9 : (a ≠ (0 : Int))) (PreH10 : (vals ≠ (0 : Int))) (PreH11 : (left ≠ (0 : Int))) (PreH12 : (right ≠ (0 : Int))) (PreH13 : (n = ((@Zlength Int) (values)))) (PreH14 : (1 <= k)) (PreH15 : (k <= 200000)) (PreH16 : (1 <= n)) (PreH17 : (n <= 200000)) (PreH18 : (1 <= un)) (PreH19 : (un <= n)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < n)) (PreH22 : ((0 : Int) <= ans)) (PreH23 : (ans <= ((n * n) * n))) (PreH24 : (((@Zlength Int) (sorted)) = n)) (PreH25 : (((@Zlength Int) (keys)) = un)) (PreH26 : (((@Zlength Int) (tail)) = (n - un))) (PreH27 : (((@Zlength Int) (left_data)) = un)) (PreH28 : (((@Zlength Int) (right_data)) = un)) (PreH29 : (Permutation values sorted)) (PreH30 : (increasing sorted)) (PreH31 : (UniqueKeys sorted keys)) (PreH32 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH34 : ((0 : Int) <= ix)) (PreH35 : (ix < un)) (PreH36 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH37 : (CountingState k values i keys left_data right_data ans)) (PreH38 : (1 <= (Znth ix right_data (0 : Int)))) (PreH39 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH40 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (((@Zlength Int) (((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))) = un)

noncomputable def solver_entail_wit_12_3_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval >= un)) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 <= un)) (PreH4 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH5 : ((0 : Int) <= retval)) (PreH6 : (retval <= un)) (PreH7 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH8 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH9 : (a ≠ (0 : Int))) (PreH10 : (vals ≠ (0 : Int))) (PreH11 : (left ≠ (0 : Int))) (PreH12 : (right ≠ (0 : Int))) (PreH13 : (n = ((@Zlength Int) (values)))) (PreH14 : (1 <= k)) (PreH15 : (k <= 200000)) (PreH16 : (1 <= n)) (PreH17 : (n <= 200000)) (PreH18 : (1 <= un)) (PreH19 : (un <= n)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < n)) (PreH22 : ((0 : Int) <= ans)) (PreH23 : (ans <= ((n * n) * n))) (PreH24 : (((@Zlength Int) (sorted)) = n)) (PreH25 : (((@Zlength Int) (keys)) = un)) (PreH26 : (((@Zlength Int) (tail)) = (n - un))) (PreH27 : (((@Zlength Int) (left_data)) = un)) (PreH28 : (((@Zlength Int) (right_data)) = un)) (PreH29 : (Permutation values sorted)) (PreH30 : (increasing sorted)) (PreH31 : (UniqueKeys sorted keys)) (PreH32 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH34 : ((0 : Int) <= ix)) (PreH35 : (ix < un)) (PreH36 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH37 : (CountingState k values i keys left_data right_data ans)) (PreH38 : (1 <= (Znth ix right_data (0 : Int)))) (PreH39 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH40 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (((@Zlength Int) (((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)))) = un)

noncomputable def solver_entail_wit_12_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval - (0 : Int)) keys (0 : Int)) ≠ (Z.quot (Znth i values (0 : Int)) k))) (PreH2 : (retval < un)) (PreH3 : ((0 : Int) <= retval_2)) (PreH4 : (retval_2 <= un)) (PreH5 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval <= un)) (PreH8 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH9 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH10 : (a ≠ (0 : Int))) (PreH11 : (vals ≠ (0 : Int))) (PreH12 : (left ≠ (0 : Int))) (PreH13 : (right ≠ (0 : Int))) (PreH14 : (n = ((@Zlength Int) (values)))) (PreH15 : (1 <= k)) (PreH16 : (k <= 200000)) (PreH17 : (1 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (1 <= un)) (PreH20 : (un <= n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < n)) (PreH23 : ((0 : Int) <= ans)) (PreH24 : (ans <= ((n * n) * n))) (PreH25 : (((@Zlength Int) (sorted)) = n)) (PreH26 : (((@Zlength Int) (keys)) = un)) (PreH27 : (((@Zlength Int) (tail)) = (n - un))) (PreH28 : (((@Zlength Int) (left_data)) = un)) (PreH29 : (((@Zlength Int) (right_data)) = un)) (PreH30 : (Permutation values sorted)) (PreH31 : (increasing sorted)) (PreH32 : (UniqueKeys sorted keys)) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH35 : ((0 : Int) <= ix)) (PreH36 : (ix < un)) (PreH37 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH38 : (CountingState k values i keys left_data right_data ans)) (PreH39 : (1 <= (Znth ix right_data (0 : Int)))) (PreH40 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH42 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full left un ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)))
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
|--
  EX sorted_2 : (List Int), EX keys_2 : (List Int), EX tail_2 : (List Int), EX left_data_2 : (List Int), EX right_data_2 : (List Int),
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (left ≠ (0 : Int)) ” &&
  “ (right ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ (((@Zlength Int) (sorted_2)) = n) ” &&
  “ (((@Zlength Int) (keys_2)) = un) ” &&
  “ (((@Zlength Int) (tail_2)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data_2)) = un) ” &&
  “ (((@Zlength Int) (right_data_2)) = un) ” &&
  “ (Permutation values sorted_2) ” &&
  “ (increasing sorted_2) ” &&
  “ (UniqueKeys sorted_2 keys_2) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys_2 (0 : Int))) ∧ ((Znth j keys_2 (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= ((n * n) * n)) ” &&
  “ (CountingState k values (i + 1) keys_2 left_data_2 right_data_2 ans) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data_2 (0 : Int))) ∧ ((Znth j left_data_2 (0 : Int)) <= (i + 1)))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data_2 (0 : Int))) ∧ ((Znth j right_data_2 (0 : Int)) <= (n - (i + 1))))) ”
  &&  (int64Array.full input n values)
  ** (int64Array.full a n values)
  ** (int64Array.seg vals (0 : Int) un keys_2)
  ** (int64Array.seg vals un n tail_2)
  ** (int64Array.full left un left_data_2)
  ** (int64Array.full right un right_data_2)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval - (0 : Int)) keys (0 : Int)) ≠ (Z.quot (Znth i values (0 : Int)) k))) (PreH2 : (retval < un)) (PreH3 : ((0 : Int) <= retval_2)) (PreH4 : (retval_2 <= un)) (PreH5 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval <= un)) (PreH8 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH9 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH10 : (a ≠ (0 : Int))) (PreH11 : (vals ≠ (0 : Int))) (PreH12 : (left ≠ (0 : Int))) (PreH13 : (right ≠ (0 : Int))) (PreH14 : (n = ((@Zlength Int) (values)))) (PreH15 : (1 <= k)) (PreH16 : (k <= 200000)) (PreH17 : (1 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (1 <= un)) (PreH20 : (un <= n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < n)) (PreH23 : ((0 : Int) <= ans)) (PreH24 : (ans <= ((n * n) * n))) (PreH25 : (((@Zlength Int) (sorted)) = n)) (PreH26 : (((@Zlength Int) (keys)) = un)) (PreH27 : (((@Zlength Int) (tail)) = (n - un))) (PreH28 : (((@Zlength Int) (left_data)) = un)) (PreH29 : (((@Zlength Int) (right_data)) = un)) (PreH30 : (Permutation values sorted)) (PreH31 : (increasing sorted)) (PreH32 : (UniqueKeys sorted keys)) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH35 : ((0 : Int) <= ix)) (PreH36 : (ix < un)) (PreH37 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH38 : (CountingState k values i keys left_data right_data ans)) (PreH39 : (1 <= (Znth ix right_data (0 : Int)))) (PreH40 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH42 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  TT && emp 
|--
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int)) <= (((@Zlength Int) (values)) - (i + 1))))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) (0 : Int)) <= (i + 1)))) ” &&
  “ (CountingState k values (i + 1) keys ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) ans) ” &&
  “ (UniqueKeys values keys) ” &&
  “ (increasing values) ” &&
  “ (Permutation values values) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))) = un) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)))) = un) ”
  &&  emp
)

noncomputable def solver_entail_wit_12_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval - (0 : Int)) keys (0 : Int)) ≠ (Z.quot (Znth i values (0 : Int)) k))) (PreH2 : (retval < un)) (PreH3 : ((0 : Int) <= retval_2)) (PreH4 : (retval_2 <= un)) (PreH5 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval <= un)) (PreH8 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH9 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH10 : (a ≠ (0 : Int))) (PreH11 : (vals ≠ (0 : Int))) (PreH12 : (left ≠ (0 : Int))) (PreH13 : (right ≠ (0 : Int))) (PreH14 : (n = ((@Zlength Int) (values)))) (PreH15 : (1 <= k)) (PreH16 : (k <= 200000)) (PreH17 : (1 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (1 <= un)) (PreH20 : (un <= n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < n)) (PreH23 : ((0 : Int) <= ans)) (PreH24 : (ans <= ((n * n) * n))) (PreH25 : (((@Zlength Int) (sorted)) = n)) (PreH26 : (((@Zlength Int) (keys)) = un)) (PreH27 : (((@Zlength Int) (tail)) = (n - un))) (PreH28 : (((@Zlength Int) (left_data)) = un)) (PreH29 : (((@Zlength Int) (right_data)) = un)) (PreH30 : (Permutation values sorted)) (PreH31 : (increasing sorted)) (PreH32 : (UniqueKeys sorted keys)) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH35 : ((0 : Int) <= ix)) (PreH36 : (ix < un)) (PreH37 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH38 : (CountingState k values i keys left_data right_data ans)) (PreH39 : (1 <= (Znth ix right_data (0 : Int)))) (PreH40 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH42 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int)) <= (((@Zlength Int) (values)) - (i + 1)))))

noncomputable def solver_entail_wit_12_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval - (0 : Int)) keys (0 : Int)) ≠ (Z.quot (Znth i values (0 : Int)) k))) (PreH2 : (retval < un)) (PreH3 : ((0 : Int) <= retval_2)) (PreH4 : (retval_2 <= un)) (PreH5 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval <= un)) (PreH8 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH9 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH10 : (a ≠ (0 : Int))) (PreH11 : (vals ≠ (0 : Int))) (PreH12 : (left ≠ (0 : Int))) (PreH13 : (right ≠ (0 : Int))) (PreH14 : (n = ((@Zlength Int) (values)))) (PreH15 : (1 <= k)) (PreH16 : (k <= 200000)) (PreH17 : (1 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (1 <= un)) (PreH20 : (un <= n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < n)) (PreH23 : ((0 : Int) <= ans)) (PreH24 : (ans <= ((n * n) * n))) (PreH25 : (((@Zlength Int) (sorted)) = n)) (PreH26 : (((@Zlength Int) (keys)) = un)) (PreH27 : (((@Zlength Int) (tail)) = (n - un))) (PreH28 : (((@Zlength Int) (left_data)) = un)) (PreH29 : (((@Zlength Int) (right_data)) = un)) (PreH30 : (Permutation values sorted)) (PreH31 : (increasing sorted)) (PreH32 : (UniqueKeys sorted keys)) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH35 : ((0 : Int) <= ix)) (PreH36 : (ix < un)) (PreH37 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH38 : (CountingState k values i keys left_data right_data ans)) (PreH39 : (1 <= (Znth ix right_data (0 : Int)))) (PreH40 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH42 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) (0 : Int)) <= (i + 1))))

noncomputable def solver_entail_wit_12_4_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval - (0 : Int)) keys (0 : Int)) ≠ (Z.quot (Znth i values (0 : Int)) k))) (PreH2 : (retval < un)) (PreH3 : ((0 : Int) <= retval_2)) (PreH4 : (retval_2 <= un)) (PreH5 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval <= un)) (PreH8 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH9 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH10 : (a ≠ (0 : Int))) (PreH11 : (vals ≠ (0 : Int))) (PreH12 : (left ≠ (0 : Int))) (PreH13 : (right ≠ (0 : Int))) (PreH14 : (n = ((@Zlength Int) (values)))) (PreH15 : (1 <= k)) (PreH16 : (k <= 200000)) (PreH17 : (1 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (1 <= un)) (PreH20 : (un <= n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < n)) (PreH23 : ((0 : Int) <= ans)) (PreH24 : (ans <= ((n * n) * n))) (PreH25 : (((@Zlength Int) (sorted)) = n)) (PreH26 : (((@Zlength Int) (keys)) = un)) (PreH27 : (((@Zlength Int) (tail)) = (n - un))) (PreH28 : (((@Zlength Int) (left_data)) = un)) (PreH29 : (((@Zlength Int) (right_data)) = un)) (PreH30 : (Permutation values sorted)) (PreH31 : (increasing sorted)) (PreH32 : (UniqueKeys sorted keys)) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH35 : ((0 : Int) <= ix)) (PreH36 : (ix < un)) (PreH37 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH38 : (CountingState k values i keys left_data right_data ans)) (PreH39 : (1 <= (Znth ix right_data (0 : Int)))) (PreH40 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH42 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (CountingState k values (i + 1) keys ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) ans)

noncomputable def solver_entail_wit_12_4_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval - (0 : Int)) keys (0 : Int)) ≠ (Z.quot (Znth i values (0 : Int)) k))) (PreH2 : (retval < un)) (PreH3 : ((0 : Int) <= retval_2)) (PreH4 : (retval_2 <= un)) (PreH5 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval <= un)) (PreH8 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH9 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH10 : (a ≠ (0 : Int))) (PreH11 : (vals ≠ (0 : Int))) (PreH12 : (left ≠ (0 : Int))) (PreH13 : (right ≠ (0 : Int))) (PreH14 : (n = ((@Zlength Int) (values)))) (PreH15 : (1 <= k)) (PreH16 : (k <= 200000)) (PreH17 : (1 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (1 <= un)) (PreH20 : (un <= n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < n)) (PreH23 : ((0 : Int) <= ans)) (PreH24 : (ans <= ((n * n) * n))) (PreH25 : (((@Zlength Int) (sorted)) = n)) (PreH26 : (((@Zlength Int) (keys)) = un)) (PreH27 : (((@Zlength Int) (tail)) = (n - un))) (PreH28 : (((@Zlength Int) (left_data)) = un)) (PreH29 : (((@Zlength Int) (right_data)) = un)) (PreH30 : (Permutation values sorted)) (PreH31 : (increasing sorted)) (PreH32 : (UniqueKeys sorted keys)) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH35 : ((0 : Int) <= ix)) (PreH36 : (ix < un)) (PreH37 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH38 : (CountingState k values i keys left_data right_data ans)) (PreH39 : (1 <= (Znth ix right_data (0 : Int)))) (PreH40 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH42 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (UniqueKeys values keys)

noncomputable def solver_entail_wit_12_4_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval - (0 : Int)) keys (0 : Int)) ≠ (Z.quot (Znth i values (0 : Int)) k))) (PreH2 : (retval < un)) (PreH3 : ((0 : Int) <= retval_2)) (PreH4 : (retval_2 <= un)) (PreH5 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval <= un)) (PreH8 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH9 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH10 : (a ≠ (0 : Int))) (PreH11 : (vals ≠ (0 : Int))) (PreH12 : (left ≠ (0 : Int))) (PreH13 : (right ≠ (0 : Int))) (PreH14 : (n = ((@Zlength Int) (values)))) (PreH15 : (1 <= k)) (PreH16 : (k <= 200000)) (PreH17 : (1 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (1 <= un)) (PreH20 : (un <= n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < n)) (PreH23 : ((0 : Int) <= ans)) (PreH24 : (ans <= ((n * n) * n))) (PreH25 : (((@Zlength Int) (sorted)) = n)) (PreH26 : (((@Zlength Int) (keys)) = un)) (PreH27 : (((@Zlength Int) (tail)) = (n - un))) (PreH28 : (((@Zlength Int) (left_data)) = un)) (PreH29 : (((@Zlength Int) (right_data)) = un)) (PreH30 : (Permutation values sorted)) (PreH31 : (increasing sorted)) (PreH32 : (UniqueKeys sorted keys)) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH35 : ((0 : Int) <= ix)) (PreH36 : (ix < un)) (PreH37 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH38 : (CountingState k values i keys left_data right_data ans)) (PreH39 : (1 <= (Znth ix right_data (0 : Int)))) (PreH40 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH42 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (increasing values)

noncomputable def solver_entail_wit_12_4_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval - (0 : Int)) keys (0 : Int)) ≠ (Z.quot (Znth i values (0 : Int)) k))) (PreH2 : (retval < un)) (PreH3 : ((0 : Int) <= retval_2)) (PreH4 : (retval_2 <= un)) (PreH5 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval <= un)) (PreH8 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH9 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH10 : (a ≠ (0 : Int))) (PreH11 : (vals ≠ (0 : Int))) (PreH12 : (left ≠ (0 : Int))) (PreH13 : (right ≠ (0 : Int))) (PreH14 : (n = ((@Zlength Int) (values)))) (PreH15 : (1 <= k)) (PreH16 : (k <= 200000)) (PreH17 : (1 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (1 <= un)) (PreH20 : (un <= n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < n)) (PreH23 : ((0 : Int) <= ans)) (PreH24 : (ans <= ((n * n) * n))) (PreH25 : (((@Zlength Int) (sorted)) = n)) (PreH26 : (((@Zlength Int) (keys)) = un)) (PreH27 : (((@Zlength Int) (tail)) = (n - un))) (PreH28 : (((@Zlength Int) (left_data)) = un)) (PreH29 : (((@Zlength Int) (right_data)) = un)) (PreH30 : (Permutation values sorted)) (PreH31 : (increasing sorted)) (PreH32 : (UniqueKeys sorted keys)) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH35 : ((0 : Int) <= ix)) (PreH36 : (ix < un)) (PreH37 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH38 : (CountingState k values i keys left_data right_data ans)) (PreH39 : (1 <= (Znth ix right_data (0 : Int)))) (PreH40 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH42 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (Permutation values values)

noncomputable def solver_entail_wit_12_4_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval - (0 : Int)) keys (0 : Int)) ≠ (Z.quot (Znth i values (0 : Int)) k))) (PreH2 : (retval < un)) (PreH3 : ((0 : Int) <= retval_2)) (PreH4 : (retval_2 <= un)) (PreH5 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval <= un)) (PreH8 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH9 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH10 : (a ≠ (0 : Int))) (PreH11 : (vals ≠ (0 : Int))) (PreH12 : (left ≠ (0 : Int))) (PreH13 : (right ≠ (0 : Int))) (PreH14 : (n = ((@Zlength Int) (values)))) (PreH15 : (1 <= k)) (PreH16 : (k <= 200000)) (PreH17 : (1 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (1 <= un)) (PreH20 : (un <= n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < n)) (PreH23 : ((0 : Int) <= ans)) (PreH24 : (ans <= ((n * n) * n))) (PreH25 : (((@Zlength Int) (sorted)) = n)) (PreH26 : (((@Zlength Int) (keys)) = un)) (PreH27 : (((@Zlength Int) (tail)) = (n - un))) (PreH28 : (((@Zlength Int) (left_data)) = un)) (PreH29 : (((@Zlength Int) (right_data)) = un)) (PreH30 : (Permutation values sorted)) (PreH31 : (increasing sorted)) (PreH32 : (UniqueKeys sorted keys)) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH35 : ((0 : Int) <= ix)) (PreH36 : (ix < un)) (PreH37 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH38 : (CountingState k values i keys left_data right_data ans)) (PreH39 : (1 <= (Znth ix right_data (0 : Int)))) (PreH40 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH42 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (((@Zlength Int) (((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))) = un)

noncomputable def solver_entail_wit_12_4_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval - (0 : Int)) keys (0 : Int)) ≠ (Z.quot (Znth i values (0 : Int)) k))) (PreH2 : (retval < un)) (PreH3 : ((0 : Int) <= retval_2)) (PreH4 : (retval_2 <= un)) (PreH5 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval <= un)) (PreH8 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH9 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH10 : (a ≠ (0 : Int))) (PreH11 : (vals ≠ (0 : Int))) (PreH12 : (left ≠ (0 : Int))) (PreH13 : (right ≠ (0 : Int))) (PreH14 : (n = ((@Zlength Int) (values)))) (PreH15 : (1 <= k)) (PreH16 : (k <= 200000)) (PreH17 : (1 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (1 <= un)) (PreH20 : (un <= n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < n)) (PreH23 : ((0 : Int) <= ans)) (PreH24 : (ans <= ((n * n) * n))) (PreH25 : (((@Zlength Int) (sorted)) = n)) (PreH26 : (((@Zlength Int) (keys)) = un)) (PreH27 : (((@Zlength Int) (tail)) = (n - un))) (PreH28 : (((@Zlength Int) (left_data)) = un)) (PreH29 : (((@Zlength Int) (right_data)) = un)) (PreH30 : (Permutation values sorted)) (PreH31 : (increasing sorted)) (PreH32 : (UniqueKeys sorted keys)) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH35 : ((0 : Int) <= ix)) (PreH36 : (ix < un)) (PreH37 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH38 : (CountingState k values i keys left_data right_data ans)) (PreH39 : (1 <= (Znth ix right_data (0 : Int)))) (PreH40 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH42 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (((@Zlength Int) (((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)))) = un)

noncomputable def solver_entail_wit_12_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) ≠ ((Znth i values (0 : Int)) * k))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH4 : (retval < un)) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH11 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH12 : (a ≠ (0 : Int))) (PreH13 : (vals ≠ (0 : Int))) (PreH14 : (left ≠ (0 : Int))) (PreH15 : (right ≠ (0 : Int))) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (((@Zlength Int) (sorted)) = n)) (PreH28 : (((@Zlength Int) (keys)) = un)) (PreH29 : (((@Zlength Int) (tail)) = (n - un))) (PreH30 : (((@Zlength Int) (left_data)) = un)) (PreH31 : (((@Zlength Int) (right_data)) = un)) (PreH32 : (Permutation values sorted)) (PreH33 : (increasing sorted)) (PreH34 : (UniqueKeys sorted keys)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH37 : ((0 : Int) <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH40 : (CountingState k values i keys left_data right_data ans)) (PreH41 : (1 <= (Znth ix right_data (0 : Int)))) (PreH42 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full left un ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)))
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
|--
  EX sorted_2 : (List Int), EX keys_2 : (List Int), EX tail_2 : (List Int), EX left_data_2 : (List Int), EX right_data_2 : (List Int),
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (left ≠ (0 : Int)) ” &&
  “ (right ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ (((@Zlength Int) (sorted_2)) = n) ” &&
  “ (((@Zlength Int) (keys_2)) = un) ” &&
  “ (((@Zlength Int) (tail_2)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data_2)) = un) ” &&
  “ (((@Zlength Int) (right_data_2)) = un) ” &&
  “ (Permutation values sorted_2) ” &&
  “ (increasing sorted_2) ” &&
  “ (UniqueKeys sorted_2 keys_2) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys_2 (0 : Int))) ∧ ((Znth j keys_2 (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= ((n * n) * n)) ” &&
  “ (CountingState k values (i + 1) keys_2 left_data_2 right_data_2 ans) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data_2 (0 : Int))) ∧ ((Znth j left_data_2 (0 : Int)) <= (i + 1)))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data_2 (0 : Int))) ∧ ((Znth j right_data_2 (0 : Int)) <= (n - (i + 1))))) ”
  &&  (int64Array.full input n values)
  ** (int64Array.full a n values)
  ** (int64Array.seg vals (0 : Int) un keys_2)
  ** (int64Array.seg vals un n tail_2)
  ** (int64Array.full left un left_data_2)
  ** (int64Array.full right un right_data_2)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) ≠ ((Znth i values (0 : Int)) * k))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH4 : (retval < un)) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH11 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH12 : (a ≠ (0 : Int))) (PreH13 : (vals ≠ (0 : Int))) (PreH14 : (left ≠ (0 : Int))) (PreH15 : (right ≠ (0 : Int))) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (((@Zlength Int) (sorted)) = n)) (PreH28 : (((@Zlength Int) (keys)) = un)) (PreH29 : (((@Zlength Int) (tail)) = (n - un))) (PreH30 : (((@Zlength Int) (left_data)) = un)) (PreH31 : (((@Zlength Int) (right_data)) = un)) (PreH32 : (Permutation values sorted)) (PreH33 : (increasing sorted)) (PreH34 : (UniqueKeys sorted keys)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH37 : ((0 : Int) <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH40 : (CountingState k values i keys left_data right_data ans)) (PreH41 : (1 <= (Znth ix right_data (0 : Int)))) (PreH42 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  TT && emp 
|--
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int)) <= (((@Zlength Int) (values)) - (i + 1))))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) (0 : Int)) <= (i + 1)))) ” &&
  “ (CountingState k values (i + 1) keys ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) ans) ” &&
  “ (UniqueKeys values keys) ” &&
  “ (increasing values) ” &&
  “ (Permutation values values) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))) = un) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)))) = un) ”
  &&  emp
)

noncomputable def solver_entail_wit_12_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) ≠ ((Znth i values (0 : Int)) * k))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH4 : (retval < un)) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH11 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH12 : (a ≠ (0 : Int))) (PreH13 : (vals ≠ (0 : Int))) (PreH14 : (left ≠ (0 : Int))) (PreH15 : (right ≠ (0 : Int))) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (((@Zlength Int) (sorted)) = n)) (PreH28 : (((@Zlength Int) (keys)) = un)) (PreH29 : (((@Zlength Int) (tail)) = (n - un))) (PreH30 : (((@Zlength Int) (left_data)) = un)) (PreH31 : (((@Zlength Int) (right_data)) = un)) (PreH32 : (Permutation values sorted)) (PreH33 : (increasing sorted)) (PreH34 : (UniqueKeys sorted keys)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH37 : ((0 : Int) <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH40 : (CountingState k values i keys left_data right_data ans)) (PreH41 : (1 <= (Znth ix right_data (0 : Int)))) (PreH42 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int)) <= (((@Zlength Int) (values)) - (i + 1)))))

noncomputable def solver_entail_wit_12_5_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) ≠ ((Znth i values (0 : Int)) * k))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH4 : (retval < un)) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH11 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH12 : (a ≠ (0 : Int))) (PreH13 : (vals ≠ (0 : Int))) (PreH14 : (left ≠ (0 : Int))) (PreH15 : (right ≠ (0 : Int))) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (((@Zlength Int) (sorted)) = n)) (PreH28 : (((@Zlength Int) (keys)) = un)) (PreH29 : (((@Zlength Int) (tail)) = (n - un))) (PreH30 : (((@Zlength Int) (left_data)) = un)) (PreH31 : (((@Zlength Int) (right_data)) = un)) (PreH32 : (Permutation values sorted)) (PreH33 : (increasing sorted)) (PreH34 : (UniqueKeys sorted keys)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH37 : ((0 : Int) <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH40 : (CountingState k values i keys left_data right_data ans)) (PreH41 : (1 <= (Znth ix right_data (0 : Int)))) (PreH42 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) (0 : Int)) <= (i + 1))))

noncomputable def solver_entail_wit_12_5_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) ≠ ((Znth i values (0 : Int)) * k))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH4 : (retval < un)) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH11 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH12 : (a ≠ (0 : Int))) (PreH13 : (vals ≠ (0 : Int))) (PreH14 : (left ≠ (0 : Int))) (PreH15 : (right ≠ (0 : Int))) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (((@Zlength Int) (sorted)) = n)) (PreH28 : (((@Zlength Int) (keys)) = un)) (PreH29 : (((@Zlength Int) (tail)) = (n - un))) (PreH30 : (((@Zlength Int) (left_data)) = un)) (PreH31 : (((@Zlength Int) (right_data)) = un)) (PreH32 : (Permutation values sorted)) (PreH33 : (increasing sorted)) (PreH34 : (UniqueKeys sorted keys)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH37 : ((0 : Int) <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH40 : (CountingState k values i keys left_data right_data ans)) (PreH41 : (1 <= (Znth ix right_data (0 : Int)))) (PreH42 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (CountingState k values (i + 1) keys ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) ans)

noncomputable def solver_entail_wit_12_5_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) ≠ ((Znth i values (0 : Int)) * k))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH4 : (retval < un)) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH11 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH12 : (a ≠ (0 : Int))) (PreH13 : (vals ≠ (0 : Int))) (PreH14 : (left ≠ (0 : Int))) (PreH15 : (right ≠ (0 : Int))) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (((@Zlength Int) (sorted)) = n)) (PreH28 : (((@Zlength Int) (keys)) = un)) (PreH29 : (((@Zlength Int) (tail)) = (n - un))) (PreH30 : (((@Zlength Int) (left_data)) = un)) (PreH31 : (((@Zlength Int) (right_data)) = un)) (PreH32 : (Permutation values sorted)) (PreH33 : (increasing sorted)) (PreH34 : (UniqueKeys sorted keys)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH37 : ((0 : Int) <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH40 : (CountingState k values i keys left_data right_data ans)) (PreH41 : (1 <= (Znth ix right_data (0 : Int)))) (PreH42 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (UniqueKeys values keys)

noncomputable def solver_entail_wit_12_5_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) ≠ ((Znth i values (0 : Int)) * k))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH4 : (retval < un)) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH11 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH12 : (a ≠ (0 : Int))) (PreH13 : (vals ≠ (0 : Int))) (PreH14 : (left ≠ (0 : Int))) (PreH15 : (right ≠ (0 : Int))) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (((@Zlength Int) (sorted)) = n)) (PreH28 : (((@Zlength Int) (keys)) = un)) (PreH29 : (((@Zlength Int) (tail)) = (n - un))) (PreH30 : (((@Zlength Int) (left_data)) = un)) (PreH31 : (((@Zlength Int) (right_data)) = un)) (PreH32 : (Permutation values sorted)) (PreH33 : (increasing sorted)) (PreH34 : (UniqueKeys sorted keys)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH37 : ((0 : Int) <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH40 : (CountingState k values i keys left_data right_data ans)) (PreH41 : (1 <= (Znth ix right_data (0 : Int)))) (PreH42 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (increasing values)

noncomputable def solver_entail_wit_12_5_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) ≠ ((Znth i values (0 : Int)) * k))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH4 : (retval < un)) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH11 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH12 : (a ≠ (0 : Int))) (PreH13 : (vals ≠ (0 : Int))) (PreH14 : (left ≠ (0 : Int))) (PreH15 : (right ≠ (0 : Int))) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (((@Zlength Int) (sorted)) = n)) (PreH28 : (((@Zlength Int) (keys)) = un)) (PreH29 : (((@Zlength Int) (tail)) = (n - un))) (PreH30 : (((@Zlength Int) (left_data)) = un)) (PreH31 : (((@Zlength Int) (right_data)) = un)) (PreH32 : (Permutation values sorted)) (PreH33 : (increasing sorted)) (PreH34 : (UniqueKeys sorted keys)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH37 : ((0 : Int) <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH40 : (CountingState k values i keys left_data right_data ans)) (PreH41 : (1 <= (Znth ix right_data (0 : Int)))) (PreH42 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (Permutation values values)

noncomputable def solver_entail_wit_12_5_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) ≠ ((Znth i values (0 : Int)) * k))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH4 : (retval < un)) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH11 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH12 : (a ≠ (0 : Int))) (PreH13 : (vals ≠ (0 : Int))) (PreH14 : (left ≠ (0 : Int))) (PreH15 : (right ≠ (0 : Int))) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (((@Zlength Int) (sorted)) = n)) (PreH28 : (((@Zlength Int) (keys)) = un)) (PreH29 : (((@Zlength Int) (tail)) = (n - un))) (PreH30 : (((@Zlength Int) (left_data)) = un)) (PreH31 : (((@Zlength Int) (right_data)) = un)) (PreH32 : (Permutation values sorted)) (PreH33 : (increasing sorted)) (PreH34 : (UniqueKeys sorted keys)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH37 : ((0 : Int) <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH40 : (CountingState k values i keys left_data right_data ans)) (PreH41 : (1 <= (Znth ix right_data (0 : Int)))) (PreH42 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (((@Zlength Int) (((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))) = un)

noncomputable def solver_entail_wit_12_5_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) ≠ ((Znth i values (0 : Int)) * k))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH4 : (retval < un)) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH11 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH12 : (a ≠ (0 : Int))) (PreH13 : (vals ≠ (0 : Int))) (PreH14 : (left ≠ (0 : Int))) (PreH15 : (right ≠ (0 : Int))) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (((@Zlength Int) (sorted)) = n)) (PreH28 : (((@Zlength Int) (keys)) = un)) (PreH29 : (((@Zlength Int) (tail)) = (n - un))) (PreH30 : (((@Zlength Int) (left_data)) = un)) (PreH31 : (((@Zlength Int) (right_data)) = un)) (PreH32 : (Permutation values sorted)) (PreH33 : (increasing sorted)) (PreH34 : (UniqueKeys sorted keys)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH37 : ((0 : Int) <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH40 : (CountingState k values i keys left_data right_data ans)) (PreH41 : (1 <= (Znth ix right_data (0 : Int)))) (PreH42 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (((@Zlength Int) (((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)))) = un)

noncomputable def solver_entail_wit_12_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) ,
forall (PreH1 : ((Z.rem (Znth i values (0 : Int)) k) ≠ (0 : Int))) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (left ≠ (0 : Int))) (PreH5 : (right ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= ans)) (PreH16 : (ans <= ((n * n) * n))) (PreH17 : (((@Zlength Int) (sorted)) = n)) (PreH18 : (((@Zlength Int) (keys)) = un)) (PreH19 : (((@Zlength Int) (tail)) = (n - un))) (PreH20 : (((@Zlength Int) (left_data)) = un)) (PreH21 : (((@Zlength Int) (right_data)) = un)) (PreH22 : (Permutation values sorted)) (PreH23 : (increasing sorted)) (PreH24 : (UniqueKeys sorted keys)) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH27 : ((0 : Int) <= ix)) (PreH28 : (ix < un)) (PreH29 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH30 : (CountingState k values i keys left_data right_data ans)) (PreH31 : (1 <= (Znth ix right_data (0 : Int)))) (PreH32 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full left un ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)))
  ** (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
|--
  EX sorted_2 : (List Int), EX keys_2 : (List Int), EX tail_2 : (List Int), EX left_data_2 : (List Int), EX right_data_2 : (List Int),
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (left ≠ (0 : Int)) ” &&
  “ (right ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ (((@Zlength Int) (sorted_2)) = n) ” &&
  “ (((@Zlength Int) (keys_2)) = un) ” &&
  “ (((@Zlength Int) (tail_2)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data_2)) = un) ” &&
  “ (((@Zlength Int) (right_data_2)) = un) ” &&
  “ (Permutation values sorted_2) ” &&
  “ (increasing sorted_2) ” &&
  “ (UniqueKeys sorted_2 keys_2) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys_2 (0 : Int))) ∧ ((Znth j keys_2 (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= ((n * n) * n)) ” &&
  “ (CountingState k values (i + 1) keys_2 left_data_2 right_data_2 ans) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data_2 (0 : Int))) ∧ ((Znth j left_data_2 (0 : Int)) <= (i + 1)))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data_2 (0 : Int))) ∧ ((Znth j right_data_2 (0 : Int)) <= (n - (i + 1))))) ”
  &&  (int64Array.full input n values)
  ** (int64Array.full a n values)
  ** (int64Array.seg vals (0 : Int) un keys_2)
  ** (int64Array.seg vals un n tail_2)
  ** (int64Array.full left un left_data_2)
  ** (int64Array.full right un right_data_2)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) ,
forall (PreH1 : ((Z.rem (Znth i values (0 : Int)) k) ≠ (0 : Int))) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (left ≠ (0 : Int))) (PreH5 : (right ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= ans)) (PreH16 : (ans <= ((n * n) * n))) (PreH17 : (((@Zlength Int) (sorted)) = n)) (PreH18 : (((@Zlength Int) (keys)) = un)) (PreH19 : (((@Zlength Int) (tail)) = (n - un))) (PreH20 : (((@Zlength Int) (left_data)) = un)) (PreH21 : (((@Zlength Int) (right_data)) = un)) (PreH22 : (Permutation values sorted)) (PreH23 : (increasing sorted)) (PreH24 : (UniqueKeys sorted keys)) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH27 : ((0 : Int) <= ix)) (PreH28 : (ix < un)) (PreH29 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH30 : (CountingState k values i keys left_data right_data ans)) (PreH31 : (1 <= (Znth ix right_data (0 : Int)))) (PreH32 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  TT && emp 
|--
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int)) <= (((@Zlength Int) (values)) - (i + 1))))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) (0 : Int)) <= (i + 1)))) ” &&
  “ (CountingState k values (i + 1) keys ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) ans) ” &&
  “ (UniqueKeys values keys) ” &&
  “ (increasing values) ” &&
  “ (Permutation values values) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))) = un) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)))) = un) ”
  &&  emp
)

noncomputable def solver_entail_wit_12_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) ,
forall (PreH1 : ((Z.rem (Znth i values (0 : Int)) k) ≠ (0 : Int))) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (left ≠ (0 : Int))) (PreH5 : (right ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= ans)) (PreH16 : (ans <= ((n * n) * n))) (PreH17 : (((@Zlength Int) (sorted)) = n)) (PreH18 : (((@Zlength Int) (keys)) = un)) (PreH19 : (((@Zlength Int) (tail)) = (n - un))) (PreH20 : (((@Zlength Int) (left_data)) = un)) (PreH21 : (((@Zlength Int) (right_data)) = un)) (PreH22 : (Permutation values sorted)) (PreH23 : (increasing sorted)) (PreH24 : (UniqueKeys sorted keys)) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH27 : ((0 : Int) <= ix)) (PreH28 : (ix < un)) (PreH29 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH30 : (CountingState k values i keys left_data right_data ans)) (PreH31 : (1 <= (Znth ix right_data (0 : Int)))) (PreH32 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int)) <= (((@Zlength Int) (values)) - (i + 1)))))

noncomputable def solver_entail_wit_12_6_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) ,
forall (PreH1 : ((Z.rem (Znth i values (0 : Int)) k) ≠ (0 : Int))) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (left ≠ (0 : Int))) (PreH5 : (right ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= ans)) (PreH16 : (ans <= ((n * n) * n))) (PreH17 : (((@Zlength Int) (sorted)) = n)) (PreH18 : (((@Zlength Int) (keys)) = un)) (PreH19 : (((@Zlength Int) (tail)) = (n - un))) (PreH20 : (((@Zlength Int) (left_data)) = un)) (PreH21 : (((@Zlength Int) (right_data)) = un)) (PreH22 : (Permutation values sorted)) (PreH23 : (increasing sorted)) (PreH24 : (UniqueKeys sorted keys)) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH27 : ((0 : Int) <= ix)) (PreH28 : (ix < un)) (PreH29 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH30 : (CountingState k values i keys left_data right_data ans)) (PreH31 : (1 <= (Znth ix right_data (0 : Int)))) (PreH32 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) (0 : Int)) <= (i + 1))))

noncomputable def solver_entail_wit_12_6_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) ,
forall (PreH1 : ((Z.rem (Znth i values (0 : Int)) k) ≠ (0 : Int))) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (left ≠ (0 : Int))) (PreH5 : (right ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= ans)) (PreH16 : (ans <= ((n * n) * n))) (PreH17 : (((@Zlength Int) (sorted)) = n)) (PreH18 : (((@Zlength Int) (keys)) = un)) (PreH19 : (((@Zlength Int) (tail)) = (n - un))) (PreH20 : (((@Zlength Int) (left_data)) = un)) (PreH21 : (((@Zlength Int) (right_data)) = un)) (PreH22 : (Permutation values sorted)) (PreH23 : (increasing sorted)) (PreH24 : (UniqueKeys sorted keys)) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH27 : ((0 : Int) <= ix)) (PreH28 : (ix < un)) (PreH29 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH30 : (CountingState k values i keys left_data right_data ans)) (PreH31 : (1 <= (Znth ix right_data (0 : Int)))) (PreH32 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (CountingState k values (i + 1) keys ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) ans)

noncomputable def solver_entail_wit_12_6_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) ,
forall (PreH1 : ((Z.rem (Znth i values (0 : Int)) k) ≠ (0 : Int))) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (left ≠ (0 : Int))) (PreH5 : (right ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= ans)) (PreH16 : (ans <= ((n * n) * n))) (PreH17 : (((@Zlength Int) (sorted)) = n)) (PreH18 : (((@Zlength Int) (keys)) = un)) (PreH19 : (((@Zlength Int) (tail)) = (n - un))) (PreH20 : (((@Zlength Int) (left_data)) = un)) (PreH21 : (((@Zlength Int) (right_data)) = un)) (PreH22 : (Permutation values sorted)) (PreH23 : (increasing sorted)) (PreH24 : (UniqueKeys sorted keys)) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH27 : ((0 : Int) <= ix)) (PreH28 : (ix < un)) (PreH29 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH30 : (CountingState k values i keys left_data right_data ans)) (PreH31 : (1 <= (Znth ix right_data (0 : Int)))) (PreH32 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (UniqueKeys values keys)

noncomputable def solver_entail_wit_12_6_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) ,
forall (PreH1 : ((Z.rem (Znth i values (0 : Int)) k) ≠ (0 : Int))) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (left ≠ (0 : Int))) (PreH5 : (right ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= ans)) (PreH16 : (ans <= ((n * n) * n))) (PreH17 : (((@Zlength Int) (sorted)) = n)) (PreH18 : (((@Zlength Int) (keys)) = un)) (PreH19 : (((@Zlength Int) (tail)) = (n - un))) (PreH20 : (((@Zlength Int) (left_data)) = un)) (PreH21 : (((@Zlength Int) (right_data)) = un)) (PreH22 : (Permutation values sorted)) (PreH23 : (increasing sorted)) (PreH24 : (UniqueKeys sorted keys)) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH27 : ((0 : Int) <= ix)) (PreH28 : (ix < un)) (PreH29 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH30 : (CountingState k values i keys left_data right_data ans)) (PreH31 : (1 <= (Znth ix right_data (0 : Int)))) (PreH32 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (increasing values)

noncomputable def solver_entail_wit_12_6_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) ,
forall (PreH1 : ((Z.rem (Znth i values (0 : Int)) k) ≠ (0 : Int))) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (left ≠ (0 : Int))) (PreH5 : (right ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= ans)) (PreH16 : (ans <= ((n * n) * n))) (PreH17 : (((@Zlength Int) (sorted)) = n)) (PreH18 : (((@Zlength Int) (keys)) = un)) (PreH19 : (((@Zlength Int) (tail)) = (n - un))) (PreH20 : (((@Zlength Int) (left_data)) = un)) (PreH21 : (((@Zlength Int) (right_data)) = un)) (PreH22 : (Permutation values sorted)) (PreH23 : (increasing sorted)) (PreH24 : (UniqueKeys sorted keys)) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH27 : ((0 : Int) <= ix)) (PreH28 : (ix < un)) (PreH29 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH30 : (CountingState k values i keys left_data right_data ans)) (PreH31 : (1 <= (Znth ix right_data (0 : Int)))) (PreH32 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (Permutation values values)

noncomputable def solver_entail_wit_12_6_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) ,
forall (PreH1 : ((Z.rem (Znth i values (0 : Int)) k) ≠ (0 : Int))) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (left ≠ (0 : Int))) (PreH5 : (right ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= ans)) (PreH16 : (ans <= ((n * n) * n))) (PreH17 : (((@Zlength Int) (sorted)) = n)) (PreH18 : (((@Zlength Int) (keys)) = un)) (PreH19 : (((@Zlength Int) (tail)) = (n - un))) (PreH20 : (((@Zlength Int) (left_data)) = un)) (PreH21 : (((@Zlength Int) (right_data)) = un)) (PreH22 : (Permutation values sorted)) (PreH23 : (increasing sorted)) (PreH24 : (UniqueKeys sorted keys)) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH27 : ((0 : Int) <= ix)) (PreH28 : (ix < un)) (PreH29 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH30 : (CountingState k values i keys left_data right_data ans)) (PreH31 : (1 <= (Znth ix right_data (0 : Int)))) (PreH32 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (((@Zlength Int) (((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))) = un)

noncomputable def solver_entail_wit_12_6_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) ,
forall (PreH1 : ((Z.rem (Znth i values (0 : Int)) k) ≠ (0 : Int))) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (left ≠ (0 : Int))) (PreH5 : (right ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= ans)) (PreH16 : (ans <= ((n * n) * n))) (PreH17 : (((@Zlength Int) (sorted)) = n)) (PreH18 : (((@Zlength Int) (keys)) = un)) (PreH19 : (((@Zlength Int) (tail)) = (n - un))) (PreH20 : (((@Zlength Int) (left_data)) = un)) (PreH21 : (((@Zlength Int) (right_data)) = un)) (PreH22 : (Permutation values sorted)) (PreH23 : (increasing sorted)) (PreH24 : (UniqueKeys sorted keys)) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH27 : ((0 : Int) <= ix)) (PreH28 : (ix < un)) (PreH29 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH30 : (CountingState k values i keys left_data right_data ans)) (PreH31 : (1 <= (Znth ix right_data (0 : Int)))) (PreH32 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (((@Zlength Int) (((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)))) = un)

noncomputable def solver_entail_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (left ≠ (0 : Int))) (PreH5 : (right ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (((@Zlength Int) (sorted)) = n)) (PreH14 : (((@Zlength Int) (keys)) = un)) (PreH15 : (((@Zlength Int) (tail)) = (n - un))) (PreH16 : (((@Zlength Int) (left_data)) = un)) (PreH17 : (((@Zlength Int) (right_data)) = un)) (PreH18 : (Permutation values sorted)) (PreH19 : (increasing sorted)) (PreH20 : (UniqueKeys sorted keys)) (PreH21 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (CountingState k values i keys left_data right_data ans)) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full input n values)
  ** (int64Array.full a n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)
  ** (int64Array.full right un right_data)
|--
  EX keys_2 : (List Int), EX tail_2 : (List Int), EX left_data_2 : (List Int), EX right_data_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_lib.Spec  k values ans) ” &&
  “ (((@Zlength Int) (keys_2)) = un) ” &&
  “ (((@Zlength Int) (tail_2)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data_2)) = un) ” &&
  “ (((@Zlength Int) (right_data_2)) = un) ”
  &&  (int64Array.full input n values)
  ** (int64Array.full a n values)
  ** (int64Array.full vals n (keys_2 ++ tail_2))
  ** (int64Array.full left un left_data_2)
  ** (int64Array.full right un right_data_2)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (left ≠ (0 : Int))) (PreH5 : (right ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (((@Zlength Int) (sorted)) = n)) (PreH14 : (((@Zlength Int) (keys)) = un)) (PreH15 : (((@Zlength Int) (tail)) = (n - un))) (PreH16 : (((@Zlength Int) (left_data)) = un)) (PreH17 : (((@Zlength Int) (right_data)) = un)) (PreH18 : (Permutation values sorted)) (PreH19 : (increasing sorted)) (PreH20 : (UniqueKeys sorted keys)) (PreH21 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (CountingState k values i keys left_data right_data ans)) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
|--
  EX keys_2 : (List Int), EX tail_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_lib.Spec  k values ans) ” &&
  “ (((@Zlength Int) (keys_2)) = un) ” &&
  “ (((@Zlength Int) (tail_2)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data)) = un) ” &&
  “ (((@Zlength Int) (right_data)) = un) ”
  &&  (int64Array.full vals n (keys_2 ++ tail_2))
)

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (ans : Int) (un : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_lib.Spec  k values ans)) (PreH3 : (((@Zlength Int) (keys)) = un)) (PreH4 : (((@Zlength Int) (tail)) = (n - un))) (PreH5 : (((@Zlength Int) (left_data)) = un)) (PreH6 : (((@Zlength Int) (right_data)) = un)) ,
  (int64Array.full input n values)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_lib.Spec  k values ans) ”
  &&  (int64Array.full input n values)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 200000)) (PreH3 : (1 <= ((@Zlength Int) (values)))) (PreH4 : (((@Zlength Int) (values)) <= 200000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((-1000000000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH6 : (n = ((@Zlength Int) (values)))) ,
  (int64Array.full input n values)
|--
  “ ((0 : Int) <= n) ” &&
  “ ((n * sizeof(INT64)) = (n * sizeof(INT64))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((-1000000000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ”
  &&  (int64Array.full input n values)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (1 <= k)) (PreH3 : (k <= 200000)) (PreH4 : (1 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((-1000000000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH7 : (n = ((@Zlength Int) (values)))) ,
  (int64Array.undef_full retval n)
  ** (int64Array.full input n values)
|--
  “ ((0 : Int) <= n) ” &&
  “ ((n * sizeof(INT64)) = (n * sizeof(INT64))) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((-1000000000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ”
  &&  (int64Array.undef_full retval n)
  ** (int64Array.full input n values)

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (a : Int) (vals : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= 200000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) ,
  (int64Array.full input n values)
  ** (int64Array.seg a (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (values)))
  ** (int64Array.undef_seg a i n)
  ** (int64Array.seg vals (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (values)))
  ** (int64Array.undef_seg vals i n)
|--
  “ (i < n) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ”
  &&  (((input + (i * sizeof(INT64)))) # Int64 |-> ((Znth i values (0 : Int))))
  ** (int64Array.missing_i input i (0 : Int) n values)
  ** (int64Array.seg a (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (values)))
  ** (int64Array.undef_seg a i n)
  ** (int64Array.seg vals (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (values)))
  ** (int64Array.undef_seg vals i n)

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (a : Int) (vals : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= 200000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) ,
  (int64Array.full input n values)
  ** (int64Array.seg a (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (values)))
  ** (int64Array.undef_seg a i n)
  ** (int64Array.seg vals (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (values)))
  ** (int64Array.undef_seg vals i n)
|--
  “ (i < n) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_seg a (i + 1) n)
  ** (int64Array.full input n values)
  ** (int64Array.seg a (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (values)))
  ** (int64Array.seg vals (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (values)))
  ** (int64Array.undef_seg vals i n)

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (a : Int) (vals : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= 200000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) ,
  (int64Array.seg a (0 : Int) (i + 1) (((@sublist Int) ((0 : Int)) (i) (values)) ++ ((Znth i values (0 : Int)) :: (@List.nil Int))))
  ** (int64Array.undef_seg a (i + 1) n)
  ** (int64Array.full input n values)
  ** (int64Array.seg vals (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (values)))
  ** (int64Array.undef_seg vals i n)
|--
  “ (i < n) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ”
  &&  (((input + (i * sizeof(INT64)))) # Int64 |-> ((Znth i values (0 : Int))))
  ** (int64Array.missing_i input i (0 : Int) n values)
  ** (int64Array.seg a (0 : Int) (i + 1) (((@sublist Int) ((0 : Int)) (i) (values)) ++ ((Znth i values (0 : Int)) :: (@List.nil Int))))
  ** (int64Array.undef_seg a (i + 1) n)
  ** (int64Array.seg vals (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (values)))
  ** (int64Array.undef_seg vals i n)

noncomputable def solver_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (a : Int) (vals : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= 200000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) ,
  (int64Array.full input n values)
  ** (int64Array.seg a (0 : Int) (i + 1) (((@sublist Int) ((0 : Int)) (i) (values)) ++ ((Znth i values (0 : Int)) :: (@List.nil Int))))
  ** (int64Array.undef_seg a (i + 1) n)
  ** (int64Array.seg vals (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (values)))
  ** (int64Array.undef_seg vals i n)
|--
  “ (i < n) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ”
  &&  (((vals + (i * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_seg vals (i + 1) n)
  ** (int64Array.full input n values)
  ** (int64Array.seg a (0 : Int) (i + 1) (((@sublist Int) ((0 : Int)) (i) (values)) ++ ((Znth i values (0 : Int)) :: (@List.nil Int))))
  ** (int64Array.undef_seg a (i + 1) n)
  ** (int64Array.seg vals (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (values)))

noncomputable def solver_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (a : Int) (vals : Int) ,
forall (PreH1 : (a ≠ (0 : Int))) (PreH2 : (vals ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= 200000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) ,
(  (int64Array.full input n values)
  ** (int64Array.full a n values)
  ** (int64Array.full vals n values) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_ll" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int64 |-> (vx))
  ** ((y) # Int64 |-> (vy))))
(fun ((x, y) : Int × Int) (retval : Int) =>
  (“ (CompareResult vx vy retval) ”
  &&  ((x) # Int64 |-> (vx))
  ** ((y) # Int64 |-> (vy)))) F)))
|--
(  “ (n = ((@Zlength Int) (values))) ” &&
  “ (sizeof(INT64) = sizeof(INT64)) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ”
  &&  (int64Array.full vals n values)
  ** (int64Array.full input n values)
  ** (int64Array.full a n values) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_ll" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int64 |-> (vx))
  ** ((y) # Int64 |-> (vy))))
(fun ((x, y) : Int × Int) (retval : Int) =>
  (“ (CompareResult vx vy retval) ”
  &&  ((x) # Int64 |-> (vx))
  ** ((y) # Int64 |-> (vy)))) F)))

noncomputable def solver_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (storage : (List Int)) (a : Int) (vals : Int) (i : Int) (un : Int) ,
forall (PreH1 : (i ≠ (0 : Int))) (PreH2 : (i < n)) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (vals ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH11 : (((@Zlength Int) (sorted)) = n)) (PreH12 : (((@Zlength Int) (storage)) = n)) (PreH13 : (Permutation values sorted)) (PreH14 : (increasing sorted)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= n)) (PreH17 : ((0 : Int) <= un)) (PreH18 : (un <= i)) (PreH19 : (CompressionState sorted i un storage)) ,
  (int64Array.full input n values)
  ** (int64Array.full a n values)
  ** (int64Array.full vals n storage)
|--
  “ (i ≠ (0 : Int)) ” &&
  “ (i < n) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (((@Zlength Int) (storage)) = n) ” &&
  “ (Permutation values sorted) ” &&
  “ (increasing sorted) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= un) ” &&
  “ (un <= i) ” &&
  “ (CompressionState sorted i un storage) ”
  &&  (((vals + (i * sizeof(INT64)))) # Int64 |-> ((Znth i storage (0 : Int))))
  ** (int64Array.missing_i vals i (0 : Int) n storage)
  ** (int64Array.full input n values)
  ** (int64Array.full a n values)

noncomputable def solver_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (storage : (List Int)) (a : Int) (vals : Int) (i : Int) (un : Int) ,
forall (PreH1 : (i ≠ (0 : Int))) (PreH2 : (i < n)) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (vals ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH11 : (((@Zlength Int) (sorted)) = n)) (PreH12 : (((@Zlength Int) (storage)) = n)) (PreH13 : (Permutation values sorted)) (PreH14 : (increasing sorted)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= n)) (PreH17 : ((0 : Int) <= un)) (PreH18 : (un <= i)) (PreH19 : (CompressionState sorted i un storage)) ,
  (int64Array.full vals n storage)
  ** (int64Array.full input n values)
  ** (int64Array.full a n values)
|--
  “ (i ≠ (0 : Int)) ” &&
  “ (i < n) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (((@Zlength Int) (storage)) = n) ” &&
  “ (Permutation values sorted) ” &&
  “ (increasing sorted) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= un) ” &&
  “ (un <= i) ” &&
  “ (CompressionState sorted i un storage) ”
  &&  (((vals + ((i - 1) * sizeof(INT64)))) # Int64 |-> ((Znth (i - 1) storage (0 : Int))))
  ** (int64Array.missing_i vals (i - 1) (0 : Int) n storage)
  ** (int64Array.full input n values)
  ** (int64Array.full a n values)

noncomputable def solver_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (storage : (List Int)) (a : Int) (vals : Int) (i : Int) (un : Int) ,
forall (PreH1 : (i = (0 : Int))) (PreH2 : (i < n)) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (vals ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH11 : (((@Zlength Int) (sorted)) = n)) (PreH12 : (((@Zlength Int) (storage)) = n)) (PreH13 : (Permutation values sorted)) (PreH14 : (increasing sorted)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= n)) (PreH17 : ((0 : Int) <= un)) (PreH18 : (un <= i)) (PreH19 : (CompressionState sorted i un storage)) ,
  (int64Array.full input n values)
  ** (int64Array.full a n values)
  ** (int64Array.full vals n storage)
|--
  “ (i = (0 : Int)) ” &&
  “ (i < n) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (((@Zlength Int) (storage)) = n) ” &&
  “ (Permutation values sorted) ” &&
  “ (increasing sorted) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= un) ” &&
  “ (un <= i) ” &&
  “ (CompressionState sorted i un storage) ”
  &&  (((vals + (i * sizeof(INT64)))) # Int64 |-> ((Znth i storage (0 : Int))))
  ** (int64Array.missing_i vals i (0 : Int) n storage)
  ** (int64Array.full input n values)
  ** (int64Array.full a n values)

noncomputable def solver_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (storage : (List Int)) (a : Int) (vals : Int) (i : Int) (un : Int) ,
forall (PreH1 : (i = (0 : Int))) (PreH2 : (i < n)) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (vals ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH11 : (((@Zlength Int) (sorted)) = n)) (PreH12 : (((@Zlength Int) (storage)) = n)) (PreH13 : (Permutation values sorted)) (PreH14 : (increasing sorted)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= n)) (PreH17 : ((0 : Int) <= un)) (PreH18 : (un <= i)) (PreH19 : (CompressionState sorted i un storage)) ,
  (int64Array.full vals n storage)
  ** (int64Array.full input n values)
  ** (int64Array.full a n values)
|--
  “ (i = (0 : Int)) ” &&
  “ (i < n) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (((@Zlength Int) (storage)) = n) ” &&
  “ (Permutation values sorted) ” &&
  “ (increasing sorted) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= un) ” &&
  “ (un <= i) ” &&
  “ (CompressionState sorted i un storage) ”
  &&  (((vals + (un * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i vals un (0 : Int) n storage)
  ** (int64Array.full input n values)
  ** (int64Array.full a n values)

noncomputable def solver_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (storage : (List Int)) (a : Int) (vals : Int) (i : Int) (un : Int) ,
forall (PreH1 : ((Znth i storage (0 : Int)) ≠ (Znth (i - 1) storage (0 : Int)))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : (a ≠ (0 : Int))) (PreH5 : (vals ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (((@Zlength Int) (sorted)) = n)) (PreH13 : (((@Zlength Int) (storage)) = n)) (PreH14 : (Permutation values sorted)) (PreH15 : (increasing sorted)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : ((0 : Int) <= un)) (PreH19 : (un <= i)) (PreH20 : (CompressionState sorted i un storage)) ,
  (int64Array.full vals n storage)
  ** (int64Array.full input n values)
  ** (int64Array.full a n values)
|--
  “ ((Znth i storage (0 : Int)) ≠ (Znth (i - 1) storage (0 : Int))) ” &&
  “ (i ≠ (0 : Int)) ” &&
  “ (i < n) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (((@Zlength Int) (storage)) = n) ” &&
  “ (Permutation values sorted) ” &&
  “ (increasing sorted) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= un) ” &&
  “ (un <= i) ” &&
  “ (CompressionState sorted i un storage) ”
  &&  (((vals + (i * sizeof(INT64)))) # Int64 |-> ((Znth i storage (0 : Int))))
  ** (int64Array.missing_i vals i (0 : Int) n storage)
  ** (int64Array.full input n values)
  ** (int64Array.full a n values)

noncomputable def solver_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (storage : (List Int)) (a : Int) (vals : Int) (i : Int) (un : Int) ,
forall (PreH1 : ((Znth i storage (0 : Int)) ≠ (Znth (i - 1) storage (0 : Int)))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : (a ≠ (0 : Int))) (PreH5 : (vals ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (((@Zlength Int) (sorted)) = n)) (PreH13 : (((@Zlength Int) (storage)) = n)) (PreH14 : (Permutation values sorted)) (PreH15 : (increasing sorted)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : ((0 : Int) <= un)) (PreH19 : (un <= i)) (PreH20 : (CompressionState sorted i un storage)) ,
  (int64Array.full vals n storage)
  ** (int64Array.full input n values)
  ** (int64Array.full a n values)
|--
  “ ((Znth i storage (0 : Int)) ≠ (Znth (i - 1) storage (0 : Int))) ” &&
  “ (i ≠ (0 : Int)) ” &&
  “ (i < n) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (((@Zlength Int) (storage)) = n) ” &&
  “ (Permutation values sorted) ” &&
  “ (increasing sorted) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= un) ” &&
  “ (un <= i) ” &&
  “ (CompressionState sorted i un storage) ”
  &&  (((vals + (un * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i vals un (0 : Int) n storage)
  ** (int64Array.full input n values)
  ** (int64Array.full a n values)

noncomputable def solver_partial_solve_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (a : Int) (vals : Int) (un : Int) ,
forall (PreH1 : (a ≠ (0 : Int))) (PreH2 : (vals ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= 200000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (1 <= un)) (PreH9 : (un <= n)) (PreH10 : (((@Zlength Int) (sorted)) = n)) (PreH11 : (((@Zlength Int) (keys)) = un)) (PreH12 : (((@Zlength Int) (tail)) = (n - un))) (PreH13 : (Permutation values sorted)) (PreH14 : (increasing sorted)) (PreH15 : (UniqueKeys sorted keys)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) ,
  (int64Array.full input n values)
  ** (int64Array.full a n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
|--
  “ ((0 : Int) <= un) ” &&
  “ (un = un) ” &&
  “ (sizeof(INT64) = sizeof(INT64)) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (((@Zlength Int) (keys)) = un) ” &&
  “ (((@Zlength Int) (tail)) = (n - un)) ” &&
  “ (Permutation values sorted) ” &&
  “ (increasing sorted) ” &&
  “ (UniqueKeys sorted keys) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000))) ”
  &&  (int64Array.full input n values)
  ** (int64Array.full a n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)

noncomputable def solver_partial_solve_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (a : Int) (vals : Int) (un : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= 200000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= un)) (PreH10 : (un <= n)) (PreH11 : (((@Zlength Int) (sorted)) = n)) (PreH12 : (((@Zlength Int) (keys)) = un)) (PreH13 : (((@Zlength Int) (tail)) = (n - un))) (PreH14 : (Permutation values sorted)) (PreH15 : (increasing sorted)) (PreH16 : (UniqueKeys sorted keys)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) ,
  (int64Array.full retval un ((@repeat_Z Int) ((0 : Int)) (un)))
  ** (int64Array.full input n values)
  ** (int64Array.full a n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
|--
  “ ((0 : Int) <= un) ” &&
  “ (un = un) ” &&
  “ (sizeof(INT64) = sizeof(INT64)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (((@Zlength Int) (keys)) = un) ” &&
  “ (((@Zlength Int) (tail)) = (n - un)) ” &&
  “ (Permutation values sorted) ” &&
  “ (increasing sorted) ” &&
  “ (UniqueKeys sorted keys) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000))) ”
  &&  (int64Array.full retval un ((@repeat_Z Int) ((0 : Int)) (un)))
  ** (int64Array.full input n values)
  ** (int64Array.full a n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)

noncomputable def solver_partial_solve_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (left ≠ (0 : Int))) (PreH5 : (right ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (((@Zlength Int) (sorted)) = n)) (PreH14 : (((@Zlength Int) (keys)) = un)) (PreH15 : (((@Zlength Int) (tail)) = (n - un))) (PreH16 : (((@Zlength Int) (left_data)) = un)) (PreH17 : (((@Zlength Int) (right_data)) = un)) (PreH18 : (Permutation values sorted)) (PreH19 : (increasing sorted)) (PreH20 : (UniqueKeys sorted keys)) (PreH21 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= n)) (PreH25 : (RightBuildState values i keys right_data)) (PreH26 : (left_data = ((@repeat_Z Int) ((0 : Int)) (un)))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= i)))) ,
  (int64Array.full input n values)
  ** (int64Array.full a n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)
  ** (int64Array.full right un right_data)
|--
  “ (i < n) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (left ≠ (0 : Int)) ” &&
  “ (right ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (((@Zlength Int) (keys)) = un) ” &&
  “ (((@Zlength Int) (tail)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data)) = un) ” &&
  “ (((@Zlength Int) (right_data)) = un) ” &&
  “ (Permutation values sorted) ” &&
  “ (increasing sorted) ” &&
  “ (UniqueKeys sorted keys) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (RightBuildState values i keys right_data) ” &&
  “ (left_data = ((@repeat_Z Int) ((0 : Int)) (un))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= i))) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64 |-> ((Znth i values (0 : Int))))
  ** (int64Array.missing_i a i (0 : Int) n values)
  ** (int64Array.full input n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)
  ** (int64Array.full right un right_data)

noncomputable def solver_partial_solve_wit_17_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (left ≠ (0 : Int))) (PreH5 : (right ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (((@Zlength Int) (sorted)) = n)) (PreH14 : (((@Zlength Int) (keys)) = un)) (PreH15 : (((@Zlength Int) (tail)) = (n - un))) (PreH16 : (((@Zlength Int) (left_data)) = un)) (PreH17 : (((@Zlength Int) (right_data)) = un)) (PreH18 : (Permutation values sorted)) (PreH19 : (increasing sorted)) (PreH20 : (UniqueKeys sorted keys)) (PreH21 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= n)) (PreH25 : (RightBuildState values i keys right_data)) (PreH26 : (left_data = ((@repeat_Z Int) ((0 : Int)) (un)))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= i)))) ,
  (int64Array.full a n values)
  ** ((( &( "index" ) )) # Int |->_)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)
  ** (int64Array.full right un right_data)
|--
  “ (increasing keys) ”
) ∨
(
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) ,
forall (PreH1 : (k <= 9223372036854775807)) (PreH2 : (k >= (-9223372036854775808))) (PreH3 : (i <= INT_MAX)) (PreH4 : (un <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (i >= INT_MIN)) (PreH7 : (un >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < n)) (PreH10 : (a ≠ (0 : Int))) (PreH11 : (vals ≠ (0 : Int))) (PreH12 : (left ≠ (0 : Int))) (PreH13 : (right ≠ (0 : Int))) (PreH14 : (n = ((@Zlength Int) (values)))) (PreH15 : (1 <= k)) (PreH16 : (k <= 200000)) (PreH17 : (1 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (1 <= un)) (PreH20 : (un <= n)) (PreH21 : (((@Zlength Int) (sorted)) = n)) (PreH22 : (((@Zlength Int) (keys)) = un)) (PreH23 : (((@Zlength Int) (tail)) = (n - un))) (PreH24 : (((@Zlength Int) (left_data)) = un)) (PreH25 : (((@Zlength Int) (right_data)) = un)) (PreH26 : (Permutation values sorted)) (PreH27 : (increasing sorted)) (PreH28 : (UniqueKeys sorted keys)) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i <= n)) (PreH33 : (RightBuildState values i keys right_data)) (PreH34 : (left_data = ((@repeat_Z Int) ((0 : Int)) (un)))) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= i)))) ,
  (int64Array.full a n values)
  ** ((( &( "index" ) )) # Int |->_)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)
  ** (int64Array.full right un right_data)
|--
  “ (increasing keys) ”
)

noncomputable def solver_partial_solve_wit_17_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) ,
forall (PreH1 : (k <= 9223372036854775807)) (PreH2 : (k >= (-9223372036854775808))) (PreH3 : (i <= INT_MAX)) (PreH4 : (un <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (i >= INT_MIN)) (PreH7 : (un >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < n)) (PreH10 : (a ≠ (0 : Int))) (PreH11 : (vals ≠ (0 : Int))) (PreH12 : (left ≠ (0 : Int))) (PreH13 : (right ≠ (0 : Int))) (PreH14 : (n = ((@Zlength Int) (values)))) (PreH15 : (1 <= k)) (PreH16 : (k <= 200000)) (PreH17 : (1 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (1 <= un)) (PreH20 : (un <= n)) (PreH21 : (((@Zlength Int) (sorted)) = n)) (PreH22 : (((@Zlength Int) (keys)) = un)) (PreH23 : (((@Zlength Int) (tail)) = (n - un))) (PreH24 : (((@Zlength Int) (left_data)) = un)) (PreH25 : (((@Zlength Int) (right_data)) = un)) (PreH26 : (Permutation values sorted)) (PreH27 : (increasing sorted)) (PreH28 : (UniqueKeys sorted keys)) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i <= n)) (PreH33 : (RightBuildState values i keys right_data)) (PreH34 : (left_data = ((@repeat_Z Int) ((0 : Int)) (un)))) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= i)))) ,
  (int64Array.full a n values)
  ** ((( &( "index" ) )) # Int |->_)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)
  ** (int64Array.full right un right_data)
|--
  “ (increasing keys) ”

noncomputable def solver_partial_solve_wit_17_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (left ≠ (0 : Int))) (PreH5 : (right ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (((@Zlength Int) (sorted)) = n)) (PreH14 : (((@Zlength Int) (keys)) = un)) (PreH15 : (((@Zlength Int) (tail)) = (n - un))) (PreH16 : (((@Zlength Int) (left_data)) = un)) (PreH17 : (((@Zlength Int) (right_data)) = un)) (PreH18 : (Permutation values sorted)) (PreH19 : (increasing sorted)) (PreH20 : (UniqueKeys sorted keys)) (PreH21 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= n)) (PreH25 : (RightBuildState values i keys right_data)) (PreH26 : (left_data = ((@repeat_Z Int) ((0 : Int)) (un)))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= i)))) ,
  (int64Array.full a n values)
  ** (int64Array.full input n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)
  ** (int64Array.full right un right_data)
|--
  “ (un = ((@Zlength Int) (keys))) ” &&
  “ ((0 : Int) <= un) ” &&
  “ (un <= 200000) ” &&
  “ (increasing keys) ” &&
  “ (i < n) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (left ≠ (0 : Int)) ” &&
  “ (right ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (((@Zlength Int) (keys)) = un) ” &&
  “ (((@Zlength Int) (tail)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data)) = un) ” &&
  “ (((@Zlength Int) (right_data)) = un) ” &&
  “ (Permutation values sorted) ” &&
  “ (increasing sorted) ” &&
  “ (UniqueKeys sorted keys) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (RightBuildState values i keys right_data) ” &&
  “ (left_data = ((@repeat_Z Int) ((0 : Int)) (un))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= i))) ”
  &&  (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)
  ** (int64Array.full right un right_data)

noncomputable def solver_partial_solve_wit_17 [programVariables : CEnv] : Prop :=
  solver_partial_solve_wit_17_pure (programVariables := programVariables) -> solver_partial_solve_wit_17_aux (programVariables := programVariables)

noncomputable def solver_partial_solve_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (index : Int) ,
forall (PreH1 : (a ≠ (0 : Int))) (PreH2 : (vals ≠ (0 : Int))) (PreH3 : (left ≠ (0 : Int))) (PreH4 : (right ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (((@Zlength Int) (sorted)) = n)) (PreH15 : (((@Zlength Int) (keys)) = un)) (PreH16 : (((@Zlength Int) (tail)) = (n - un))) (PreH17 : (((@Zlength Int) (left_data)) = un)) (PreH18 : (((@Zlength Int) (right_data)) = un)) (PreH19 : (Permutation values sorted)) (PreH20 : (increasing sorted)) (PreH21 : (UniqueKeys sorted keys)) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH23 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH24 : ((0 : Int) <= index)) (PreH25 : (index < un)) (PreH26 : (KeyAt keys (Znth i values (0 : Int)) index)) (PreH27 : (RightBuildState values i keys right_data)) (PreH28 : (left_data = ((@repeat_Z Int) ((0 : Int)) (un)))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= i)))) ,
  (int64Array.full input n values)
  ** (int64Array.full a n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)
  ** (int64Array.full right un right_data)
|--
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (left ≠ (0 : Int)) ” &&
  “ (right ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (((@Zlength Int) (keys)) = un) ” &&
  “ (((@Zlength Int) (tail)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data)) = un) ” &&
  “ (((@Zlength Int) (right_data)) = un) ” &&
  “ (Permutation values sorted) ” &&
  “ (increasing sorted) ” &&
  “ (UniqueKeys sorted keys) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= index) ” &&
  “ (index < un) ” &&
  “ (KeyAt keys (Znth i values (0 : Int)) index) ” &&
  “ (RightBuildState values i keys right_data) ” &&
  “ (left_data = ((@repeat_Z Int) ((0 : Int)) (un))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= i))) ”
  &&  (((right + (index * sizeof(INT64)))) # Int64 |-> ((Znth index right_data (0 : Int))))
  ** (int64Array.missing_i right index (0 : Int) un right_data)
  ** (int64Array.full input n values)
  ** (int64Array.full a n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)

noncomputable def solver_partial_solve_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (index : Int) ,
forall (PreH1 : (a ≠ (0 : Int))) (PreH2 : (vals ≠ (0 : Int))) (PreH3 : (left ≠ (0 : Int))) (PreH4 : (right ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (((@Zlength Int) (sorted)) = n)) (PreH15 : (((@Zlength Int) (keys)) = un)) (PreH16 : (((@Zlength Int) (tail)) = (n - un))) (PreH17 : (((@Zlength Int) (left_data)) = un)) (PreH18 : (((@Zlength Int) (right_data)) = un)) (PreH19 : (Permutation values sorted)) (PreH20 : (increasing sorted)) (PreH21 : (UniqueKeys sorted keys)) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH23 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH24 : ((0 : Int) <= index)) (PreH25 : (index < un)) (PreH26 : (KeyAt keys (Znth i values (0 : Int)) index)) (PreH27 : (RightBuildState values i keys right_data)) (PreH28 : (left_data = ((@repeat_Z Int) ((0 : Int)) (un)))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= i)))) ,
  (int64Array.full right un right_data)
  ** (int64Array.full input n values)
  ** (int64Array.full a n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)
|--
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (left ≠ (0 : Int)) ” &&
  “ (right ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (((@Zlength Int) (keys)) = un) ” &&
  “ (((@Zlength Int) (tail)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data)) = un) ” &&
  “ (((@Zlength Int) (right_data)) = un) ” &&
  “ (Permutation values sorted) ” &&
  “ (increasing sorted) ” &&
  “ (UniqueKeys sorted keys) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= index) ” &&
  “ (index < un) ” &&
  “ (KeyAt keys (Znth i values (0 : Int)) index) ” &&
  “ (RightBuildState values i keys right_data) ” &&
  “ (left_data = ((@repeat_Z Int) ((0 : Int)) (un))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= i))) ”
  &&  (((right + (index * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i right index (0 : Int) un right_data)
  ** (int64Array.full input n values)
  ** (int64Array.full a n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)

noncomputable def solver_partial_solve_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (left ≠ (0 : Int))) (PreH5 : (right ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (((@Zlength Int) (sorted)) = n)) (PreH14 : (((@Zlength Int) (keys)) = un)) (PreH15 : (((@Zlength Int) (tail)) = (n - un))) (PreH16 : (((@Zlength Int) (left_data)) = un)) (PreH17 : (((@Zlength Int) (right_data)) = un)) (PreH18 : (Permutation values sorted)) (PreH19 : (increasing sorted)) (PreH20 : (UniqueKeys sorted keys)) (PreH21 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (CountingState k values i keys left_data right_data ans)) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full input n values)
  ** (int64Array.full a n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)
  ** (int64Array.full right un right_data)
|--
  “ (i < n) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (left ≠ (0 : Int)) ” &&
  “ (right ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (((@Zlength Int) (keys)) = un) ” &&
  “ (((@Zlength Int) (tail)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data)) = un) ” &&
  “ (((@Zlength Int) (right_data)) = un) ” &&
  “ (Permutation values sorted) ” &&
  “ (increasing sorted) ” &&
  “ (UniqueKeys sorted keys) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= ((n * n) * n)) ” &&
  “ (CountingState k values i keys left_data right_data ans) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i)))) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64 |-> ((Znth i values (0 : Int))))
  ** (int64Array.missing_i a i (0 : Int) n values)
  ** (int64Array.full input n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)
  ** (int64Array.full right un right_data)

noncomputable def solver_partial_solve_wit_21_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (left ≠ (0 : Int))) (PreH5 : (right ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (((@Zlength Int) (sorted)) = n)) (PreH14 : (((@Zlength Int) (keys)) = un)) (PreH15 : (((@Zlength Int) (tail)) = (n - un))) (PreH16 : (((@Zlength Int) (left_data)) = un)) (PreH17 : (((@Zlength Int) (right_data)) = un)) (PreH18 : (Permutation values sorted)) (PreH19 : (increasing sorted)) (PreH20 : (UniqueKeys sorted keys)) (PreH21 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (CountingState k values i keys left_data right_data ans)) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full a n values)
  ** ((( &( "ix" ) )) # Int |->_)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)
  ** (int64Array.full right un right_data)
|--
  “ (increasing keys) ”
) ∨
(
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) ,
forall (PreH1 : (ans <= 9223372036854775807)) (PreH2 : (k <= 9223372036854775807)) (PreH3 : (ans >= (-9223372036854775808))) (PreH4 : (k >= (-9223372036854775808))) (PreH5 : (i <= INT_MAX)) (PreH6 : (un <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (i >= INT_MIN)) (PreH9 : (un >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i < n)) (PreH12 : (a ≠ (0 : Int))) (PreH13 : (vals ≠ (0 : Int))) (PreH14 : (left ≠ (0 : Int))) (PreH15 : (right ≠ (0 : Int))) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : (((@Zlength Int) (sorted)) = n)) (PreH24 : (((@Zlength Int) (keys)) = un)) (PreH25 : (((@Zlength Int) (tail)) = (n - un))) (PreH26 : (((@Zlength Int) (left_data)) = un)) (PreH27 : (((@Zlength Int) (right_data)) = un)) (PreH28 : (Permutation values sorted)) (PreH29 : (increasing sorted)) (PreH30 : (UniqueKeys sorted keys)) (PreH31 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH32 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH33 : ((0 : Int) <= i)) (PreH34 : (i <= n)) (PreH35 : ((0 : Int) <= ans)) (PreH36 : (ans <= ((n * n) * n))) (PreH37 : (CountingState k values i keys left_data right_data ans)) (PreH38 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH39 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full a n values)
  ** ((( &( "ix" ) )) # Int |->_)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)
  ** (int64Array.full right un right_data)
|--
  “ (increasing keys) ”
)

noncomputable def solver_partial_solve_wit_21_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) ,
forall (PreH1 : (ans <= 9223372036854775807)) (PreH2 : (k <= 9223372036854775807)) (PreH3 : (ans >= (-9223372036854775808))) (PreH4 : (k >= (-9223372036854775808))) (PreH5 : (i <= INT_MAX)) (PreH6 : (un <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (i >= INT_MIN)) (PreH9 : (un >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i < n)) (PreH12 : (a ≠ (0 : Int))) (PreH13 : (vals ≠ (0 : Int))) (PreH14 : (left ≠ (0 : Int))) (PreH15 : (right ≠ (0 : Int))) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : (((@Zlength Int) (sorted)) = n)) (PreH24 : (((@Zlength Int) (keys)) = un)) (PreH25 : (((@Zlength Int) (tail)) = (n - un))) (PreH26 : (((@Zlength Int) (left_data)) = un)) (PreH27 : (((@Zlength Int) (right_data)) = un)) (PreH28 : (Permutation values sorted)) (PreH29 : (increasing sorted)) (PreH30 : (UniqueKeys sorted keys)) (PreH31 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH32 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH33 : ((0 : Int) <= i)) (PreH34 : (i <= n)) (PreH35 : ((0 : Int) <= ans)) (PreH36 : (ans <= ((n * n) * n))) (PreH37 : (CountingState k values i keys left_data right_data ans)) (PreH38 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH39 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full a n values)
  ** ((( &( "ix" ) )) # Int |->_)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)
  ** (int64Array.full right un right_data)
|--
  “ (increasing keys) ”

noncomputable def solver_partial_solve_wit_21_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (left ≠ (0 : Int))) (PreH5 : (right ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (((@Zlength Int) (sorted)) = n)) (PreH14 : (((@Zlength Int) (keys)) = un)) (PreH15 : (((@Zlength Int) (tail)) = (n - un))) (PreH16 : (((@Zlength Int) (left_data)) = un)) (PreH17 : (((@Zlength Int) (right_data)) = un)) (PreH18 : (Permutation values sorted)) (PreH19 : (increasing sorted)) (PreH20 : (UniqueKeys sorted keys)) (PreH21 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (CountingState k values i keys left_data right_data ans)) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full a n values)
  ** (int64Array.full input n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)
  ** (int64Array.full right un right_data)
|--
  “ (un = ((@Zlength Int) (keys))) ” &&
  “ ((0 : Int) <= un) ” &&
  “ (un <= 200000) ” &&
  “ (increasing keys) ” &&
  “ (i < n) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (left ≠ (0 : Int)) ” &&
  “ (right ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (((@Zlength Int) (keys)) = un) ” &&
  “ (((@Zlength Int) (tail)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data)) = un) ” &&
  “ (((@Zlength Int) (right_data)) = un) ” &&
  “ (Permutation values sorted) ” &&
  “ (increasing sorted) ” &&
  “ (UniqueKeys sorted keys) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= ((n * n) * n)) ” &&
  “ (CountingState k values i keys left_data right_data ans) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i)))) ”
  &&  (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)
  ** (int64Array.full right un right_data)

noncomputable def solver_partial_solve_wit_21 [programVariables : CEnv] : Prop :=
  solver_partial_solve_wit_21_pure (programVariables := programVariables) -> solver_partial_solve_wit_21_aux (programVariables := programVariables)

noncomputable def solver_partial_solve_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) ,
forall (PreH1 : (a ≠ (0 : Int))) (PreH2 : (vals ≠ (0 : Int))) (PreH3 : (left ≠ (0 : Int))) (PreH4 : (right ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= ((n * n) * n))) (PreH16 : (((@Zlength Int) (sorted)) = n)) (PreH17 : (((@Zlength Int) (keys)) = un)) (PreH18 : (((@Zlength Int) (tail)) = (n - un))) (PreH19 : (((@Zlength Int) (left_data)) = un)) (PreH20 : (((@Zlength Int) (right_data)) = un)) (PreH21 : (Permutation values sorted)) (PreH22 : (increasing sorted)) (PreH23 : (UniqueKeys sorted keys)) (PreH24 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH26 : ((0 : Int) <= ix)) (PreH27 : (ix < un)) (PreH28 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH29 : (CountingState k values i keys left_data right_data ans)) (PreH30 : (1 <= (Znth ix right_data (0 : Int)))) (PreH31 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH32 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full input n values)
  ** (int64Array.full a n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)
  ** (int64Array.full right un right_data)
|--
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (left ≠ (0 : Int)) ” &&
  “ (right ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= ((n * n) * n)) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (((@Zlength Int) (keys)) = un) ” &&
  “ (((@Zlength Int) (tail)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data)) = un) ” &&
  “ (((@Zlength Int) (right_data)) = un) ” &&
  “ (Permutation values sorted) ” &&
  “ (increasing sorted) ” &&
  “ (UniqueKeys sorted keys) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= ix) ” &&
  “ (ix < un) ” &&
  “ (KeyAt keys (Znth i values (0 : Int)) ix) ” &&
  “ (CountingState k values i keys left_data right_data ans) ” &&
  “ (1 <= (Znth ix right_data (0 : Int))) ” &&
  “ ((Znth ix right_data (0 : Int)) <= (n - i)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i)))) ”
  &&  (((right + (ix * sizeof(INT64)))) # Int64 |-> ((Znth ix right_data (0 : Int))))
  ** (int64Array.missing_i right ix (0 : Int) un right_data)
  ** (int64Array.full input n values)
  ** (int64Array.full a n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)

noncomputable def solver_partial_solve_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) ,
forall (PreH1 : (a ≠ (0 : Int))) (PreH2 : (vals ≠ (0 : Int))) (PreH3 : (left ≠ (0 : Int))) (PreH4 : (right ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= ((n * n) * n))) (PreH16 : (((@Zlength Int) (sorted)) = n)) (PreH17 : (((@Zlength Int) (keys)) = un)) (PreH18 : (((@Zlength Int) (tail)) = (n - un))) (PreH19 : (((@Zlength Int) (left_data)) = un)) (PreH20 : (((@Zlength Int) (right_data)) = un)) (PreH21 : (Permutation values sorted)) (PreH22 : (increasing sorted)) (PreH23 : (UniqueKeys sorted keys)) (PreH24 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH26 : ((0 : Int) <= ix)) (PreH27 : (ix < un)) (PreH28 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH29 : (CountingState k values i keys left_data right_data ans)) (PreH30 : (1 <= (Znth ix right_data (0 : Int)))) (PreH31 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH32 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full right un right_data)
  ** (int64Array.full input n values)
  ** (int64Array.full a n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)
|--
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (left ≠ (0 : Int)) ” &&
  “ (right ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= ((n * n) * n)) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (((@Zlength Int) (keys)) = un) ” &&
  “ (((@Zlength Int) (tail)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data)) = un) ” &&
  “ (((@Zlength Int) (right_data)) = un) ” &&
  “ (Permutation values sorted) ” &&
  “ (increasing sorted) ” &&
  “ (UniqueKeys sorted keys) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= ix) ” &&
  “ (ix < un) ” &&
  “ (KeyAt keys (Znth i values (0 : Int)) ix) ” &&
  “ (CountingState k values i keys left_data right_data ans) ” &&
  “ (1 <= (Znth ix right_data (0 : Int))) ” &&
  “ ((Znth ix right_data (0 : Int)) <= (n - i)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i)))) ”
  &&  (((right + (ix * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i right ix (0 : Int) un right_data)
  ** (int64Array.full input n values)
  ** (int64Array.full a n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)

noncomputable def solver_partial_solve_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) ,
forall (PreH1 : (a ≠ (0 : Int))) (PreH2 : (vals ≠ (0 : Int))) (PreH3 : (left ≠ (0 : Int))) (PreH4 : (right ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= ((n * n) * n))) (PreH16 : (((@Zlength Int) (sorted)) = n)) (PreH17 : (((@Zlength Int) (keys)) = un)) (PreH18 : (((@Zlength Int) (tail)) = (n - un))) (PreH19 : (((@Zlength Int) (left_data)) = un)) (PreH20 : (((@Zlength Int) (right_data)) = un)) (PreH21 : (Permutation values sorted)) (PreH22 : (increasing sorted)) (PreH23 : (UniqueKeys sorted keys)) (PreH24 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH26 : ((0 : Int) <= ix)) (PreH27 : (ix < un)) (PreH28 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH29 : (CountingState k values i keys left_data right_data ans)) (PreH30 : (1 <= (Znth ix right_data (0 : Int)))) (PreH31 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH32 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.full input n values)
  ** (int64Array.full a n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)
|--
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (left ≠ (0 : Int)) ” &&
  “ (right ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= ((n * n) * n)) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (((@Zlength Int) (keys)) = un) ” &&
  “ (((@Zlength Int) (tail)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data)) = un) ” &&
  “ (((@Zlength Int) (right_data)) = un) ” &&
  “ (Permutation values sorted) ” &&
  “ (increasing sorted) ” &&
  “ (UniqueKeys sorted keys) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= ix) ” &&
  “ (ix < un) ” &&
  “ (KeyAt keys (Znth i values (0 : Int)) ix) ” &&
  “ (CountingState k values i keys left_data right_data ans) ” &&
  “ (1 <= (Znth ix right_data (0 : Int))) ” &&
  “ ((Znth ix right_data (0 : Int)) <= (n - i)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i)))) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64 |-> ((Znth i values (0 : Int))))
  ** (int64Array.missing_i a i (0 : Int) n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)

noncomputable def solver_partial_solve_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) ,
forall (PreH1 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (left ≠ (0 : Int))) (PreH5 : (right ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= ans)) (PreH16 : (ans <= ((n * n) * n))) (PreH17 : (((@Zlength Int) (sorted)) = n)) (PreH18 : (((@Zlength Int) (keys)) = un)) (PreH19 : (((@Zlength Int) (tail)) = (n - un))) (PreH20 : (((@Zlength Int) (left_data)) = un)) (PreH21 : (((@Zlength Int) (right_data)) = un)) (PreH22 : (Permutation values sorted)) (PreH23 : (increasing sorted)) (PreH24 : (UniqueKeys sorted keys)) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH27 : ((0 : Int) <= ix)) (PreH28 : (ix < un)) (PreH29 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH30 : (CountingState k values i keys left_data right_data ans)) (PreH31 : (1 <= (Znth ix right_data (0 : Int)))) (PreH32 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)
|--
  “ ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int)) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (left ≠ (0 : Int)) ” &&
  “ (right ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= ((n * n) * n)) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (((@Zlength Int) (keys)) = un) ” &&
  “ (((@Zlength Int) (tail)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data)) = un) ” &&
  “ (((@Zlength Int) (right_data)) = un) ” &&
  “ (Permutation values sorted) ” &&
  “ (increasing sorted) ” &&
  “ (UniqueKeys sorted keys) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= ix) ” &&
  “ (ix < un) ” &&
  “ (KeyAt keys (Znth i values (0 : Int)) ix) ” &&
  “ (CountingState k values i keys left_data right_data ans) ” &&
  “ (1 <= (Znth ix right_data (0 : Int))) ” &&
  “ ((Znth ix right_data (0 : Int)) <= (n - i)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i)))) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64 |-> ((Znth i values (0 : Int))))
  ** (int64Array.missing_i a i (0 : Int) n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)

noncomputable def solver_partial_solve_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) ,
forall (PreH1 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (left ≠ (0 : Int))) (PreH5 : (right ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= ans)) (PreH16 : (ans <= ((n * n) * n))) (PreH17 : (((@Zlength Int) (sorted)) = n)) (PreH18 : (((@Zlength Int) (keys)) = un)) (PreH19 : (((@Zlength Int) (tail)) = (n - un))) (PreH20 : (((@Zlength Int) (left_data)) = un)) (PreH21 : (((@Zlength Int) (right_data)) = un)) (PreH22 : (Permutation values sorted)) (PreH23 : (increasing sorted)) (PreH24 : (UniqueKeys sorted keys)) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH27 : ((0 : Int) <= ix)) (PreH28 : (ix < un)) (PreH29 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH30 : (CountingState k values i keys left_data right_data ans)) (PreH31 : (1 <= (Znth ix right_data (0 : Int)))) (PreH32 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)
|--
  “ ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int)) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (left ≠ (0 : Int)) ” &&
  “ (right ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= ((n * n) * n)) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (((@Zlength Int) (keys)) = un) ” &&
  “ (((@Zlength Int) (tail)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data)) = un) ” &&
  “ (((@Zlength Int) (right_data)) = un) ” &&
  “ (Permutation values sorted) ” &&
  “ (increasing sorted) ” &&
  “ (UniqueKeys sorted keys) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= ix) ” &&
  “ (ix < un) ” &&
  “ (KeyAt keys (Znth i values (0 : Int)) ix) ” &&
  “ (CountingState k values i keys left_data right_data ans) ” &&
  “ (1 <= (Znth ix right_data (0 : Int))) ” &&
  “ ((Znth ix right_data (0 : Int)) <= (n - i)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i)))) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64 |-> ((Znth i values (0 : Int))))
  ** (int64Array.missing_i a i (0 : Int) n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)

noncomputable def solver_partial_solve_wit_27_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) ,
forall (PreH1 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (left ≠ (0 : Int))) (PreH5 : (right ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= ans)) (PreH16 : (ans <= ((n * n) * n))) (PreH17 : (((@Zlength Int) (sorted)) = n)) (PreH18 : (((@Zlength Int) (keys)) = un)) (PreH19 : (((@Zlength Int) (tail)) = (n - un))) (PreH20 : (((@Zlength Int) (left_data)) = un)) (PreH21 : (((@Zlength Int) (right_data)) = un)) (PreH22 : (Permutation values sorted)) (PreH23 : (increasing sorted)) (PreH24 : (UniqueKeys sorted keys)) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH27 : ((0 : Int) <= ix)) (PreH28 : (ix < un)) (PreH29 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH30 : (CountingState k values i keys left_data right_data ans)) (PreH31 : (1 <= (Znth ix right_data (0 : Int)))) (PreH32 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  ((( &( "li" ) )) # Int |->_)
  ** (int64Array.full a n values)
  ** ((( &( "hi" ) )) # Int64 |-> (((Znth i values (0 : Int)) * k)))
  ** ((( &( "lo" ) )) # Int64 |-> ((Z.quot (Znth i values (0 : Int)) k)))
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
  ** ((( &( "ix" ) )) # Int |-> (ix))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)
|--
  “ (increasing keys) ”
) ∨
(
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) ,
forall (PreH1 : (ans <= 9223372036854775807)) (PreH2 : (k <= 9223372036854775807)) (PreH3 : ((Z.quot (Znth i values (0 : Int)) k) <= 9223372036854775807)) (PreH4 : (((Znth i values (0 : Int)) * k) <= 9223372036854775807)) (PreH5 : (ans >= (-9223372036854775808))) (PreH6 : (k >= (-9223372036854775808))) (PreH7 : ((Z.quot (Znth i values (0 : Int)) k) >= (-9223372036854775808))) (PreH8 : (((Znth i values (0 : Int)) * k) >= (-9223372036854775808))) (PreH9 : (ix <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (un <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (ix >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (un >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH18 : (a ≠ (0 : Int))) (PreH19 : (vals ≠ (0 : Int))) (PreH20 : (left ≠ (0 : Int))) (PreH21 : (right ≠ (0 : Int))) (PreH22 : (n = ((@Zlength Int) (values)))) (PreH23 : (1 <= k)) (PreH24 : (k <= 200000)) (PreH25 : (1 <= n)) (PreH26 : (n <= 200000)) (PreH27 : (1 <= un)) (PreH28 : (un <= n)) (PreH29 : ((0 : Int) <= i)) (PreH30 : (i < n)) (PreH31 : ((0 : Int) <= ans)) (PreH32 : (ans <= ((n * n) * n))) (PreH33 : (((@Zlength Int) (sorted)) = n)) (PreH34 : (((@Zlength Int) (keys)) = un)) (PreH35 : (((@Zlength Int) (tail)) = (n - un))) (PreH36 : (((@Zlength Int) (left_data)) = un)) (PreH37 : (((@Zlength Int) (right_data)) = un)) (PreH38 : (Permutation values sorted)) (PreH39 : (increasing sorted)) (PreH40 : (UniqueKeys sorted keys)) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH42 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH43 : ((0 : Int) <= ix)) (PreH44 : (ix < un)) (PreH45 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH46 : (CountingState k values i keys left_data right_data ans)) (PreH47 : (1 <= (Znth ix right_data (0 : Int)))) (PreH48 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH49 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH50 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  ((( &( "li" ) )) # Int |->_)
  ** (int64Array.full a n values)
  ** ((( &( "hi" ) )) # Int64 |-> (((Znth i values (0 : Int)) * k)))
  ** ((( &( "lo" ) )) # Int64 |-> ((Z.quot (Znth i values (0 : Int)) k)))
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
  ** ((( &( "ix" ) )) # Int |-> (ix))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)
|--
  “ (increasing keys) ”
)

noncomputable def solver_partial_solve_wit_27_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) ,
forall (PreH1 : (ans <= 9223372036854775807)) (PreH2 : (k <= 9223372036854775807)) (PreH3 : ((Z.quot (Znth i values (0 : Int)) k) <= 9223372036854775807)) (PreH4 : (((Znth i values (0 : Int)) * k) <= 9223372036854775807)) (PreH5 : (ans >= (-9223372036854775808))) (PreH6 : (k >= (-9223372036854775808))) (PreH7 : ((Z.quot (Znth i values (0 : Int)) k) >= (-9223372036854775808))) (PreH8 : (((Znth i values (0 : Int)) * k) >= (-9223372036854775808))) (PreH9 : (ix <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (un <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (ix >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (un >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH18 : (a ≠ (0 : Int))) (PreH19 : (vals ≠ (0 : Int))) (PreH20 : (left ≠ (0 : Int))) (PreH21 : (right ≠ (0 : Int))) (PreH22 : (n = ((@Zlength Int) (values)))) (PreH23 : (1 <= k)) (PreH24 : (k <= 200000)) (PreH25 : (1 <= n)) (PreH26 : (n <= 200000)) (PreH27 : (1 <= un)) (PreH28 : (un <= n)) (PreH29 : ((0 : Int) <= i)) (PreH30 : (i < n)) (PreH31 : ((0 : Int) <= ans)) (PreH32 : (ans <= ((n * n) * n))) (PreH33 : (((@Zlength Int) (sorted)) = n)) (PreH34 : (((@Zlength Int) (keys)) = un)) (PreH35 : (((@Zlength Int) (tail)) = (n - un))) (PreH36 : (((@Zlength Int) (left_data)) = un)) (PreH37 : (((@Zlength Int) (right_data)) = un)) (PreH38 : (Permutation values sorted)) (PreH39 : (increasing sorted)) (PreH40 : (UniqueKeys sorted keys)) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH42 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH43 : ((0 : Int) <= ix)) (PreH44 : (ix < un)) (PreH45 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH46 : (CountingState k values i keys left_data right_data ans)) (PreH47 : (1 <= (Znth ix right_data (0 : Int)))) (PreH48 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH49 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH50 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  ((( &( "li" ) )) # Int |->_)
  ** (int64Array.full a n values)
  ** ((( &( "hi" ) )) # Int64 |-> (((Znth i values (0 : Int)) * k)))
  ** ((( &( "lo" ) )) # Int64 |-> ((Z.quot (Znth i values (0 : Int)) k)))
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
  ** ((( &( "ix" ) )) # Int |-> (ix))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)
|--
  “ (increasing keys) ”

noncomputable def solver_partial_solve_wit_27_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) ,
forall (PreH1 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (left ≠ (0 : Int))) (PreH5 : (right ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= ans)) (PreH16 : (ans <= ((n * n) * n))) (PreH17 : (((@Zlength Int) (sorted)) = n)) (PreH18 : (((@Zlength Int) (keys)) = un)) (PreH19 : (((@Zlength Int) (tail)) = (n - un))) (PreH20 : (((@Zlength Int) (left_data)) = un)) (PreH21 : (((@Zlength Int) (right_data)) = un)) (PreH22 : (Permutation values sorted)) (PreH23 : (increasing sorted)) (PreH24 : (UniqueKeys sorted keys)) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH27 : ((0 : Int) <= ix)) (PreH28 : (ix < un)) (PreH29 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH30 : (CountingState k values i keys left_data right_data ans)) (PreH31 : (1 <= (Znth ix right_data (0 : Int)))) (PreH32 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)
|--
  “ (un = ((@Zlength Int) (keys))) ” &&
  “ ((0 : Int) <= un) ” &&
  “ (un <= 200000) ” &&
  “ (increasing keys) ” &&
  “ ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int)) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (left ≠ (0 : Int)) ” &&
  “ (right ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= ((n * n) * n)) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (((@Zlength Int) (keys)) = un) ” &&
  “ (((@Zlength Int) (tail)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data)) = un) ” &&
  “ (((@Zlength Int) (right_data)) = un) ” &&
  “ (Permutation values sorted) ” &&
  “ (increasing sorted) ” &&
  “ (UniqueKeys sorted keys) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= ix) ” &&
  “ (ix < un) ” &&
  “ (KeyAt keys (Znth i values (0 : Int)) ix) ” &&
  “ (CountingState k values i keys left_data right_data ans) ” &&
  “ (1 <= (Znth ix right_data (0 : Int))) ” &&
  “ ((Znth ix right_data (0 : Int)) <= (n - i)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i)))) ”
  &&  (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)

noncomputable def solver_partial_solve_wit_27 [programVariables : CEnv] : Prop :=
  solver_partial_solve_wit_27_pure (programVariables := programVariables) -> solver_partial_solve_wit_27_aux (programVariables := programVariables)

noncomputable def solver_partial_solve_wit_28_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= un)) (PreH3 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH4 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH5 : (a ≠ (0 : Int))) (PreH6 : (vals ≠ (0 : Int))) (PreH7 : (left ≠ (0 : Int))) (PreH8 : (right ≠ (0 : Int))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (1 <= k)) (PreH11 : (k <= 200000)) (PreH12 : (1 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (1 <= un)) (PreH15 : (un <= n)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= ((n * n) * n))) (PreH20 : (((@Zlength Int) (sorted)) = n)) (PreH21 : (((@Zlength Int) (keys)) = un)) (PreH22 : (((@Zlength Int) (tail)) = (n - un))) (PreH23 : (((@Zlength Int) (left_data)) = un)) (PreH24 : (((@Zlength Int) (right_data)) = un)) (PreH25 : (Permutation values sorted)) (PreH26 : (increasing sorted)) (PreH27 : (UniqueKeys sorted keys)) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH30 : ((0 : Int) <= ix)) (PreH31 : (ix < un)) (PreH32 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH33 : (CountingState k values i keys left_data right_data ans)) (PreH34 : (1 <= (Znth ix right_data (0 : Int)))) (PreH35 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH37 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  ((( &( "ri" ) )) # Int |->_)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** ((( &( "li" ) )) # Int |-> (retval))
  ** (int64Array.full a n values)
  ** ((( &( "hi" ) )) # Int64 |-> (((Znth i values (0 : Int)) * k)))
  ** ((( &( "lo" ) )) # Int64 |-> ((Z.quot (Znth i values (0 : Int)) k)))
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
  ** ((( &( "ix" ) )) # Int |-> (ix))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)
|--
  “ (increasing keys) ”
) ∨
(
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) ,
forall (PreH1 : (ans <= 9223372036854775807)) (PreH2 : (k <= 9223372036854775807)) (PreH3 : ((Z.quot (Znth i values (0 : Int)) k) <= 9223372036854775807)) (PreH4 : (((Znth i values (0 : Int)) * k) <= 9223372036854775807)) (PreH5 : (ans >= (-9223372036854775808))) (PreH6 : (k >= (-9223372036854775808))) (PreH7 : ((Z.quot (Znth i values (0 : Int)) k) >= (-9223372036854775808))) (PreH8 : (((Znth i values (0 : Int)) * k) >= (-9223372036854775808))) (PreH9 : (ix <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (un <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (retval <= INT_MAX)) (PreH14 : (ix >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (un >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : (retval >= INT_MIN)) (PreH19 : ((0 : Int) <= retval)) (PreH20 : (retval <= un)) (PreH21 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH22 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH23 : (a ≠ (0 : Int))) (PreH24 : (vals ≠ (0 : Int))) (PreH25 : (left ≠ (0 : Int))) (PreH26 : (right ≠ (0 : Int))) (PreH27 : (n = ((@Zlength Int) (values)))) (PreH28 : (1 <= k)) (PreH29 : (k <= 200000)) (PreH30 : (1 <= n)) (PreH31 : (n <= 200000)) (PreH32 : (1 <= un)) (PreH33 : (un <= n)) (PreH34 : ((0 : Int) <= i)) (PreH35 : (i < n)) (PreH36 : ((0 : Int) <= ans)) (PreH37 : (ans <= ((n * n) * n))) (PreH38 : (((@Zlength Int) (sorted)) = n)) (PreH39 : (((@Zlength Int) (keys)) = un)) (PreH40 : (((@Zlength Int) (tail)) = (n - un))) (PreH41 : (((@Zlength Int) (left_data)) = un)) (PreH42 : (((@Zlength Int) (right_data)) = un)) (PreH43 : (Permutation values sorted)) (PreH44 : (increasing sorted)) (PreH45 : (UniqueKeys sorted keys)) (PreH46 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH47 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH48 : ((0 : Int) <= ix)) (PreH49 : (ix < un)) (PreH50 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH51 : (CountingState k values i keys left_data right_data ans)) (PreH52 : (1 <= (Znth ix right_data (0 : Int)))) (PreH53 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH54 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH55 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  ((( &( "ri" ) )) # Int |->_)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** ((( &( "li" ) )) # Int |-> (retval))
  ** (int64Array.full a n values)
  ** ((( &( "hi" ) )) # Int64 |-> (((Znth i values (0 : Int)) * k)))
  ** ((( &( "lo" ) )) # Int64 |-> ((Z.quot (Znth i values (0 : Int)) k)))
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
  ** ((( &( "ix" ) )) # Int |-> (ix))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)
|--
  “ (increasing keys) ”
)

noncomputable def solver_partial_solve_wit_28_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) ,
forall (PreH1 : (ans <= 9223372036854775807)) (PreH2 : (k <= 9223372036854775807)) (PreH3 : ((Z.quot (Znth i values (0 : Int)) k) <= 9223372036854775807)) (PreH4 : (((Znth i values (0 : Int)) * k) <= 9223372036854775807)) (PreH5 : (ans >= (-9223372036854775808))) (PreH6 : (k >= (-9223372036854775808))) (PreH7 : ((Z.quot (Znth i values (0 : Int)) k) >= (-9223372036854775808))) (PreH8 : (((Znth i values (0 : Int)) * k) >= (-9223372036854775808))) (PreH9 : (ix <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (un <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (retval <= INT_MAX)) (PreH14 : (ix >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (un >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : (retval >= INT_MIN)) (PreH19 : ((0 : Int) <= retval)) (PreH20 : (retval <= un)) (PreH21 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH22 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH23 : (a ≠ (0 : Int))) (PreH24 : (vals ≠ (0 : Int))) (PreH25 : (left ≠ (0 : Int))) (PreH26 : (right ≠ (0 : Int))) (PreH27 : (n = ((@Zlength Int) (values)))) (PreH28 : (1 <= k)) (PreH29 : (k <= 200000)) (PreH30 : (1 <= n)) (PreH31 : (n <= 200000)) (PreH32 : (1 <= un)) (PreH33 : (un <= n)) (PreH34 : ((0 : Int) <= i)) (PreH35 : (i < n)) (PreH36 : ((0 : Int) <= ans)) (PreH37 : (ans <= ((n * n) * n))) (PreH38 : (((@Zlength Int) (sorted)) = n)) (PreH39 : (((@Zlength Int) (keys)) = un)) (PreH40 : (((@Zlength Int) (tail)) = (n - un))) (PreH41 : (((@Zlength Int) (left_data)) = un)) (PreH42 : (((@Zlength Int) (right_data)) = un)) (PreH43 : (Permutation values sorted)) (PreH44 : (increasing sorted)) (PreH45 : (UniqueKeys sorted keys)) (PreH46 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH47 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH48 : ((0 : Int) <= ix)) (PreH49 : (ix < un)) (PreH50 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH51 : (CountingState k values i keys left_data right_data ans)) (PreH52 : (1 <= (Znth ix right_data (0 : Int)))) (PreH53 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH54 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH55 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  ((( &( "ri" ) )) # Int |->_)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** ((( &( "li" ) )) # Int |-> (retval))
  ** (int64Array.full a n values)
  ** ((( &( "hi" ) )) # Int64 |-> (((Znth i values (0 : Int)) * k)))
  ** ((( &( "lo" ) )) # Int64 |-> ((Z.quot (Znth i values (0 : Int)) k)))
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
  ** ((( &( "ix" ) )) # Int |-> (ix))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)
|--
  “ (increasing keys) ”

noncomputable def solver_partial_solve_wit_28_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= un)) (PreH3 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH4 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH5 : (a ≠ (0 : Int))) (PreH6 : (vals ≠ (0 : Int))) (PreH7 : (left ≠ (0 : Int))) (PreH8 : (right ≠ (0 : Int))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (1 <= k)) (PreH11 : (k <= 200000)) (PreH12 : (1 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (1 <= un)) (PreH15 : (un <= n)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= ((n * n) * n))) (PreH20 : (((@Zlength Int) (sorted)) = n)) (PreH21 : (((@Zlength Int) (keys)) = un)) (PreH22 : (((@Zlength Int) (tail)) = (n - un))) (PreH23 : (((@Zlength Int) (left_data)) = un)) (PreH24 : (((@Zlength Int) (right_data)) = un)) (PreH25 : (Permutation values sorted)) (PreH26 : (increasing sorted)) (PreH27 : (UniqueKeys sorted keys)) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH30 : ((0 : Int) <= ix)) (PreH31 : (ix < un)) (PreH32 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH33 : (CountingState k values i keys left_data right_data ans)) (PreH34 : (1 <= (Znth ix right_data (0 : Int)))) (PreH35 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH37 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)
|--
  “ (un = ((@Zlength Int) (keys))) ” &&
  “ ((0 : Int) <= un) ” &&
  “ (un <= 200000) ” &&
  “ (increasing keys) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval <= un) ” &&
  “ (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval) ” &&
  “ ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int)) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (left ≠ (0 : Int)) ” &&
  “ (right ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= ((n * n) * n)) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (((@Zlength Int) (keys)) = un) ” &&
  “ (((@Zlength Int) (tail)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data)) = un) ” &&
  “ (((@Zlength Int) (right_data)) = un) ” &&
  “ (Permutation values sorted) ” &&
  “ (increasing sorted) ” &&
  “ (UniqueKeys sorted keys) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= ix) ” &&
  “ (ix < un) ” &&
  “ (KeyAt keys (Znth i values (0 : Int)) ix) ” &&
  “ (CountingState k values i keys left_data right_data ans) ” &&
  “ (1 <= (Znth ix right_data (0 : Int))) ” &&
  “ ((Znth ix right_data (0 : Int)) <= (n - i)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i)))) ”
  &&  (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)

noncomputable def solver_partial_solve_wit_28 [programVariables : CEnv] : Prop :=
  solver_partial_solve_wit_28_pure (programVariables := programVariables) -> solver_partial_solve_wit_28_aux (programVariables := programVariables)

noncomputable def solver_partial_solve_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval < un)) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 <= un)) (PreH4 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH5 : ((0 : Int) <= retval)) (PreH6 : (retval <= un)) (PreH7 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH8 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH9 : (a ≠ (0 : Int))) (PreH10 : (vals ≠ (0 : Int))) (PreH11 : (left ≠ (0 : Int))) (PreH12 : (right ≠ (0 : Int))) (PreH13 : (n = ((@Zlength Int) (values)))) (PreH14 : (1 <= k)) (PreH15 : (k <= 200000)) (PreH16 : (1 <= n)) (PreH17 : (n <= 200000)) (PreH18 : (1 <= un)) (PreH19 : (un <= n)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < n)) (PreH22 : ((0 : Int) <= ans)) (PreH23 : (ans <= ((n * n) * n))) (PreH24 : (((@Zlength Int) (sorted)) = n)) (PreH25 : (((@Zlength Int) (keys)) = un)) (PreH26 : (((@Zlength Int) (tail)) = (n - un))) (PreH27 : (((@Zlength Int) (left_data)) = un)) (PreH28 : (((@Zlength Int) (right_data)) = un)) (PreH29 : (Permutation values sorted)) (PreH30 : (increasing sorted)) (PreH31 : (UniqueKeys sorted keys)) (PreH32 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH34 : ((0 : Int) <= ix)) (PreH35 : (ix < un)) (PreH36 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH37 : (CountingState k values i keys left_data right_data ans)) (PreH38 : (1 <= (Znth ix right_data (0 : Int)))) (PreH39 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH40 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)
|--
  “ (retval < un) ” &&
  “ ((0 : Int) <= retval_2) ” &&
  “ (retval_2 <= un) ” &&
  “ (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval <= un) ” &&
  “ (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval) ” &&
  “ ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int)) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (left ≠ (0 : Int)) ” &&
  “ (right ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= ((n * n) * n)) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (((@Zlength Int) (keys)) = un) ” &&
  “ (((@Zlength Int) (tail)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data)) = un) ” &&
  “ (((@Zlength Int) (right_data)) = un) ” &&
  “ (Permutation values sorted) ” &&
  “ (increasing sorted) ” &&
  “ (UniqueKeys sorted keys) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= ix) ” &&
  “ (ix < un) ” &&
  “ (KeyAt keys (Znth i values (0 : Int)) ix) ” &&
  “ (CountingState k values i keys left_data right_data ans) ” &&
  “ (1 <= (Znth ix right_data (0 : Int))) ” &&
  “ ((Znth ix right_data (0 : Int)) <= (n - i)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i)))) ”
  &&  (((vals + (retval * sizeof(INT64)))) # Int64 |-> ((Znth (retval - (0 : Int)) keys (0 : Int))))
  ** (int64Array.missing_i vals retval (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)

noncomputable def solver_partial_solve_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 < un)) (PreH2 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH3 : (retval < un)) (PreH4 : ((0 : Int) <= retval_2)) (PreH5 : (retval_2 <= un)) (PreH6 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH7 : ((0 : Int) <= retval)) (PreH8 : (retval <= un)) (PreH9 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH10 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH11 : (a ≠ (0 : Int))) (PreH12 : (vals ≠ (0 : Int))) (PreH13 : (left ≠ (0 : Int))) (PreH14 : (right ≠ (0 : Int))) (PreH15 : (n = ((@Zlength Int) (values)))) (PreH16 : (1 <= k)) (PreH17 : (k <= 200000)) (PreH18 : (1 <= n)) (PreH19 : (n <= 200000)) (PreH20 : (1 <= un)) (PreH21 : (un <= n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i < n)) (PreH24 : ((0 : Int) <= ans)) (PreH25 : (ans <= ((n * n) * n))) (PreH26 : (((@Zlength Int) (sorted)) = n)) (PreH27 : (((@Zlength Int) (keys)) = un)) (PreH28 : (((@Zlength Int) (tail)) = (n - un))) (PreH29 : (((@Zlength Int) (left_data)) = un)) (PreH30 : (((@Zlength Int) (right_data)) = un)) (PreH31 : (Permutation values sorted)) (PreH32 : (increasing sorted)) (PreH33 : (UniqueKeys sorted keys)) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH36 : ((0 : Int) <= ix)) (PreH37 : (ix < un)) (PreH38 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH39 : (CountingState k values i keys left_data right_data ans)) (PreH40 : (1 <= (Znth ix right_data (0 : Int)))) (PreH41 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH42 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)
|--
  “ (retval_2 < un) ” &&
  “ ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k)) ” &&
  “ (retval < un) ” &&
  “ ((0 : Int) <= retval_2) ” &&
  “ (retval_2 <= un) ” &&
  “ (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval <= un) ” &&
  “ (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval) ” &&
  “ ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int)) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (left ≠ (0 : Int)) ” &&
  “ (right ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= ((n * n) * n)) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (((@Zlength Int) (keys)) = un) ” &&
  “ (((@Zlength Int) (tail)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data)) = un) ” &&
  “ (((@Zlength Int) (right_data)) = un) ” &&
  “ (Permutation values sorted) ” &&
  “ (increasing sorted) ” &&
  “ (UniqueKeys sorted keys) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= ix) ” &&
  “ (ix < un) ” &&
  “ (KeyAt keys (Znth i values (0 : Int)) ix) ” &&
  “ (CountingState k values i keys left_data right_data ans) ” &&
  “ (1 <= (Znth ix right_data (0 : Int))) ” &&
  “ ((Znth ix right_data (0 : Int)) <= (n - i)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i)))) ”
  &&  (((vals + (retval_2 * sizeof(INT64)))) # Int64 |-> ((Znth (retval_2 - (0 : Int)) keys (0 : Int))))
  ** (int64Array.missing_i vals retval_2 (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)

noncomputable def solver_partial_solve_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) = ((Znth i values (0 : Int)) * k))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH4 : (retval < un)) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH11 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH12 : (a ≠ (0 : Int))) (PreH13 : (vals ≠ (0 : Int))) (PreH14 : (left ≠ (0 : Int))) (PreH15 : (right ≠ (0 : Int))) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (((@Zlength Int) (sorted)) = n)) (PreH28 : (((@Zlength Int) (keys)) = un)) (PreH29 : (((@Zlength Int) (tail)) = (n - un))) (PreH30 : (((@Zlength Int) (left_data)) = un)) (PreH31 : (((@Zlength Int) (right_data)) = un)) (PreH32 : (Permutation values sorted)) (PreH33 : (increasing sorted)) (PreH34 : (UniqueKeys sorted keys)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH37 : ((0 : Int) <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH40 : (CountingState k values i keys left_data right_data ans)) (PreH41 : (1 <= (Znth ix right_data (0 : Int)))) (PreH42 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)
|--
  “ ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) = ((Znth i values (0 : Int)) * k)) ” &&
  “ (retval_2 < un) ” &&
  “ ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k)) ” &&
  “ (retval < un) ” &&
  “ ((0 : Int) <= retval_2) ” &&
  “ (retval_2 <= un) ” &&
  “ (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval <= un) ” &&
  “ (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval) ” &&
  “ ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int)) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (left ≠ (0 : Int)) ” &&
  “ (right ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= ((n * n) * n)) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (((@Zlength Int) (keys)) = un) ” &&
  “ (((@Zlength Int) (tail)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data)) = un) ” &&
  “ (((@Zlength Int) (right_data)) = un) ” &&
  “ (Permutation values sorted) ” &&
  “ (increasing sorted) ” &&
  “ (UniqueKeys sorted keys) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= ix) ” &&
  “ (ix < un) ” &&
  “ (KeyAt keys (Znth i values (0 : Int)) ix) ” &&
  “ (CountingState k values i keys left_data right_data ans) ” &&
  “ (1 <= (Znth ix right_data (0 : Int))) ” &&
  “ ((Znth ix right_data (0 : Int)) <= (n - i)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i)))) ”
  &&  (((left + (retval * sizeof(INT64)))) # Int64 |-> ((Znth retval left_data (0 : Int))))
  ** (int64Array.missing_i left retval (0 : Int) un left_data)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)

noncomputable def solver_partial_solve_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) = ((Znth i values (0 : Int)) * k))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH4 : (retval < un)) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH11 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH12 : (a ≠ (0 : Int))) (PreH13 : (vals ≠ (0 : Int))) (PreH14 : (left ≠ (0 : Int))) (PreH15 : (right ≠ (0 : Int))) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (((@Zlength Int) (sorted)) = n)) (PreH28 : (((@Zlength Int) (keys)) = un)) (PreH29 : (((@Zlength Int) (tail)) = (n - un))) (PreH30 : (((@Zlength Int) (left_data)) = un)) (PreH31 : (((@Zlength Int) (right_data)) = un)) (PreH32 : (Permutation values sorted)) (PreH33 : (increasing sorted)) (PreH34 : (UniqueKeys sorted keys)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH37 : ((0 : Int) <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH40 : (CountingState k values i keys left_data right_data ans)) (PreH41 : (1 <= (Znth ix right_data (0 : Int)))) (PreH42 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full left un left_data)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
|--
  “ ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) = ((Znth i values (0 : Int)) * k)) ” &&
  “ (retval_2 < un) ” &&
  “ ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k)) ” &&
  “ (retval < un) ” &&
  “ ((0 : Int) <= retval_2) ” &&
  “ (retval_2 <= un) ” &&
  “ (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval <= un) ” &&
  “ (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval) ” &&
  “ ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int)) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (left ≠ (0 : Int)) ” &&
  “ (right ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= ((n * n) * n)) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (((@Zlength Int) (keys)) = un) ” &&
  “ (((@Zlength Int) (tail)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data)) = un) ” &&
  “ (((@Zlength Int) (right_data)) = un) ” &&
  “ (Permutation values sorted) ” &&
  “ (increasing sorted) ” &&
  “ (UniqueKeys sorted keys) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= ix) ” &&
  “ (ix < un) ” &&
  “ (KeyAt keys (Znth i values (0 : Int)) ix) ” &&
  “ (CountingState k values i keys left_data right_data ans) ” &&
  “ (1 <= (Znth ix right_data (0 : Int))) ” &&
  “ ((Znth ix right_data (0 : Int)) <= (n - i)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i)))) ”
  &&  (((right + (retval_2 * sizeof(INT64)))) # Int64 |-> ((Znth retval_2 ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int))))
  ** (int64Array.missing_i right retval_2 (0 : Int) un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.full left un left_data)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)

noncomputable def solver_partial_solve_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) = ((Znth i values (0 : Int)) * k))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH4 : (retval < un)) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH11 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH12 : (a ≠ (0 : Int))) (PreH13 : (vals ≠ (0 : Int))) (PreH14 : (left ≠ (0 : Int))) (PreH15 : (right ≠ (0 : Int))) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (((@Zlength Int) (sorted)) = n)) (PreH28 : (((@Zlength Int) (keys)) = un)) (PreH29 : (((@Zlength Int) (tail)) = (n - un))) (PreH30 : (((@Zlength Int) (left_data)) = un)) (PreH31 : (((@Zlength Int) (right_data)) = un)) (PreH32 : (Permutation values sorted)) (PreH33 : (increasing sorted)) (PreH34 : (UniqueKeys sorted keys)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH37 : ((0 : Int) <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH40 : (CountingState k values i keys left_data right_data ans)) (PreH41 : (1 <= (Znth ix right_data (0 : Int)))) (PreH42 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.full left un left_data)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
|--
  “ ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) = ((Znth i values (0 : Int)) * k)) ” &&
  “ (retval_2 < un) ” &&
  “ ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k)) ” &&
  “ (retval < un) ” &&
  “ ((0 : Int) <= retval_2) ” &&
  “ (retval_2 <= un) ” &&
  “ (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval <= un) ” &&
  “ (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval) ” &&
  “ ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int)) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (left ≠ (0 : Int)) ” &&
  “ (right ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= ((n * n) * n)) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (((@Zlength Int) (keys)) = un) ” &&
  “ (((@Zlength Int) (tail)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data)) = un) ” &&
  “ (((@Zlength Int) (right_data)) = un) ” &&
  “ (Permutation values sorted) ” &&
  “ (increasing sorted) ” &&
  “ (UniqueKeys sorted keys) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= ix) ” &&
  “ (ix < un) ” &&
  “ (KeyAt keys (Znth i values (0 : Int)) ix) ” &&
  “ (CountingState k values i keys left_data right_data ans) ” &&
  “ (1 <= (Znth ix right_data (0 : Int))) ” &&
  “ ((Znth ix right_data (0 : Int)) <= (n - i)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i)))) ”
  &&  (((left + (ix * sizeof(INT64)))) # Int64 |-> ((Znth ix left_data (0 : Int))))
  ** (int64Array.missing_i left ix (0 : Int) un left_data)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)

noncomputable def solver_partial_solve_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) = ((Znth i values (0 : Int)) * k))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH4 : (retval < un)) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH11 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH12 : (a ≠ (0 : Int))) (PreH13 : (vals ≠ (0 : Int))) (PreH14 : (left ≠ (0 : Int))) (PreH15 : (right ≠ (0 : Int))) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (((@Zlength Int) (sorted)) = n)) (PreH28 : (((@Zlength Int) (keys)) = un)) (PreH29 : (((@Zlength Int) (tail)) = (n - un))) (PreH30 : (((@Zlength Int) (left_data)) = un)) (PreH31 : (((@Zlength Int) (right_data)) = un)) (PreH32 : (Permutation values sorted)) (PreH33 : (increasing sorted)) (PreH34 : (UniqueKeys sorted keys)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH37 : ((0 : Int) <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH40 : (CountingState k values i keys left_data right_data ans)) (PreH41 : (1 <= (Znth ix right_data (0 : Int)))) (PreH42 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full left un left_data)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
|--
  “ ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) = ((Znth i values (0 : Int)) * k)) ” &&
  “ (retval_2 < un) ” &&
  “ ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k)) ” &&
  “ (retval < un) ” &&
  “ ((0 : Int) <= retval_2) ” &&
  “ (retval_2 <= un) ” &&
  “ (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval <= un) ” &&
  “ (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval) ” &&
  “ ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int)) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (left ≠ (0 : Int)) ” &&
  “ (right ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= ((n * n) * n)) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (((@Zlength Int) (keys)) = un) ” &&
  “ (((@Zlength Int) (tail)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data)) = un) ” &&
  “ (((@Zlength Int) (right_data)) = un) ” &&
  “ (Permutation values sorted) ” &&
  “ (increasing sorted) ” &&
  “ (UniqueKeys sorted keys) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= ix) ” &&
  “ (ix < un) ” &&
  “ (KeyAt keys (Znth i values (0 : Int)) ix) ” &&
  “ (CountingState k values i keys left_data right_data ans) ” &&
  “ (1 <= (Znth ix right_data (0 : Int))) ” &&
  “ ((Znth ix right_data (0 : Int)) <= (n - i)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i)))) ”
  &&  (((left + (ix * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i left ix (0 : Int) un left_data)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)

noncomputable def solver_partial_solve_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 >= un)) (PreH2 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH3 : (retval < un)) (PreH4 : ((0 : Int) <= retval_2)) (PreH5 : (retval_2 <= un)) (PreH6 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH7 : ((0 : Int) <= retval)) (PreH8 : (retval <= un)) (PreH9 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH10 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH11 : (a ≠ (0 : Int))) (PreH12 : (vals ≠ (0 : Int))) (PreH13 : (left ≠ (0 : Int))) (PreH14 : (right ≠ (0 : Int))) (PreH15 : (n = ((@Zlength Int) (values)))) (PreH16 : (1 <= k)) (PreH17 : (k <= 200000)) (PreH18 : (1 <= n)) (PreH19 : (n <= 200000)) (PreH20 : (1 <= un)) (PreH21 : (un <= n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i < n)) (PreH24 : ((0 : Int) <= ans)) (PreH25 : (ans <= ((n * n) * n))) (PreH26 : (((@Zlength Int) (sorted)) = n)) (PreH27 : (((@Zlength Int) (keys)) = un)) (PreH28 : (((@Zlength Int) (tail)) = (n - un))) (PreH29 : (((@Zlength Int) (left_data)) = un)) (PreH30 : (((@Zlength Int) (right_data)) = un)) (PreH31 : (Permutation values sorted)) (PreH32 : (increasing sorted)) (PreH33 : (UniqueKeys sorted keys)) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH36 : ((0 : Int) <= ix)) (PreH37 : (ix < un)) (PreH38 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH39 : (CountingState k values i keys left_data right_data ans)) (PreH40 : (1 <= (Znth ix right_data (0 : Int)))) (PreH41 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH42 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)
|--
  “ (retval_2 >= un) ” &&
  “ ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k)) ” &&
  “ (retval < un) ” &&
  “ ((0 : Int) <= retval_2) ” &&
  “ (retval_2 <= un) ” &&
  “ (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval <= un) ” &&
  “ (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval) ” &&
  “ ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int)) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (left ≠ (0 : Int)) ” &&
  “ (right ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= ((n * n) * n)) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (((@Zlength Int) (keys)) = un) ” &&
  “ (((@Zlength Int) (tail)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data)) = un) ” &&
  “ (((@Zlength Int) (right_data)) = un) ” &&
  “ (Permutation values sorted) ” &&
  “ (increasing sorted) ” &&
  “ (UniqueKeys sorted keys) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= ix) ” &&
  “ (ix < un) ” &&
  “ (KeyAt keys (Znth i values (0 : Int)) ix) ” &&
  “ (CountingState k values i keys left_data right_data ans) ” &&
  “ (1 <= (Znth ix right_data (0 : Int))) ” &&
  “ ((Znth ix right_data (0 : Int)) <= (n - i)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i)))) ”
  &&  (((left + (ix * sizeof(INT64)))) # Int64 |-> ((Znth ix left_data (0 : Int))))
  ** (int64Array.missing_i left ix (0 : Int) un left_data)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)

noncomputable def solver_partial_solve_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 >= un)) (PreH2 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH3 : (retval < un)) (PreH4 : ((0 : Int) <= retval_2)) (PreH5 : (retval_2 <= un)) (PreH6 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH7 : ((0 : Int) <= retval)) (PreH8 : (retval <= un)) (PreH9 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH10 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH11 : (a ≠ (0 : Int))) (PreH12 : (vals ≠ (0 : Int))) (PreH13 : (left ≠ (0 : Int))) (PreH14 : (right ≠ (0 : Int))) (PreH15 : (n = ((@Zlength Int) (values)))) (PreH16 : (1 <= k)) (PreH17 : (k <= 200000)) (PreH18 : (1 <= n)) (PreH19 : (n <= 200000)) (PreH20 : (1 <= un)) (PreH21 : (un <= n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i < n)) (PreH24 : ((0 : Int) <= ans)) (PreH25 : (ans <= ((n * n) * n))) (PreH26 : (((@Zlength Int) (sorted)) = n)) (PreH27 : (((@Zlength Int) (keys)) = un)) (PreH28 : (((@Zlength Int) (tail)) = (n - un))) (PreH29 : (((@Zlength Int) (left_data)) = un)) (PreH30 : (((@Zlength Int) (right_data)) = un)) (PreH31 : (Permutation values sorted)) (PreH32 : (increasing sorted)) (PreH33 : (UniqueKeys sorted keys)) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH36 : ((0 : Int) <= ix)) (PreH37 : (ix < un)) (PreH38 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH39 : (CountingState k values i keys left_data right_data ans)) (PreH40 : (1 <= (Znth ix right_data (0 : Int)))) (PreH41 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH42 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full left un left_data)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
|--
  “ (retval_2 >= un) ” &&
  “ ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k)) ” &&
  “ (retval < un) ” &&
  “ ((0 : Int) <= retval_2) ” &&
  “ (retval_2 <= un) ” &&
  “ (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval <= un) ” &&
  “ (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval) ” &&
  “ ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int)) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (left ≠ (0 : Int)) ” &&
  “ (right ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= ((n * n) * n)) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (((@Zlength Int) (keys)) = un) ” &&
  “ (((@Zlength Int) (tail)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data)) = un) ” &&
  “ (((@Zlength Int) (right_data)) = un) ” &&
  “ (Permutation values sorted) ” &&
  “ (increasing sorted) ” &&
  “ (UniqueKeys sorted keys) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= ix) ” &&
  “ (ix < un) ” &&
  “ (KeyAt keys (Znth i values (0 : Int)) ix) ” &&
  “ (CountingState k values i keys left_data right_data ans) ” &&
  “ (1 <= (Znth ix right_data (0 : Int))) ” &&
  “ ((Znth ix right_data (0 : Int)) <= (n - i)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i)))) ”
  &&  (((left + (ix * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i left ix (0 : Int) un left_data)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)

noncomputable def solver_partial_solve_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval >= un)) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 <= un)) (PreH4 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH5 : ((0 : Int) <= retval)) (PreH6 : (retval <= un)) (PreH7 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH8 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH9 : (a ≠ (0 : Int))) (PreH10 : (vals ≠ (0 : Int))) (PreH11 : (left ≠ (0 : Int))) (PreH12 : (right ≠ (0 : Int))) (PreH13 : (n = ((@Zlength Int) (values)))) (PreH14 : (1 <= k)) (PreH15 : (k <= 200000)) (PreH16 : (1 <= n)) (PreH17 : (n <= 200000)) (PreH18 : (1 <= un)) (PreH19 : (un <= n)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < n)) (PreH22 : ((0 : Int) <= ans)) (PreH23 : (ans <= ((n * n) * n))) (PreH24 : (((@Zlength Int) (sorted)) = n)) (PreH25 : (((@Zlength Int) (keys)) = un)) (PreH26 : (((@Zlength Int) (tail)) = (n - un))) (PreH27 : (((@Zlength Int) (left_data)) = un)) (PreH28 : (((@Zlength Int) (right_data)) = un)) (PreH29 : (Permutation values sorted)) (PreH30 : (increasing sorted)) (PreH31 : (UniqueKeys sorted keys)) (PreH32 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH34 : ((0 : Int) <= ix)) (PreH35 : (ix < un)) (PreH36 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH37 : (CountingState k values i keys left_data right_data ans)) (PreH38 : (1 <= (Znth ix right_data (0 : Int)))) (PreH39 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH40 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)
|--
  “ (retval >= un) ” &&
  “ ((0 : Int) <= retval_2) ” &&
  “ (retval_2 <= un) ” &&
  “ (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval <= un) ” &&
  “ (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval) ” &&
  “ ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int)) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (left ≠ (0 : Int)) ” &&
  “ (right ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= ((n * n) * n)) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (((@Zlength Int) (keys)) = un) ” &&
  “ (((@Zlength Int) (tail)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data)) = un) ” &&
  “ (((@Zlength Int) (right_data)) = un) ” &&
  “ (Permutation values sorted) ” &&
  “ (increasing sorted) ” &&
  “ (UniqueKeys sorted keys) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= ix) ” &&
  “ (ix < un) ” &&
  “ (KeyAt keys (Znth i values (0 : Int)) ix) ” &&
  “ (CountingState k values i keys left_data right_data ans) ” &&
  “ (1 <= (Znth ix right_data (0 : Int))) ” &&
  “ ((Znth ix right_data (0 : Int)) <= (n - i)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i)))) ”
  &&  (((left + (ix * sizeof(INT64)))) # Int64 |-> ((Znth ix left_data (0 : Int))))
  ** (int64Array.missing_i left ix (0 : Int) un left_data)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)

noncomputable def solver_partial_solve_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval >= un)) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 <= un)) (PreH4 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH5 : ((0 : Int) <= retval)) (PreH6 : (retval <= un)) (PreH7 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH8 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH9 : (a ≠ (0 : Int))) (PreH10 : (vals ≠ (0 : Int))) (PreH11 : (left ≠ (0 : Int))) (PreH12 : (right ≠ (0 : Int))) (PreH13 : (n = ((@Zlength Int) (values)))) (PreH14 : (1 <= k)) (PreH15 : (k <= 200000)) (PreH16 : (1 <= n)) (PreH17 : (n <= 200000)) (PreH18 : (1 <= un)) (PreH19 : (un <= n)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < n)) (PreH22 : ((0 : Int) <= ans)) (PreH23 : (ans <= ((n * n) * n))) (PreH24 : (((@Zlength Int) (sorted)) = n)) (PreH25 : (((@Zlength Int) (keys)) = un)) (PreH26 : (((@Zlength Int) (tail)) = (n - un))) (PreH27 : (((@Zlength Int) (left_data)) = un)) (PreH28 : (((@Zlength Int) (right_data)) = un)) (PreH29 : (Permutation values sorted)) (PreH30 : (increasing sorted)) (PreH31 : (UniqueKeys sorted keys)) (PreH32 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH34 : ((0 : Int) <= ix)) (PreH35 : (ix < un)) (PreH36 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH37 : (CountingState k values i keys left_data right_data ans)) (PreH38 : (1 <= (Znth ix right_data (0 : Int)))) (PreH39 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH40 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full left un left_data)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
|--
  “ (retval >= un) ” &&
  “ ((0 : Int) <= retval_2) ” &&
  “ (retval_2 <= un) ” &&
  “ (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval <= un) ” &&
  “ (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval) ” &&
  “ ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int)) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (left ≠ (0 : Int)) ” &&
  “ (right ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= ((n * n) * n)) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (((@Zlength Int) (keys)) = un) ” &&
  “ (((@Zlength Int) (tail)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data)) = un) ” &&
  “ (((@Zlength Int) (right_data)) = un) ” &&
  “ (Permutation values sorted) ” &&
  “ (increasing sorted) ” &&
  “ (UniqueKeys sorted keys) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= ix) ” &&
  “ (ix < un) ” &&
  “ (KeyAt keys (Znth i values (0 : Int)) ix) ” &&
  “ (CountingState k values i keys left_data right_data ans) ” &&
  “ (1 <= (Znth ix right_data (0 : Int))) ” &&
  “ ((Znth ix right_data (0 : Int)) <= (n - i)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i)))) ”
  &&  (((left + (ix * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i left ix (0 : Int) un left_data)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)

noncomputable def solver_partial_solve_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval - (0 : Int)) keys (0 : Int)) ≠ (Z.quot (Znth i values (0 : Int)) k))) (PreH2 : (retval < un)) (PreH3 : ((0 : Int) <= retval_2)) (PreH4 : (retval_2 <= un)) (PreH5 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval <= un)) (PreH8 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH9 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH10 : (a ≠ (0 : Int))) (PreH11 : (vals ≠ (0 : Int))) (PreH12 : (left ≠ (0 : Int))) (PreH13 : (right ≠ (0 : Int))) (PreH14 : (n = ((@Zlength Int) (values)))) (PreH15 : (1 <= k)) (PreH16 : (k <= 200000)) (PreH17 : (1 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (1 <= un)) (PreH20 : (un <= n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < n)) (PreH23 : ((0 : Int) <= ans)) (PreH24 : (ans <= ((n * n) * n))) (PreH25 : (((@Zlength Int) (sorted)) = n)) (PreH26 : (((@Zlength Int) (keys)) = un)) (PreH27 : (((@Zlength Int) (tail)) = (n - un))) (PreH28 : (((@Zlength Int) (left_data)) = un)) (PreH29 : (((@Zlength Int) (right_data)) = un)) (PreH30 : (Permutation values sorted)) (PreH31 : (increasing sorted)) (PreH32 : (UniqueKeys sorted keys)) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH35 : ((0 : Int) <= ix)) (PreH36 : (ix < un)) (PreH37 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH38 : (CountingState k values i keys left_data right_data ans)) (PreH39 : (1 <= (Znth ix right_data (0 : Int)))) (PreH40 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH42 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)
|--
  “ ((Znth (retval - (0 : Int)) keys (0 : Int)) ≠ (Z.quot (Znth i values (0 : Int)) k)) ” &&
  “ (retval < un) ” &&
  “ ((0 : Int) <= retval_2) ” &&
  “ (retval_2 <= un) ” &&
  “ (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval <= un) ” &&
  “ (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval) ” &&
  “ ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int)) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (left ≠ (0 : Int)) ” &&
  “ (right ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= ((n * n) * n)) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (((@Zlength Int) (keys)) = un) ” &&
  “ (((@Zlength Int) (tail)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data)) = un) ” &&
  “ (((@Zlength Int) (right_data)) = un) ” &&
  “ (Permutation values sorted) ” &&
  “ (increasing sorted) ” &&
  “ (UniqueKeys sorted keys) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= ix) ” &&
  “ (ix < un) ” &&
  “ (KeyAt keys (Znth i values (0 : Int)) ix) ” &&
  “ (CountingState k values i keys left_data right_data ans) ” &&
  “ (1 <= (Znth ix right_data (0 : Int))) ” &&
  “ ((Znth ix right_data (0 : Int)) <= (n - i)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i)))) ”
  &&  (((left + (ix * sizeof(INT64)))) # Int64 |-> ((Znth ix left_data (0 : Int))))
  ** (int64Array.missing_i left ix (0 : Int) un left_data)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)

noncomputable def solver_partial_solve_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval - (0 : Int)) keys (0 : Int)) ≠ (Z.quot (Znth i values (0 : Int)) k))) (PreH2 : (retval < un)) (PreH3 : ((0 : Int) <= retval_2)) (PreH4 : (retval_2 <= un)) (PreH5 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval <= un)) (PreH8 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH9 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH10 : (a ≠ (0 : Int))) (PreH11 : (vals ≠ (0 : Int))) (PreH12 : (left ≠ (0 : Int))) (PreH13 : (right ≠ (0 : Int))) (PreH14 : (n = ((@Zlength Int) (values)))) (PreH15 : (1 <= k)) (PreH16 : (k <= 200000)) (PreH17 : (1 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (1 <= un)) (PreH20 : (un <= n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < n)) (PreH23 : ((0 : Int) <= ans)) (PreH24 : (ans <= ((n * n) * n))) (PreH25 : (((@Zlength Int) (sorted)) = n)) (PreH26 : (((@Zlength Int) (keys)) = un)) (PreH27 : (((@Zlength Int) (tail)) = (n - un))) (PreH28 : (((@Zlength Int) (left_data)) = un)) (PreH29 : (((@Zlength Int) (right_data)) = un)) (PreH30 : (Permutation values sorted)) (PreH31 : (increasing sorted)) (PreH32 : (UniqueKeys sorted keys)) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH35 : ((0 : Int) <= ix)) (PreH36 : (ix < un)) (PreH37 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH38 : (CountingState k values i keys left_data right_data ans)) (PreH39 : (1 <= (Znth ix right_data (0 : Int)))) (PreH40 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH42 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full left un left_data)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
|--
  “ ((Znth (retval - (0 : Int)) keys (0 : Int)) ≠ (Z.quot (Znth i values (0 : Int)) k)) ” &&
  “ (retval < un) ” &&
  “ ((0 : Int) <= retval_2) ” &&
  “ (retval_2 <= un) ” &&
  “ (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval <= un) ” &&
  “ (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval) ” &&
  “ ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int)) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (left ≠ (0 : Int)) ” &&
  “ (right ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= ((n * n) * n)) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (((@Zlength Int) (keys)) = un) ” &&
  “ (((@Zlength Int) (tail)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data)) = un) ” &&
  “ (((@Zlength Int) (right_data)) = un) ” &&
  “ (Permutation values sorted) ” &&
  “ (increasing sorted) ” &&
  “ (UniqueKeys sorted keys) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= ix) ” &&
  “ (ix < un) ” &&
  “ (KeyAt keys (Znth i values (0 : Int)) ix) ” &&
  “ (CountingState k values i keys left_data right_data ans) ” &&
  “ (1 <= (Znth ix right_data (0 : Int))) ” &&
  “ ((Znth ix right_data (0 : Int)) <= (n - i)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i)))) ”
  &&  (((left + (ix * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i left ix (0 : Int) un left_data)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)

noncomputable def solver_partial_solve_wit_41 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) ≠ ((Znth i values (0 : Int)) * k))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH4 : (retval < un)) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH11 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH12 : (a ≠ (0 : Int))) (PreH13 : (vals ≠ (0 : Int))) (PreH14 : (left ≠ (0 : Int))) (PreH15 : (right ≠ (0 : Int))) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (((@Zlength Int) (sorted)) = n)) (PreH28 : (((@Zlength Int) (keys)) = un)) (PreH29 : (((@Zlength Int) (tail)) = (n - un))) (PreH30 : (((@Zlength Int) (left_data)) = un)) (PreH31 : (((@Zlength Int) (right_data)) = un)) (PreH32 : (Permutation values sorted)) (PreH33 : (increasing sorted)) (PreH34 : (UniqueKeys sorted keys)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH37 : ((0 : Int) <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH40 : (CountingState k values i keys left_data right_data ans)) (PreH41 : (1 <= (Znth ix right_data (0 : Int)))) (PreH42 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)
|--
  “ ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) ≠ ((Znth i values (0 : Int)) * k)) ” &&
  “ (retval_2 < un) ” &&
  “ ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k)) ” &&
  “ (retval < un) ” &&
  “ ((0 : Int) <= retval_2) ” &&
  “ (retval_2 <= un) ” &&
  “ (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval <= un) ” &&
  “ (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval) ” &&
  “ ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int)) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (left ≠ (0 : Int)) ” &&
  “ (right ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= ((n * n) * n)) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (((@Zlength Int) (keys)) = un) ” &&
  “ (((@Zlength Int) (tail)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data)) = un) ” &&
  “ (((@Zlength Int) (right_data)) = un) ” &&
  “ (Permutation values sorted) ” &&
  “ (increasing sorted) ” &&
  “ (UniqueKeys sorted keys) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= ix) ” &&
  “ (ix < un) ” &&
  “ (KeyAt keys (Znth i values (0 : Int)) ix) ” &&
  “ (CountingState k values i keys left_data right_data ans) ” &&
  “ (1 <= (Znth ix right_data (0 : Int))) ” &&
  “ ((Znth ix right_data (0 : Int)) <= (n - i)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i)))) ”
  &&  (((left + (ix * sizeof(INT64)))) # Int64 |-> ((Znth ix left_data (0 : Int))))
  ** (int64Array.missing_i left ix (0 : Int) un left_data)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)

noncomputable def solver_partial_solve_wit_42 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) ≠ ((Znth i values (0 : Int)) * k))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH4 : (retval < un)) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH11 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH12 : (a ≠ (0 : Int))) (PreH13 : (vals ≠ (0 : Int))) (PreH14 : (left ≠ (0 : Int))) (PreH15 : (right ≠ (0 : Int))) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (((@Zlength Int) (sorted)) = n)) (PreH28 : (((@Zlength Int) (keys)) = un)) (PreH29 : (((@Zlength Int) (tail)) = (n - un))) (PreH30 : (((@Zlength Int) (left_data)) = un)) (PreH31 : (((@Zlength Int) (right_data)) = un)) (PreH32 : (Permutation values sorted)) (PreH33 : (increasing sorted)) (PreH34 : (UniqueKeys sorted keys)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH37 : ((0 : Int) <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH40 : (CountingState k values i keys left_data right_data ans)) (PreH41 : (1 <= (Znth ix right_data (0 : Int)))) (PreH42 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full left un left_data)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)
|--
  “ ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) ≠ ((Znth i values (0 : Int)) * k)) ” &&
  “ (retval_2 < un) ” &&
  “ ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k)) ” &&
  “ (retval < un) ” &&
  “ ((0 : Int) <= retval_2) ” &&
  “ (retval_2 <= un) ” &&
  “ (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval <= un) ” &&
  “ (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval) ” &&
  “ ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int)) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (left ≠ (0 : Int)) ” &&
  “ (right ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= ((n * n) * n)) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (((@Zlength Int) (keys)) = un) ” &&
  “ (((@Zlength Int) (tail)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data)) = un) ” &&
  “ (((@Zlength Int) (right_data)) = un) ” &&
  “ (Permutation values sorted) ” &&
  “ (increasing sorted) ” &&
  “ (UniqueKeys sorted keys) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= ix) ” &&
  “ (ix < un) ” &&
  “ (KeyAt keys (Znth i values (0 : Int)) ix) ” &&
  “ (CountingState k values i keys left_data right_data ans) ” &&
  “ (1 <= (Znth ix right_data (0 : Int))) ” &&
  “ ((Znth ix right_data (0 : Int)) <= (n - i)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i)))) ”
  &&  (((left + (ix * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i left ix (0 : Int) un left_data)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals un n tail)

noncomputable def solver_partial_solve_wit_43 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) ,
forall (PreH1 : ((Z.rem (Znth i values (0 : Int)) k) ≠ (0 : Int))) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (left ≠ (0 : Int))) (PreH5 : (right ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= ans)) (PreH16 : (ans <= ((n * n) * n))) (PreH17 : (((@Zlength Int) (sorted)) = n)) (PreH18 : (((@Zlength Int) (keys)) = un)) (PreH19 : (((@Zlength Int) (tail)) = (n - un))) (PreH20 : (((@Zlength Int) (left_data)) = un)) (PreH21 : (((@Zlength Int) (right_data)) = un)) (PreH22 : (Permutation values sorted)) (PreH23 : (increasing sorted)) (PreH24 : (UniqueKeys sorted keys)) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH27 : ((0 : Int) <= ix)) (PreH28 : (ix < un)) (PreH29 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH30 : (CountingState k values i keys left_data right_data ans)) (PreH31 : (1 <= (Znth ix right_data (0 : Int)))) (PreH32 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
  ** (int64Array.full left un left_data)
|--
  “ ((Z.rem (Znth i values (0 : Int)) k) ≠ (0 : Int)) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (left ≠ (0 : Int)) ” &&
  “ (right ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= ((n * n) * n)) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (((@Zlength Int) (keys)) = un) ” &&
  “ (((@Zlength Int) (tail)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data)) = un) ” &&
  “ (((@Zlength Int) (right_data)) = un) ” &&
  “ (Permutation values sorted) ” &&
  “ (increasing sorted) ” &&
  “ (UniqueKeys sorted keys) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= ix) ” &&
  “ (ix < un) ” &&
  “ (KeyAt keys (Znth i values (0 : Int)) ix) ” &&
  “ (CountingState k values i keys left_data right_data ans) ” &&
  “ (1 <= (Znth ix right_data (0 : Int))) ” &&
  “ ((Znth ix right_data (0 : Int)) <= (n - i)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i)))) ”
  &&  (((left + (ix * sizeof(INT64)))) # Int64 |-> ((Znth ix left_data (0 : Int))))
  ** (int64Array.missing_i left ix (0 : Int) un left_data)
  ** (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)

noncomputable def solver_partial_solve_wit_44 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) ,
forall (PreH1 : ((Z.rem (Znth i values (0 : Int)) k) ≠ (0 : Int))) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (left ≠ (0 : Int))) (PreH5 : (right ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= ans)) (PreH16 : (ans <= ((n * n) * n))) (PreH17 : (((@Zlength Int) (sorted)) = n)) (PreH18 : (((@Zlength Int) (keys)) = un)) (PreH19 : (((@Zlength Int) (tail)) = (n - un))) (PreH20 : (((@Zlength Int) (left_data)) = un)) (PreH21 : (((@Zlength Int) (right_data)) = un)) (PreH22 : (Permutation values sorted)) (PreH23 : (increasing sorted)) (PreH24 : (UniqueKeys sorted keys)) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH27 : ((0 : Int) <= ix)) (PreH28 : (ix < un)) (PreH29 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH30 : (CountingState k values i keys left_data right_data ans)) (PreH31 : (1 <= (Znth ix right_data (0 : Int)))) (PreH32 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (int64Array.full left un left_data)
  ** (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)
|--
  “ ((Z.rem (Znth i values (0 : Int)) k) ≠ (0 : Int)) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (left ≠ (0 : Int)) ” &&
  “ (right ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= ((n * n) * n)) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (((@Zlength Int) (keys)) = un) ” &&
  “ (((@Zlength Int) (tail)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data)) = un) ” &&
  “ (((@Zlength Int) (right_data)) = un) ” &&
  “ (Permutation values sorted) ” &&
  “ (increasing sorted) ” &&
  “ (UniqueKeys sorted keys) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= ix) ” &&
  “ (ix < un) ” &&
  “ (KeyAt keys (Znth i values (0 : Int)) ix) ” &&
  “ (CountingState k values i keys left_data right_data ans) ” &&
  “ (1 <= (Znth ix right_data (0 : Int))) ” &&
  “ ((Znth ix right_data (0 : Int)) <= (n - i)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i)))) ”
  &&  (((left + (ix * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i left ix (0 : Int) un left_data)
  ** (int64Array.full a n values)
  ** (int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (int64Array.full input n values)
  ** (int64Array.seg vals (0 : Int) un keys)
  ** (int64Array.seg vals un n tail)

noncomputable def solver_partial_solve_wit_45 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (ans : Int) (un : Int) (a : Int) (vals : Int) (left : Int) (right : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_lib.Spec  k values ans)) (PreH3 : (((@Zlength Int) (keys)) = un)) (PreH4 : (((@Zlength Int) (tail)) = (n - un))) (PreH5 : (((@Zlength Int) (left_data)) = un)) (PreH6 : (((@Zlength Int) (right_data)) = un)) ,
  (int64Array.full input n values)
  ** (int64Array.full a n values)
  ** (int64Array.full vals n (keys ++ tail))
  ** (int64Array.full left un left_data)
  ** (int64Array.full right un right_data)
|--
  “ (n = ((@Zlength Int) (values))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_lib.Spec  k values ans) ” &&
  “ (((@Zlength Int) (keys)) = un) ” &&
  “ (((@Zlength Int) (tail)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data)) = un) ” &&
  “ (((@Zlength Int) (right_data)) = un) ”
  &&  (int64Array.full a ((@Zlength Int) (values)) values)
  ** (int64Array.full input n values)
  ** (int64Array.full vals n (keys ++ tail))
  ** (int64Array.full left un left_data)
  ** (int64Array.full right un right_data)

noncomputable def solver_partial_solve_wit_46 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (ans : Int) (un : Int) (vals : Int) (left : Int) (right : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_lib.Spec  k values ans)) (PreH3 : (((@Zlength Int) (keys)) = un)) (PreH4 : (((@Zlength Int) (tail)) = (n - un))) (PreH5 : (((@Zlength Int) (left_data)) = un)) (PreH6 : (((@Zlength Int) (right_data)) = un)) ,
  (int64Array.full input n values)
  ** (int64Array.full vals n (keys ++ tail))
  ** (int64Array.full left un left_data)
  ** (int64Array.full right un right_data)
|--
  “ (n = ((@Zlength Int) (values))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_lib.Spec  k values ans) ” &&
  “ (((@Zlength Int) (keys)) = un) ” &&
  “ (((@Zlength Int) (tail)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data)) = un) ” &&
  “ (((@Zlength Int) (right_data)) = un) ”
  &&  (int64Array.full vals ((@Zlength Int) (values)) (keys ++ tail))
  ** (int64Array.full input n values)
  ** (int64Array.full left un left_data)
  ** (int64Array.full right un right_data)

noncomputable def solver_partial_solve_wit_47 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (ans : Int) (un : Int) (left : Int) (right : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_lib.Spec  k values ans)) (PreH3 : (((@Zlength Int) (keys)) = un)) (PreH4 : (((@Zlength Int) (tail)) = (n - un))) (PreH5 : (((@Zlength Int) (left_data)) = un)) (PreH6 : (((@Zlength Int) (right_data)) = un)) ,
  (int64Array.full input n values)
  ** (int64Array.full left un left_data)
  ** (int64Array.full right un right_data)
|--
  “ (n = ((@Zlength Int) (values))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_lib.Spec  k values ans) ” &&
  “ (((@Zlength Int) (keys)) = un) ” &&
  “ (((@Zlength Int) (tail)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data)) = un) ” &&
  “ (((@Zlength Int) (right_data)) = un) ”
  &&  (int64Array.full left ((@Zlength Int) (keys)) left_data)
  ** (int64Array.full input n values)
  ** (int64Array.full right un right_data)

noncomputable def solver_partial_solve_wit_48 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (ans : Int) (un : Int) (right : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_lib.Spec  k values ans)) (PreH3 : (((@Zlength Int) (keys)) = un)) (PreH4 : (((@Zlength Int) (tail)) = (n - un))) (PreH5 : (((@Zlength Int) (left_data)) = un)) (PreH6 : (((@Zlength Int) (right_data)) = un)) ,
  (int64Array.full input n values)
  ** (int64Array.full right un right_data)
|--
  “ (n = ((@Zlength Int) (values))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_lib.Spec  k values ans) ” &&
  “ (((@Zlength Int) (keys)) = un) ” &&
  “ (((@Zlength Int) (tail)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data)) = un) ” &&
  “ (((@Zlength Int) (right_data)) = un) ”
  &&  (int64Array.full right ((@Zlength Int) (keys)) right_data)
  ** (int64Array.full input n values)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_cmp_ll_safety_wit_1 : cmp_ll_safety_wit_1 (programVariables := programVariables)
  proof_of_cmp_ll_safety_wit_2 : cmp_ll_safety_wit_2 (programVariables := programVariables)
  proof_of_cmp_ll_safety_wit_3 : cmp_ll_safety_wit_3 (programVariables := programVariables)
  proof_of_cmp_ll_safety_wit_4 : cmp_ll_safety_wit_4 (programVariables := programVariables)
  proof_of_lower_bound_ll_safety_wit_1 : lower_bound_ll_safety_wit_1 (programVariables := programVariables)
  proof_of_lower_bound_ll_safety_wit_2 : lower_bound_ll_safety_wit_2 (programVariables := programVariables)
  proof_of_lower_bound_ll_safety_wit_3 : lower_bound_ll_safety_wit_3 (programVariables := programVariables)
  proof_of_lower_bound_ll_safety_wit_4 : lower_bound_ll_safety_wit_4 (programVariables := programVariables)
  proof_of_lower_bound_ll_safety_wit_5 : lower_bound_ll_safety_wit_5 (programVariables := programVariables)
  proof_of_lower_bound_ll_safety_wit_6 : lower_bound_ll_safety_wit_6 (programVariables := programVariables)
  proof_of_lower_bound_ll_partial_solve_wit_1 : lower_bound_ll_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_1 : solver_safety_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_2 : solver_safety_wit_2 (programVariables := programVariables)
  proof_of_solver_safety_wit_3 : solver_safety_wit_3 (programVariables := programVariables)
  proof_of_solver_safety_wit_4 : solver_safety_wit_4 (programVariables := programVariables)
  proof_of_solver_safety_wit_5 : solver_safety_wit_5 (programVariables := programVariables)
  proof_of_solver_safety_wit_6 : solver_safety_wit_6 (programVariables := programVariables)
  proof_of_solver_safety_wit_7 : solver_safety_wit_7 (programVariables := programVariables)
  proof_of_solver_safety_wit_8 : solver_safety_wit_8 (programVariables := programVariables)
  proof_of_solver_safety_wit_9 : solver_safety_wit_9 (programVariables := programVariables)
  proof_of_solver_safety_wit_10 : solver_safety_wit_10 (programVariables := programVariables)
  proof_of_solver_safety_wit_11 : solver_safety_wit_11 (programVariables := programVariables)
  proof_of_solver_safety_wit_12 : solver_safety_wit_12 (programVariables := programVariables)
  proof_of_solver_safety_wit_13 : solver_safety_wit_13 (programVariables := programVariables)
  proof_of_solver_safety_wit_14 : solver_safety_wit_14 (programVariables := programVariables)
  proof_of_solver_safety_wit_15 : solver_safety_wit_15 (programVariables := programVariables)
  proof_of_solver_safety_wit_16 : solver_safety_wit_16 (programVariables := programVariables)
  proof_of_solver_safety_wit_17 : solver_safety_wit_17 (programVariables := programVariables)
  proof_of_solver_safety_wit_18 : solver_safety_wit_18 (programVariables := programVariables)
  proof_of_solver_safety_wit_19 : solver_safety_wit_19 (programVariables := programVariables)
  proof_of_solver_safety_wit_20 : solver_safety_wit_20 (programVariables := programVariables)
  proof_of_solver_safety_wit_21 : solver_safety_wit_21 (programVariables := programVariables)
  proof_of_solver_safety_wit_22 : solver_safety_wit_22 (programVariables := programVariables)
  proof_of_solver_safety_wit_23 : solver_safety_wit_23 (programVariables := programVariables)
  proof_of_solver_safety_wit_24 : solver_safety_wit_24 (programVariables := programVariables)
  proof_of_solver_safety_wit_25 : solver_safety_wit_25 (programVariables := programVariables)
  proof_of_solver_safety_wit_26 : solver_safety_wit_26 (programVariables := programVariables)
  proof_of_solver_safety_wit_27 : solver_safety_wit_27 (programVariables := programVariables)
  proof_of_solver_safety_wit_28 : solver_safety_wit_28 (programVariables := programVariables)
  proof_of_solver_safety_wit_29 : solver_safety_wit_29 (programVariables := programVariables)
  proof_of_solver_safety_wit_30 : solver_safety_wit_30 (programVariables := programVariables)
  proof_of_solver_safety_wit_31 : solver_safety_wit_31 (programVariables := programVariables)
  proof_of_solver_safety_wit_34 : solver_safety_wit_34 (programVariables := programVariables)
  proof_of_solver_safety_wit_35 : solver_safety_wit_35 (programVariables := programVariables)
  proof_of_solver_safety_wit_36 : solver_safety_wit_36 (programVariables := programVariables)
  proof_of_solver_safety_wit_37 : solver_safety_wit_37 (programVariables := programVariables)
  proof_of_solver_safety_wit_38 : solver_safety_wit_38 (programVariables := programVariables)
  proof_of_solver_safety_wit_39 : solver_safety_wit_39 (programVariables := programVariables)
  proof_of_solver_safety_wit_40 : solver_safety_wit_40 (programVariables := programVariables)
  proof_of_solver_safety_wit_41 : solver_safety_wit_41 (programVariables := programVariables)
  proof_of_solver_safety_wit_42 : solver_safety_wit_42 (programVariables := programVariables)
  proof_of_solver_safety_wit_43 : solver_safety_wit_43 (programVariables := programVariables)
  proof_of_solver_safety_wit_44 : solver_safety_wit_44 (programVariables := programVariables)
  proof_of_solver_safety_wit_45 : solver_safety_wit_45 (programVariables := programVariables)
  proof_of_solver_safety_wit_46 : solver_safety_wit_46 (programVariables := programVariables)
  proof_of_solver_safety_wit_47 : solver_safety_wit_47 (programVariables := programVariables)
  proof_of_solver_safety_wit_48 : solver_safety_wit_48 (programVariables := programVariables)
  proof_of_solver_safety_wit_49 : solver_safety_wit_49 (programVariables := programVariables)
  proof_of_solver_safety_wit_50 : solver_safety_wit_50 (programVariables := programVariables)
  proof_of_solver_safety_wit_51 : solver_safety_wit_51 (programVariables := programVariables)
  proof_of_solver_safety_wit_52 : solver_safety_wit_52 (programVariables := programVariables)
  proof_of_solver_safety_wit_53 : solver_safety_wit_53 (programVariables := programVariables)
  proof_of_solver_safety_wit_54 : solver_safety_wit_54 (programVariables := programVariables)
  proof_of_solver_safety_wit_55 : solver_safety_wit_55 (programVariables := programVariables)
  proof_of_solver_safety_wit_56 : solver_safety_wit_56 (programVariables := programVariables)
  proof_of_solver_safety_wit_57 : solver_safety_wit_57 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_8 : solver_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_9 : solver_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_10 : solver_partial_solve_wit_10 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_11 : solver_partial_solve_wit_11 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_12 : solver_partial_solve_wit_12 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_13 : solver_partial_solve_wit_13 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_14 : solver_partial_solve_wit_14 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_15 : solver_partial_solve_wit_15 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_16 : solver_partial_solve_wit_16 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_17 : solver_partial_solve_wit_17 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_18 : solver_partial_solve_wit_18 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_19 : solver_partial_solve_wit_19 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_20 : solver_partial_solve_wit_20 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_21 : solver_partial_solve_wit_21 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_22 : solver_partial_solve_wit_22 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_23 : solver_partial_solve_wit_23 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_24 : solver_partial_solve_wit_24 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_25 : solver_partial_solve_wit_25 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_26 : solver_partial_solve_wit_26 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_27 : solver_partial_solve_wit_27 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_28 : solver_partial_solve_wit_28 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_29 : solver_partial_solve_wit_29 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_30 : solver_partial_solve_wit_30 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_31 : solver_partial_solve_wit_31 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_32 : solver_partial_solve_wit_32 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_33 : solver_partial_solve_wit_33 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_34 : solver_partial_solve_wit_34 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_35 : solver_partial_solve_wit_35 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_36 : solver_partial_solve_wit_36 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_37 : solver_partial_solve_wit_37 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_38 : solver_partial_solve_wit_38 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_39 : solver_partial_solve_wit_39 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_40 : solver_partial_solve_wit_40 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_41 : solver_partial_solve_wit_41 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_42 : solver_partial_solve_wit_42 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_43 : solver_partial_solve_wit_43 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_44 : solver_partial_solve_wit_44 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_45 : solver_partial_solve_wit_45 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_46 : solver_partial_solve_wit_46 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_47 : solver_partial_solve_wit_47 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_48 : solver_partial_solve_wit_48 (programVariables := programVariables)
  proof_of_cmp_ll_return_wit_1 : cmp_ll_return_wit_1 (programVariables := programVariables)
  proof_of_cmp_ll_return_wit_2 : cmp_ll_return_wit_2 (programVariables := programVariables)
  proof_of_cmp_ll_return_wit_3 : cmp_ll_return_wit_3 (programVariables := programVariables)
  proof_of_lower_bound_ll_entail_wit_1 : lower_bound_ll_entail_wit_1 (programVariables := programVariables)
  proof_of_lower_bound_ll_entail_wit_2 : lower_bound_ll_entail_wit_2 (programVariables := programVariables)
  proof_of_lower_bound_ll_entail_wit_3_1 : lower_bound_ll_entail_wit_3_1 (programVariables := programVariables)
  proof_of_lower_bound_ll_entail_wit_3_2 : lower_bound_ll_entail_wit_3_2 (programVariables := programVariables)
  proof_of_lower_bound_ll_return_wit_1 : lower_bound_ll_return_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_32 : solver_safety_wit_32 (programVariables := programVariables)
  proof_of_solver_safety_wit_33 : solver_safety_wit_33 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3 : solver_entail_wit_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_4 : solver_entail_wit_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_5_1 : solver_entail_wit_5_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_5_2 : solver_entail_wit_5_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_5_3 : solver_entail_wit_5_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_6 : solver_entail_wit_6 (programVariables := programVariables)
  proof_of_solver_entail_wit_7 : solver_entail_wit_7 (programVariables := programVariables)
  proof_of_solver_entail_wit_8 : solver_entail_wit_8 (programVariables := programVariables)
  proof_of_solver_entail_wit_9 : solver_entail_wit_9 (programVariables := programVariables)
  proof_of_solver_entail_wit_10 : solver_entail_wit_10 (programVariables := programVariables)
  proof_of_solver_entail_wit_11 : solver_entail_wit_11 (programVariables := programVariables)
  proof_of_solver_entail_wit_12_1 : solver_entail_wit_12_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_12_2 : solver_entail_wit_12_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_12_3 : solver_entail_wit_12_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_12_4 : solver_entail_wit_12_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_12_5 : solver_entail_wit_12_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_12_6 : solver_entail_wit_12_6 (programVariables := programVariables)
  proof_of_solver_entail_wit_13 : solver_entail_wit_13 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_17_pure : solver_partial_solve_wit_17_pure (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_21_pure : solver_partial_solve_wit_21_pure (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_27_pure : solver_partial_solve_wit_27_pure (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_28_pure : solver_partial_solve_wit_28_pure (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_goal
