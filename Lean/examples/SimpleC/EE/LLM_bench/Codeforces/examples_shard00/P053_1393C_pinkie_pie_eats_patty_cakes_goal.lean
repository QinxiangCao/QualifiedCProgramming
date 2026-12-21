import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P053_1393C_pinkie_pie_eats_patty_cakes_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (2 <= ((@Zlength Int) (values)))) (PreH2 : (((@Zlength Int) (values)) <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH4 : (Pre values)) (PreH5 : (n = ((@Zlength Int) (values)))) ,
  ((( &( "cnt" ) )) # Ptr |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (2 <= ((@Zlength Int) (values)))) (PreH3 : (((@Zlength Int) (values)) <= 100000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH5 : (Pre values)) (PreH6 : (n = ((@Zlength Int) (values)))) ,
  ((( &( "mx" ) )) # Int |->_)
  ** (intArray.full retval (n + 1) ((@repeat_Z Int) ((0 : Int)) ((n + 1))))
  ** ((( &( "cnt" ) )) # Ptr |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full a n values)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (2 <= ((@Zlength Int) (values)))) (PreH3 : (((@Zlength Int) (values)) <= 100000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH5 : (Pre values)) (PreH6 : (n = ((@Zlength Int) (values)))) ,
  ((( &( "c" ) )) # Int |->_)
  ** ((( &( "mx" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full retval (n + 1) ((@repeat_Z Int) ((0 : Int)) ((n + 1))))
  ** ((( &( "cnt" ) )) # Ptr |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full a n values)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (2 <= ((@Zlength Int) (values)))) (PreH3 : (((@Zlength Int) (values)) <= 100000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH5 : (Pre values)) (PreH6 : (n = ((@Zlength Int) (values)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "c" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "mx" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full retval (n + 1) ((@repeat_Z Int) ((0 : Int)) ((n + 1))))
  ** ((( &( "cnt" ) )) # Ptr |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full a n values)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (counts : (List Int)) (cnt : Int) (mx : Int) (c : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (cnt ≠ (0 : Int))) (PreH3 : (mx = (0 : Int))) (PreH4 : (c = (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (2 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH9 : (Pre values)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (CountPrefix values i counts)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= i)))) ,
  (intArray.full cnt (n + 1) counts)
  ** (intArray.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "mx" ) )) # Int |-> (mx))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ (((Znth (Znth i values (0 : Int)) counts (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (Znth i values (0 : Int)) counts (0 : Int)) + 1)) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (counts : (List Int)) (cnt : Int) (mx : Int) (c : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (cnt ≠ (0 : Int))) (PreH3 : (mx = (0 : Int))) (PreH4 : (c = (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (2 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH9 : (Pre values)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (CountPrefix values i counts)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= i)))) ,
  (intArray.full cnt (n + 1) counts)
  ** (intArray.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "mx" ) )) # Int |-> (mx))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (counts : (List Int)) (cnt : Int) (mx : Int) (c : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (cnt ≠ (0 : Int))) (PreH3 : (mx = (0 : Int))) (PreH4 : (c = (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (2 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH9 : (Pre values)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (CountPrefix values i counts)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= i)))) ,
  (intArray.full cnt (n + 1) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) counts (0 : Int)) + 1)) (counts)))
  ** (intArray.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "mx" ) )) # Int |-> (mx))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (counts : (List Int)) (cnt : Int) (mx : Int) (c : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (cnt ≠ (0 : Int))) (PreH3 : (mx = (0 : Int))) (PreH4 : (c = (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (2 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH9 : (Pre values)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (CountPrefix values i counts)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= i)))) ,
  (intArray.full cnt (n + 1) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) counts (0 : Int)) + 1)) (counts)))
  ** (intArray.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "mx" ) )) # Int |-> (mx))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (counts : (List Int)) (cnt : Int) (mx : Int) (c : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (cnt ≠ (0 : Int))) (PreH3 : (mx = (0 : Int))) (PreH4 : (c = (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (2 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH9 : (Pre values)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (CountPrefix values i counts)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= i)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "mx" ) )) # Int |-> (mx))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (intArray.full a n values)
  ** (intArray.full cnt (n + 1) counts)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (counts : (List Int)) (cnt : Int) (i : Int) (mx : Int) (c : Int) ,
forall (PreH1 : ((Znth i counts (0 : Int)) > mx)) (PreH2 : (i <= n)) (PreH3 : (cnt ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH8 : (Pre values)) (PreH9 : (1 <= i)) (PreH10 : (i <= (n + 1))) (PreH11 : ((0 : Int) <= mx)) (PreH12 : (mx <= n)) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c <= (i - 1))) (PreH15 : (CountPrefix values n counts)) (PreH16 : (MaximumFrequencyPrefix counts i mx c)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= n)))) ,
  (intArray.full cnt (n + 1) counts)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mx" ) )) # Int |-> ((Znth i counts (0 : Int))))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (intArray.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (counts : (List Int)) (cnt : Int) (i : Int) (mx : Int) (c : Int) ,
forall (PreH1 : ((Znth i counts (0 : Int)) = mx)) (PreH2 : ((Znth i counts (0 : Int)) <= mx)) (PreH3 : (i <= n)) (PreH4 : (cnt ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (2 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH9 : (Pre values)) (PreH10 : (1 <= i)) (PreH11 : (i <= (n + 1))) (PreH12 : ((0 : Int) <= mx)) (PreH13 : (mx <= n)) (PreH14 : ((0 : Int) <= c)) (PreH15 : (c <= (i - 1))) (PreH16 : (CountPrefix values n counts)) (PreH17 : (MaximumFrequencyPrefix counts i mx c)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= n)))) ,
  (intArray.full cnt (n + 1) counts)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mx" ) )) # Int |-> (mx))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (intArray.full a n values)
|--
  “ ((c + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (c + 1)) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (counts : (List Int)) (cnt : Int) (i : Int) (mx : Int) (c : Int) ,
forall (PreH1 : ((Znth i counts (0 : Int)) = mx)) (PreH2 : ((Znth i counts (0 : Int)) <= mx)) (PreH3 : (i <= n)) (PreH4 : (cnt ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (2 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH9 : (Pre values)) (PreH10 : (1 <= i)) (PreH11 : (i <= (n + 1))) (PreH12 : ((0 : Int) <= mx)) (PreH13 : (mx <= n)) (PreH14 : ((0 : Int) <= c)) (PreH15 : (c <= (i - 1))) (PreH16 : (CountPrefix values n counts)) (PreH17 : (MaximumFrequencyPrefix counts i mx c)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= n)))) ,
  (intArray.full cnt (n + 1) counts)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mx" ) )) # Int |-> (mx))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (intArray.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (counts : (List Int)) (cnt : Int) (i : Int) (mx : Int) (c : Int) ,
forall (PreH1 : ((Znth i counts (0 : Int)) > mx)) (PreH2 : (i <= n)) (PreH3 : (cnt ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH8 : (Pre values)) (PreH9 : (1 <= i)) (PreH10 : (i <= (n + 1))) (PreH11 : ((0 : Int) <= mx)) (PreH12 : (mx <= n)) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c <= (i - 1))) (PreH15 : (CountPrefix values n counts)) (PreH16 : (MaximumFrequencyPrefix counts i mx c)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= n)))) ,
  (intArray.full cnt (n + 1) counts)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mx" ) )) # Int |-> ((Znth i counts (0 : Int))))
  ** ((( &( "c" ) )) # Int |-> (1))
  ** (intArray.full a n values)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (counts : (List Int)) (cnt : Int) (i : Int) (mx : Int) (c : Int) ,
forall (PreH1 : ((Znth i counts (0 : Int)) > mx)) (PreH2 : (i <= n)) (PreH3 : (cnt ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH8 : (Pre values)) (PreH9 : (1 <= i)) (PreH10 : (i <= (n + 1))) (PreH11 : ((0 : Int) <= mx)) (PreH12 : (mx <= n)) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c <= (i - 1))) (PreH15 : (CountPrefix values n counts)) (PreH16 : (MaximumFrequencyPrefix counts i mx c)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= n)))) ,
  (intArray.full cnt (n + 1) counts)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mx" ) )) # Int |-> ((Znth i counts (0 : Int))))
  ** ((( &( "c" ) )) # Int |-> (1))
  ** (intArray.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (counts : (List Int)) (cnt : Int) (i : Int) (mx : Int) (c : Int) ,
forall (PreH1 : ((Znth i counts (0 : Int)) = mx)) (PreH2 : ((Znth i counts (0 : Int)) <= mx)) (PreH3 : (i <= n)) (PreH4 : (cnt ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (2 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH9 : (Pre values)) (PreH10 : (1 <= i)) (PreH11 : (i <= (n + 1))) (PreH12 : ((0 : Int) <= mx)) (PreH13 : (mx <= n)) (PreH14 : ((0 : Int) <= c)) (PreH15 : (c <= (i - 1))) (PreH16 : (CountPrefix values n counts)) (PreH17 : (MaximumFrequencyPrefix counts i mx c)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= n)))) ,
  (intArray.full cnt (n + 1) counts)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mx" ) )) # Int |-> (mx))
  ** ((( &( "c" ) )) # Int |-> ((c + 1)))
  ** (intArray.full a n values)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (counts : (List Int)) (cnt : Int) (i : Int) (mx : Int) (c : Int) ,
forall (PreH1 : ((Znth i counts (0 : Int)) = mx)) (PreH2 : ((Znth i counts (0 : Int)) <= mx)) (PreH3 : (i <= n)) (PreH4 : (cnt ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (2 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH9 : (Pre values)) (PreH10 : (1 <= i)) (PreH11 : (i <= (n + 1))) (PreH12 : ((0 : Int) <= mx)) (PreH13 : (mx <= n)) (PreH14 : ((0 : Int) <= c)) (PreH15 : (c <= (i - 1))) (PreH16 : (CountPrefix values n counts)) (PreH17 : (MaximumFrequencyPrefix counts i mx c)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= n)))) ,
  (intArray.full cnt (n + 1) counts)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mx" ) )) # Int |-> (mx))
  ** ((( &( "c" ) )) # Int |-> ((c + 1)))
  ** (intArray.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (counts : (List Int)) (cnt : Int) (i : Int) (mx : Int) (c : Int) ,
forall (PreH1 : ((Znth i counts (0 : Int)) ≠ mx)) (PreH2 : ((Znth i counts (0 : Int)) <= mx)) (PreH3 : (i <= n)) (PreH4 : (cnt ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (2 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH9 : (Pre values)) (PreH10 : (1 <= i)) (PreH11 : (i <= (n + 1))) (PreH12 : ((0 : Int) <= mx)) (PreH13 : (mx <= n)) (PreH14 : ((0 : Int) <= c)) (PreH15 : (c <= (i - 1))) (PreH16 : (CountPrefix values n counts)) (PreH17 : (MaximumFrequencyPrefix counts i mx c)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= n)))) ,
  (intArray.full cnt (n + 1) counts)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mx" ) )) # Int |-> (mx))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (intArray.full a n values)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (counts : (List Int)) (cnt : Int) (i : Int) (mx : Int) (c : Int) ,
forall (PreH1 : ((Znth i counts (0 : Int)) ≠ mx)) (PreH2 : ((Znth i counts (0 : Int)) <= mx)) (PreH3 : (i <= n)) (PreH4 : (cnt ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (2 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH9 : (Pre values)) (PreH10 : (1 <= i)) (PreH11 : (i <= (n + 1))) (PreH12 : ((0 : Int) <= mx)) (PreH13 : (mx <= n)) (PreH14 : ((0 : Int) <= c)) (PreH15 : (c <= (i - 1))) (PreH16 : (CountPrefix values n counts)) (PreH17 : (MaximumFrequencyPrefix counts i mx c)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= n)))) ,
  (intArray.full cnt (n + 1) counts)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mx" ) )) # Int |-> (mx))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (intArray.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (counts : (List Int)) (cnt : Int) (i : Int) (mx : Int) (c : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (cnt ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH7 : (Pre values)) (PreH8 : (1 <= i)) (PreH9 : (i <= (n + 1))) (PreH10 : ((0 : Int) <= mx)) (PreH11 : (mx <= n)) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c <= (i - 1))) (PreH14 : (CountPrefix values n counts)) (PreH15 : (MaximumFrequencyPrefix counts i mx c)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= n)))) ,
  ((( &( "ans" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "mx" ) )) # Int |-> (mx))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (intArray.full a n values)
  ** (intArray.full cnt (n + 1) counts)
|--
  “ (((Z.quot (n - c) (mx - 1)) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot (n - c) (mx - 1)) - 1)) ”
) ∨
(
forall (values : (List Int)) (a : Int) (n : Int) (counts : (List Int)) (cnt : Int) (i : Int) (mx : Int) (c : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (cnt ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH7 : (Pre values)) (PreH8 : (1 <= i)) (PreH9 : (i <= (n + 1))) (PreH10 : ((0 : Int) <= mx)) (PreH11 : (mx <= n)) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c <= (i - 1))) (PreH14 : (CountPrefix values n counts)) (PreH15 : (MaximumFrequencyPrefix counts i mx c)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= n)))) ,
  ((( &( "ans" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "mx" ) )) # Int |-> (mx))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (intArray.full a n values)
  ** (intArray.full cnt (n + 1) counts)
|--
  “ (((Z.quot (n - c) (mx - 1)) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot (n - c) (mx - 1)) - 1)) ”
)

noncomputable def solver_safety_wit_19_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (counts : (List Int)) (cnt : Int) (i : Int) (mx : Int) (c : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (cnt ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH7 : (Pre values)) (PreH8 : (1 <= i)) (PreH9 : (i <= (n + 1))) (PreH10 : ((0 : Int) <= mx)) (PreH11 : (mx <= n)) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c <= (i - 1))) (PreH14 : (CountPrefix values n counts)) (PreH15 : (MaximumFrequencyPrefix counts i mx c)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= n)))) ,
  ((( &( "ans" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "mx" ) )) # Int |-> (mx))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (intArray.full a n values)
  ** (intArray.full cnt (n + 1) counts)
|--
  “ (((Z.quot (n - c) (mx - 1)) - 1) <= INT_MAX) ”

noncomputable def solver_safety_wit_19_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (counts : (List Int)) (cnt : Int) (i : Int) (mx : Int) (c : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (cnt ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH7 : (Pre values)) (PreH8 : (1 <= i)) (PreH9 : (i <= (n + 1))) (PreH10 : ((0 : Int) <= mx)) (PreH11 : (mx <= n)) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c <= (i - 1))) (PreH14 : (CountPrefix values n counts)) (PreH15 : (MaximumFrequencyPrefix counts i mx c)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= n)))) ,
  ((( &( "ans" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "mx" ) )) # Int |-> (mx))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (intArray.full a n values)
  ** (intArray.full cnt (n + 1) counts)
|--
  “ ((INT_MIN) <= ((Z.quot (n - c) (mx - 1)) - 1)) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (counts : (List Int)) (cnt : Int) (i : Int) (mx : Int) (c : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (cnt ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH7 : (Pre values)) (PreH8 : (1 <= i)) (PreH9 : (i <= (n + 1))) (PreH10 : ((0 : Int) <= mx)) (PreH11 : (mx <= n)) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c <= (i - 1))) (PreH14 : (CountPrefix values n counts)) (PreH15 : (MaximumFrequencyPrefix counts i mx c)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= n)))) ,
  ((( &( "ans" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "mx" ) )) # Int |-> (mx))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (intArray.full a n values)
  ** (intArray.full cnt (n + 1) counts)
|--
  “ (((n - c) ≠ (INT_MIN)) ∨ ((mx - 1) ≠ (-1))) ” &&
  “ ((mx - 1) ≠ (0 : Int)) ”
) ∨
(
forall (values : (List Int)) (a : Int) (n : Int) (counts : (List Int)) (cnt : Int) (i : Int) (mx : Int) (c : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (cnt ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH7 : (Pre values)) (PreH8 : (1 <= i)) (PreH9 : (i <= (n + 1))) (PreH10 : ((0 : Int) <= mx)) (PreH11 : (mx <= n)) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c <= (i - 1))) (PreH14 : (CountPrefix values n counts)) (PreH15 : (MaximumFrequencyPrefix counts i mx c)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= n)))) ,
  ((( &( "ans" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "mx" ) )) # Int |-> (mx))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (intArray.full a n values)
  ** (intArray.full cnt (n + 1) counts)
|--
  “ (((n - c) ≠ (INT_MIN)) ∨ ((mx - 1) ≠ (-1))) ” &&
  “ ((mx - 1) ≠ (0 : Int)) ”
)

noncomputable def solver_safety_wit_20_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (counts : (List Int)) (cnt : Int) (i : Int) (mx : Int) (c : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (cnt ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH7 : (Pre values)) (PreH8 : (1 <= i)) (PreH9 : (i <= (n + 1))) (PreH10 : ((0 : Int) <= mx)) (PreH11 : (mx <= n)) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c <= (i - 1))) (PreH14 : (CountPrefix values n counts)) (PreH15 : (MaximumFrequencyPrefix counts i mx c)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= n)))) ,
  ((( &( "ans" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "mx" ) )) # Int |-> (mx))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (intArray.full a n values)
  ** (intArray.full cnt (n + 1) counts)
|--
  “ (((n - c) ≠ (INT_MIN)) ∨ ((mx - 1) ≠ (-1))) ”

noncomputable def solver_safety_wit_20_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (counts : (List Int)) (cnt : Int) (i : Int) (mx : Int) (c : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (cnt ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH7 : (Pre values)) (PreH8 : (1 <= i)) (PreH9 : (i <= (n + 1))) (PreH10 : ((0 : Int) <= mx)) (PreH11 : (mx <= n)) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c <= (i - 1))) (PreH14 : (CountPrefix values n counts)) (PreH15 : (MaximumFrequencyPrefix counts i mx c)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= n)))) ,
  ((( &( "ans" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "mx" ) )) # Int |-> (mx))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (intArray.full a n values)
  ** (intArray.full cnt (n + 1) counts)
|--
  “ ((mx - 1) ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (counts : (List Int)) (cnt : Int) (i : Int) (mx : Int) (c : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (cnt ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH7 : (Pre values)) (PreH8 : (1 <= i)) (PreH9 : (i <= (n + 1))) (PreH10 : ((0 : Int) <= mx)) (PreH11 : (mx <= n)) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c <= (i - 1))) (PreH14 : (CountPrefix values n counts)) (PreH15 : (MaximumFrequencyPrefix counts i mx c)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= n)))) ,
  ((( &( "ans" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "mx" ) )) # Int |-> (mx))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (intArray.full a n values)
  ** (intArray.full cnt (n + 1) counts)
|--
  “ ((mx - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (mx - 1)) ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (counts : (List Int)) (cnt : Int) (i : Int) (mx : Int) (c : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (cnt ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH7 : (Pre values)) (PreH8 : (1 <= i)) (PreH9 : (i <= (n + 1))) (PreH10 : ((0 : Int) <= mx)) (PreH11 : (mx <= n)) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c <= (i - 1))) (PreH14 : (CountPrefix values n counts)) (PreH15 : (MaximumFrequencyPrefix counts i mx c)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= n)))) ,
  ((( &( "ans" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "mx" ) )) # Int |-> (mx))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (intArray.full a n values)
  ** (intArray.full cnt (n + 1) counts)
|--
  “ ((n - c) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - c)) ”

noncomputable def solver_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (counts : (List Int)) (cnt : Int) (i : Int) (mx : Int) (c : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (cnt ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH7 : (Pre values)) (PreH8 : (1 <= i)) (PreH9 : (i <= (n + 1))) (PreH10 : ((0 : Int) <= mx)) (PreH11 : (mx <= n)) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c <= (i - 1))) (PreH14 : (CountPrefix values n counts)) (PreH15 : (MaximumFrequencyPrefix counts i mx c)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= n)))) ,
  ((( &( "ans" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "mx" ) )) # Int |-> (mx))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (intArray.full a n values)
  ** (intArray.full cnt (n + 1) counts)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (counts : (List Int)) (cnt : Int) (i : Int) (mx : Int) (c : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (cnt ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH7 : (Pre values)) (PreH8 : (1 <= i)) (PreH9 : (i <= (n + 1))) (PreH10 : ((0 : Int) <= mx)) (PreH11 : (mx <= n)) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c <= (i - 1))) (PreH14 : (CountPrefix values n counts)) (PreH15 : (MaximumFrequencyPrefix counts i mx c)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= n)))) ,
  ((( &( "ans" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "mx" ) )) # Int |-> (mx))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (intArray.full a n values)
  ** (intArray.full cnt (n + 1) counts)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (2 <= ((@Zlength Int) (values)))) (PreH3 : (((@Zlength Int) (values)) <= 100000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH5 : (Pre values)) (PreH6 : (n = ((@Zlength Int) (values)))) ,
  (intArray.full retval (n + 1) ((@repeat_Z Int) ((0 : Int)) ((n + 1))))
  ** (intArray.full a n values)
|--
  EX counts : (List Int),
  “ (retval ≠ (0 : Int)) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values))))) ” &&
  “ (Pre values) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (CountPrefix values (0 : Int) counts) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= (0 : Int)))) ”
  &&  (intArray.full a n values)
  ** (intArray.full retval (n + 1) counts)
) ∨
(
forall (values : (List Int)) (n : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (2 <= ((@Zlength Int) (values)))) (PreH3 : (((@Zlength Int) (values)) <= 100000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH5 : (Pre values)) (PreH6 : (n = ((@Zlength Int) (values)))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k ((@repeat_Z Int) ((0 : Int)) ((n + 1))) (0 : Int))) ∧ ((Znth k ((@repeat_Z Int) ((0 : Int)) ((n + 1))) (0 : Int)) <= (0 : Int)))) ” &&
  “ (CountPrefix values (0 : Int) ((@repeat_Z Int) ((0 : Int)) ((n + 1)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (2 <= ((@Zlength Int) (values)))) (PreH3 : (((@Zlength Int) (values)) <= 100000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH5 : (Pre values)) (PreH6 : (n = ((@Zlength Int) (values)))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k ((@repeat_Z Int) ((0 : Int)) ((n + 1))) (0 : Int))) ∧ ((Znth k ((@repeat_Z Int) ((0 : Int)) ((n + 1))) (0 : Int)) <= (0 : Int))))

noncomputable def solver_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (2 <= ((@Zlength Int) (values)))) (PreH3 : (((@Zlength Int) (values)) <= 100000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH5 : (Pre values)) (PreH6 : (n = ((@Zlength Int) (values)))) ,
  (CountPrefix values (0 : Int) ((@repeat_Z Int) ((0 : Int)) ((n + 1))))

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (counts : (List Int)) (cnt : Int) (mx : Int) (c : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (cnt ≠ (0 : Int))) (PreH3 : (mx = (0 : Int))) (PreH4 : (c = (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (2 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH9 : (Pre values)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (CountPrefix values i counts)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= i)))) ,
  (intArray.full cnt (n + 1) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) counts (0 : Int)) + 1)) (counts)))
  ** (intArray.full a n values)
|--
  EX counts_2 : (List Int),
  “ (cnt ≠ (0 : Int)) ” &&
  “ (mx = (0 : Int)) ” &&
  “ (c = (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values))))) ” &&
  “ (Pre values) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (CountPrefix values (i + 1) counts_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts_2 (0 : Int))) ∧ ((Znth k counts_2 (0 : Int)) <= (i + 1)))) ”
  &&  (intArray.full a n values)
  ** (intArray.full cnt (n + 1) counts_2)
) ∨
(
forall (values : (List Int)) (n : Int) (counts : (List Int)) (cnt : Int) (mx : Int) (c : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (cnt ≠ (0 : Int))) (PreH3 : (mx = (0 : Int))) (PreH4 : (c = (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (2 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH9 : (Pre values)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (CountPrefix values i counts)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= i)))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) counts (0 : Int)) + 1)) (counts)) (0 : Int))) ∧ ((Znth k ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) counts (0 : Int)) + 1)) (counts)) (0 : Int)) <= (i + 1)))) ” &&
  “ (CountPrefix values (i + 1) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) counts (0 : Int)) + 1)) (counts))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (counts : (List Int)) (cnt : Int) (mx : Int) (c : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (cnt ≠ (0 : Int))) (PreH3 : (mx = (0 : Int))) (PreH4 : (c = (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (2 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH9 : (Pre values)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (CountPrefix values i counts)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= i)))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) counts (0 : Int)) + 1)) (counts)) (0 : Int))) ∧ ((Znth k ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) counts (0 : Int)) + 1)) (counts)) (0 : Int)) <= (i + 1))))

noncomputable def solver_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (counts : (List Int)) (cnt : Int) (mx : Int) (c : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (cnt ≠ (0 : Int))) (PreH3 : (mx = (0 : Int))) (PreH4 : (c = (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (2 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH9 : (Pre values)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (CountPrefix values i counts)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= i)))) ,
  (CountPrefix values (i + 1) ((@replace_Znth Int) ((Znth i values (0 : Int))) (((Znth (Znth i values (0 : Int)) counts (0 : Int)) + 1)) (counts)))

noncomputable def solver_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (counts : (List Int)) (cnt : Int) (mx : Int) (c : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (cnt ≠ (0 : Int))) (PreH3 : (mx = (0 : Int))) (PreH4 : (c = (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (2 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH9 : (Pre values)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (CountPrefix values i counts)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= i)))) ,
  (intArray.full a n values)
  ** (intArray.full cnt (n + 1) counts)
|--
  EX counts_2 : (List Int),
  “ (cnt ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values))))) ” &&
  “ (Pre values) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (n + 1)) ” &&
  “ ((0 : Int) <= mx) ” &&
  “ (mx <= n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= (1 - 1)) ” &&
  “ (CountPrefix values n counts_2) ” &&
  “ (MaximumFrequencyPrefix counts_2 1 mx c) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts_2 (0 : Int))) ∧ ((Znth k counts_2 (0 : Int)) <= n))) ”
  &&  (intArray.full a n values)
  ** (intArray.full cnt (n + 1) counts_2)
) ∨
(
forall (values : (List Int)) (n : Int) (counts : (List Int)) (cnt : Int) (mx : Int) (c : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (cnt ≠ (0 : Int))) (PreH3 : (mx = (0 : Int))) (PreH4 : (c = (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (2 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH9 : (Pre values)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (CountPrefix values i counts)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= i)))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= n))) ” &&
  “ (MaximumFrequencyPrefix counts 1 (0 : Int) (0 : Int)) ” &&
  “ (CountPrefix values n counts) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (counts : (List Int)) (cnt : Int) (mx : Int) (c : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (cnt ≠ (0 : Int))) (PreH3 : (mx = (0 : Int))) (PreH4 : (c = (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (2 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH9 : (Pre values)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (CountPrefix values i counts)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= i)))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= n)))

noncomputable def solver_entail_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (counts : (List Int)) (cnt : Int) (mx : Int) (c : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (cnt ≠ (0 : Int))) (PreH3 : (mx = (0 : Int))) (PreH4 : (c = (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (2 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH9 : (Pre values)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (CountPrefix values i counts)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= i)))) ,
  (MaximumFrequencyPrefix counts 1 (0 : Int) (0 : Int))

noncomputable def solver_entail_wit_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (counts : (List Int)) (cnt : Int) (mx : Int) (c : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (cnt ≠ (0 : Int))) (PreH3 : (mx = (0 : Int))) (PreH4 : (c = (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (2 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH9 : (Pre values)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (CountPrefix values i counts)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= i)))) ,
  (CountPrefix values n counts)

noncomputable def solver_entail_wit_4_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (counts : (List Int)) (cnt : Int) (i : Int) (mx : Int) (c : Int) ,
forall (PreH1 : ((Znth i counts (0 : Int)) > mx)) (PreH2 : (i <= n)) (PreH3 : (cnt ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH8 : (Pre values)) (PreH9 : (1 <= i)) (PreH10 : (i <= (n + 1))) (PreH11 : ((0 : Int) <= mx)) (PreH12 : (mx <= n)) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c <= (i - 1))) (PreH15 : (CountPrefix values n counts)) (PreH16 : (MaximumFrequencyPrefix counts i mx c)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= n)))) ,
  (intArray.full cnt (n + 1) counts)
  ** (intArray.full a n values)
|--
  EX counts_2 : (List Int),
  “ (cnt ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values))))) ” &&
  “ (Pre values) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= (n + 1)) ” &&
  “ ((0 : Int) <= (Znth i counts (0 : Int))) ” &&
  “ ((Znth i counts (0 : Int)) <= n) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (1 <= ((i + 1) - 1)) ” &&
  “ (CountPrefix values n counts_2) ” &&
  “ (MaximumFrequencyPrefix counts_2 (i + 1) (Znth i counts (0 : Int)) 1) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts_2 (0 : Int))) ∧ ((Znth k counts_2 (0 : Int)) <= n))) ”
  &&  (intArray.full a n values)
  ** (intArray.full cnt (n + 1) counts_2)
) ∨
(
forall (values : (List Int)) (n : Int) (counts : (List Int)) (cnt : Int) (i : Int) (mx : Int) (c : Int) ,
forall (PreH1 : ((Znth i counts (0 : Int)) > mx)) (PreH2 : (i <= n)) (PreH3 : (cnt ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH8 : (Pre values)) (PreH9 : (1 <= i)) (PreH10 : (i <= (n + 1))) (PreH11 : ((0 : Int) <= mx)) (PreH12 : (mx <= n)) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c <= (i - 1))) (PreH15 : (CountPrefix values n counts)) (PreH16 : (MaximumFrequencyPrefix counts i mx c)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= n)))) ,
  TT && emp 
|--
  “ (MaximumFrequencyPrefix counts (i + 1) (Znth i counts (0 : Int)) 1) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (counts : (List Int)) (cnt : Int) (i : Int) (mx : Int) (c : Int) ,
forall (PreH1 : ((Znth i counts (0 : Int)) > mx)) (PreH2 : (i <= n)) (PreH3 : (cnt ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH8 : (Pre values)) (PreH9 : (1 <= i)) (PreH10 : (i <= (n + 1))) (PreH11 : ((0 : Int) <= mx)) (PreH12 : (mx <= n)) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c <= (i - 1))) (PreH15 : (CountPrefix values n counts)) (PreH16 : (MaximumFrequencyPrefix counts i mx c)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= n)))) ,
  (MaximumFrequencyPrefix counts (i + 1) (Znth i counts (0 : Int)) 1)

noncomputable def solver_entail_wit_4_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (counts : (List Int)) (cnt : Int) (i : Int) (mx : Int) (c : Int) ,
forall (PreH1 : ((Znth i counts (0 : Int)) = mx)) (PreH2 : ((Znth i counts (0 : Int)) <= mx)) (PreH3 : (i <= n)) (PreH4 : (cnt ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (2 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH9 : (Pre values)) (PreH10 : (1 <= i)) (PreH11 : (i <= (n + 1))) (PreH12 : ((0 : Int) <= mx)) (PreH13 : (mx <= n)) (PreH14 : ((0 : Int) <= c)) (PreH15 : (c <= (i - 1))) (PreH16 : (CountPrefix values n counts)) (PreH17 : (MaximumFrequencyPrefix counts i mx c)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= n)))) ,
  (intArray.full cnt (n + 1) counts)
  ** (intArray.full a n values)
|--
  EX counts_2 : (List Int),
  “ (cnt ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values))))) ” &&
  “ (Pre values) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= (n + 1)) ” &&
  “ ((0 : Int) <= mx) ” &&
  “ (mx <= n) ” &&
  “ ((0 : Int) <= (c + 1)) ” &&
  “ ((c + 1) <= ((i + 1) - 1)) ” &&
  “ (CountPrefix values n counts_2) ” &&
  “ (MaximumFrequencyPrefix counts_2 (i + 1) mx (c + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts_2 (0 : Int))) ∧ ((Znth k counts_2 (0 : Int)) <= n))) ”
  &&  (intArray.full a n values)
  ** (intArray.full cnt (n + 1) counts_2)
) ∨
(
forall (values : (List Int)) (n : Int) (counts : (List Int)) (cnt : Int) (i : Int) (mx : Int) (c : Int) ,
forall (PreH1 : ((Znth i counts (0 : Int)) = mx)) (PreH2 : ((Znth i counts (0 : Int)) <= mx)) (PreH3 : (i <= n)) (PreH4 : (cnt ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (2 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH9 : (Pre values)) (PreH10 : (1 <= i)) (PreH11 : (i <= (n + 1))) (PreH12 : ((0 : Int) <= mx)) (PreH13 : (mx <= n)) (PreH14 : ((0 : Int) <= c)) (PreH15 : (c <= (i - 1))) (PreH16 : (CountPrefix values n counts)) (PreH17 : (MaximumFrequencyPrefix counts i mx c)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= n)))) ,
  TT && emp 
|--
  “ (MaximumFrequencyPrefix counts (i + 1) mx (c + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (counts : (List Int)) (cnt : Int) (i : Int) (mx : Int) (c : Int) ,
forall (PreH1 : ((Znth i counts (0 : Int)) = mx)) (PreH2 : ((Znth i counts (0 : Int)) <= mx)) (PreH3 : (i <= n)) (PreH4 : (cnt ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (2 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH9 : (Pre values)) (PreH10 : (1 <= i)) (PreH11 : (i <= (n + 1))) (PreH12 : ((0 : Int) <= mx)) (PreH13 : (mx <= n)) (PreH14 : ((0 : Int) <= c)) (PreH15 : (c <= (i - 1))) (PreH16 : (CountPrefix values n counts)) (PreH17 : (MaximumFrequencyPrefix counts i mx c)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= n)))) ,
  (MaximumFrequencyPrefix counts (i + 1) mx (c + 1))

noncomputable def solver_entail_wit_4_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (counts : (List Int)) (cnt : Int) (i : Int) (mx : Int) (c : Int) ,
forall (PreH1 : ((Znth i counts (0 : Int)) ≠ mx)) (PreH2 : ((Znth i counts (0 : Int)) <= mx)) (PreH3 : (i <= n)) (PreH4 : (cnt ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (2 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH9 : (Pre values)) (PreH10 : (1 <= i)) (PreH11 : (i <= (n + 1))) (PreH12 : ((0 : Int) <= mx)) (PreH13 : (mx <= n)) (PreH14 : ((0 : Int) <= c)) (PreH15 : (c <= (i - 1))) (PreH16 : (CountPrefix values n counts)) (PreH17 : (MaximumFrequencyPrefix counts i mx c)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= n)))) ,
  (intArray.full cnt (n + 1) counts)
  ** (intArray.full a n values)
|--
  EX counts_2 : (List Int),
  “ (cnt ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values))))) ” &&
  “ (Pre values) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= (n + 1)) ” &&
  “ ((0 : Int) <= mx) ” &&
  “ (mx <= n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= ((i + 1) - 1)) ” &&
  “ (CountPrefix values n counts_2) ” &&
  “ (MaximumFrequencyPrefix counts_2 (i + 1) mx c) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts_2 (0 : Int))) ∧ ((Znth k counts_2 (0 : Int)) <= n))) ”
  &&  (intArray.full a n values)
  ** (intArray.full cnt (n + 1) counts_2)
) ∨
(
forall (values : (List Int)) (n : Int) (counts : (List Int)) (cnt : Int) (i : Int) (mx : Int) (c : Int) ,
forall (PreH1 : ((Znth i counts (0 : Int)) ≠ mx)) (PreH2 : ((Znth i counts (0 : Int)) <= mx)) (PreH3 : (i <= n)) (PreH4 : (cnt ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (2 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH9 : (Pre values)) (PreH10 : (1 <= i)) (PreH11 : (i <= (n + 1))) (PreH12 : ((0 : Int) <= mx)) (PreH13 : (mx <= n)) (PreH14 : ((0 : Int) <= c)) (PreH15 : (c <= (i - 1))) (PreH16 : (CountPrefix values n counts)) (PreH17 : (MaximumFrequencyPrefix counts i mx c)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= n)))) ,
  TT && emp 
|--
  “ (MaximumFrequencyPrefix counts (i + 1) mx c) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (counts : (List Int)) (cnt : Int) (i : Int) (mx : Int) (c : Int) ,
forall (PreH1 : ((Znth i counts (0 : Int)) ≠ mx)) (PreH2 : ((Znth i counts (0 : Int)) <= mx)) (PreH3 : (i <= n)) (PreH4 : (cnt ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (2 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH9 : (Pre values)) (PreH10 : (1 <= i)) (PreH11 : (i <= (n + 1))) (PreH12 : ((0 : Int) <= mx)) (PreH13 : (mx <= n)) (PreH14 : ((0 : Int) <= c)) (PreH15 : (c <= (i - 1))) (PreH16 : (CountPrefix values n counts)) (PreH17 : (MaximumFrequencyPrefix counts i mx c)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= n)))) ,
  (MaximumFrequencyPrefix counts (i + 1) mx c)

noncomputable def solver_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (counts : (List Int)) (cnt : Int) (i : Int) (mx : Int) (c : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (cnt ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH7 : (Pre values)) (PreH8 : (1 <= i)) (PreH9 : (i <= (n + 1))) (PreH10 : ((0 : Int) <= mx)) (PreH11 : (mx <= n)) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c <= (i - 1))) (PreH14 : (CountPrefix values n counts)) (PreH15 : (MaximumFrequencyPrefix counts i mx c)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= n)))) ,
  (intArray.full a n values)
  ** (intArray.full cnt (n + 1) counts)
|--
  EX counts_2 : (List Int),
  “ (cnt ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values))))) ” &&
  “ (Pre values) ” &&
  “ (2 <= mx) ” &&
  “ (mx <= n) ” &&
  “ (1 <= c) ” &&
  “ (c <= n) ” &&
  “ (((Z.quot (n - c) (mx - 1)) - 1) = ((Z.quot (n - c) (mx - 1)) - 1)) ” &&
  “ (CountPrefix values n counts_2) ” &&
  “ (MaximumFrequencyPrefix counts_2 (n + 1) mx c) ” &&
  “ (Spec values ((Z.quot (n - c) (mx - 1)) - 1)) ”
  &&  (intArray.full a n values)
  ** (intArray.full cnt (n + 1) counts_2)
) ∨
(
forall (values : (List Int)) (n : Int) (counts : (List Int)) (cnt : Int) (i : Int) (mx : Int) (c : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (cnt ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH7 : (Pre values)) (PreH8 : (1 <= i)) (PreH9 : (i <= (n + 1))) (PreH10 : ((0 : Int) <= mx)) (PreH11 : (mx <= n)) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c <= (i - 1))) (PreH14 : (CountPrefix values n counts)) (PreH15 : (MaximumFrequencyPrefix counts i mx c)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= n)))) ,
  TT && emp 
|--
  “ (Spec values ((Z.quot (n - c) (mx - 1)) - 1)) ” &&
  “ (MaximumFrequencyPrefix counts (n + 1) mx c) ” &&
  “ (1 <= c) ” &&
  “ (2 <= mx) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (counts : (List Int)) (cnt : Int) (i : Int) (mx : Int) (c : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (cnt ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH7 : (Pre values)) (PreH8 : (1 <= i)) (PreH9 : (i <= (n + 1))) (PreH10 : ((0 : Int) <= mx)) (PreH11 : (mx <= n)) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c <= (i - 1))) (PreH14 : (CountPrefix values n counts)) (PreH15 : (MaximumFrequencyPrefix counts i mx c)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= n)))) ,
  (Spec values ((Z.quot (n - c) (mx - 1)) - 1))

noncomputable def solver_entail_wit_5_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (counts : (List Int)) (cnt : Int) (i : Int) (mx : Int) (c : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (cnt ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH7 : (Pre values)) (PreH8 : (1 <= i)) (PreH9 : (i <= (n + 1))) (PreH10 : ((0 : Int) <= mx)) (PreH11 : (mx <= n)) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c <= (i - 1))) (PreH14 : (CountPrefix values n counts)) (PreH15 : (MaximumFrequencyPrefix counts i mx c)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= n)))) ,
  (MaximumFrequencyPrefix counts (n + 1) mx c)

noncomputable def solver_entail_wit_5_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (counts : (List Int)) (cnt : Int) (i : Int) (mx : Int) (c : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (cnt ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH7 : (Pre values)) (PreH8 : (1 <= i)) (PreH9 : (i <= (n + 1))) (PreH10 : ((0 : Int) <= mx)) (PreH11 : (mx <= n)) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c <= (i - 1))) (PreH14 : (CountPrefix values n counts)) (PreH15 : (MaximumFrequencyPrefix counts i mx c)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= n)))) ,
  (1 <= c)

noncomputable def solver_entail_wit_5_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (counts : (List Int)) (cnt : Int) (i : Int) (mx : Int) (c : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (cnt ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH7 : (Pre values)) (PreH8 : (1 <= i)) (PreH9 : (i <= (n + 1))) (PreH10 : ((0 : Int) <= mx)) (PreH11 : (mx <= n)) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c <= (i - 1))) (PreH14 : (CountPrefix values n counts)) (PreH15 : (MaximumFrequencyPrefix counts i mx c)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= n)))) ,
  (2 <= mx)

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (counts : (List Int)) (cnt : Int) (mx : Int) (c : Int) (ans : Int) ,
forall (PreH1 : (cnt ≠ (0 : Int))) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= ((@Zlength Int) (values)))) (PreH4 : (((@Zlength Int) (values)) <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH6 : (Pre values)) (PreH7 : (2 <= mx)) (PreH8 : (mx <= n)) (PreH9 : (1 <= c)) (PreH10 : (c <= n)) (PreH11 : (ans = ((Z.quot (n - c) (mx - 1)) - 1))) (PreH12 : (CountPrefix values n counts)) (PreH13 : (MaximumFrequencyPrefix counts (n + 1) mx c)) (PreH14 : (Spec values ans)) ,
  (intArray.full a n values)
|--
  “ (Spec values ans) ”
  &&  (intArray.full a n values)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (2 <= ((@Zlength Int) (values)))) (PreH2 : (((@Zlength Int) (values)) <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH4 : (Pre values)) (PreH5 : (n = ((@Zlength Int) (values)))) ,
  (intArray.full a n values)
|--
  “ ((0 : Int) <= (n + 1)) ” &&
  “ ((n + 1) = (n + 1)) ” &&
  “ (sizeof(INT) = sizeof(INT)) ” &&
  “ (2 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= ((@Zlength Int) (values))))) ” &&
  “ (Pre values) ” &&
  “ (n = ((@Zlength Int) (values))) ”
  &&  (intArray.full a n values)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (counts : (List Int)) (cnt : Int) (mx : Int) (c : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (cnt ≠ (0 : Int))) (PreH3 : (mx = (0 : Int))) (PreH4 : (c = (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (2 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH9 : (Pre values)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (CountPrefix values i counts)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= i)))) ,
  (intArray.full a n values)
  ** (intArray.full cnt (n + 1) counts)
|--
  “ (i < n) ” &&
  “ (cnt ≠ (0 : Int)) ” &&
  “ (mx = (0 : Int)) ” &&
  “ (c = (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values))))) ” &&
  “ (Pre values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (CountPrefix values i counts) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= i))) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i values (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n values)
  ** (intArray.full cnt (n + 1) counts)

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (counts : (List Int)) (cnt : Int) (mx : Int) (c : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (cnt ≠ (0 : Int))) (PreH3 : (mx = (0 : Int))) (PreH4 : (c = (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (2 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH9 : (Pre values)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (CountPrefix values i counts)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= i)))) ,
  (intArray.full a n values)
  ** (intArray.full cnt (n + 1) counts)
|--
  “ (i < n) ” &&
  “ (cnt ≠ (0 : Int)) ” &&
  “ (mx = (0 : Int)) ” &&
  “ (c = (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values))))) ” &&
  “ (Pre values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (CountPrefix values i counts) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= i))) ”
  &&  (((cnt + ((Znth i values (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth (Znth i values (0 : Int)) counts (0 : Int))))
  ** (intArray.missing_i cnt (Znth i values (0 : Int)) (0 : Int) (n + 1) counts)
  ** (intArray.full a n values)

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (counts : (List Int)) (cnt : Int) (mx : Int) (c : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (cnt ≠ (0 : Int))) (PreH3 : (mx = (0 : Int))) (PreH4 : (c = (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (2 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH9 : (Pre values)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (CountPrefix values i counts)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= i)))) ,
  (intArray.full cnt (n + 1) counts)
  ** (intArray.full a n values)
|--
  “ (i < n) ” &&
  “ (cnt ≠ (0 : Int)) ” &&
  “ (mx = (0 : Int)) ” &&
  “ (c = (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values))))) ” &&
  “ (Pre values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (CountPrefix values i counts) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= i))) ”
  &&  (((cnt + ((Znth i values (0 : Int)) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i cnt (Znth i values (0 : Int)) (0 : Int) (n + 1) counts)
  ** (intArray.full a n values)

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (counts : (List Int)) (cnt : Int) (i : Int) (mx : Int) (c : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (cnt ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH7 : (Pre values)) (PreH8 : (1 <= i)) (PreH9 : (i <= (n + 1))) (PreH10 : ((0 : Int) <= mx)) (PreH11 : (mx <= n)) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c <= (i - 1))) (PreH14 : (CountPrefix values n counts)) (PreH15 : (MaximumFrequencyPrefix counts i mx c)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= n)))) ,
  (intArray.full a n values)
  ** (intArray.full cnt (n + 1) counts)
|--
  “ (i <= n) ” &&
  “ (cnt ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values))))) ” &&
  “ (Pre values) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ ((0 : Int) <= mx) ” &&
  “ (mx <= n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= (i - 1)) ” &&
  “ (CountPrefix values n counts) ” &&
  “ (MaximumFrequencyPrefix counts i mx c) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= n))) ”
  &&  (((cnt + (i * sizeof(INT)))) # Int |-> ((Znth i counts (0 : Int))))
  ** (intArray.missing_i cnt i (0 : Int) (n + 1) counts)
  ** (intArray.full a n values)

noncomputable def solver_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (counts : (List Int)) (cnt : Int) (i : Int) (mx : Int) (c : Int) ,
forall (PreH1 : ((Znth i counts (0 : Int)) > mx)) (PreH2 : (i <= n)) (PreH3 : (cnt ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH8 : (Pre values)) (PreH9 : (1 <= i)) (PreH10 : (i <= (n + 1))) (PreH11 : ((0 : Int) <= mx)) (PreH12 : (mx <= n)) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c <= (i - 1))) (PreH15 : (CountPrefix values n counts)) (PreH16 : (MaximumFrequencyPrefix counts i mx c)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= n)))) ,
  (intArray.full cnt (n + 1) counts)
  ** (intArray.full a n values)
|--
  “ ((Znth i counts (0 : Int)) > mx) ” &&
  “ (i <= n) ” &&
  “ (cnt ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values))))) ” &&
  “ (Pre values) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ ((0 : Int) <= mx) ” &&
  “ (mx <= n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= (i - 1)) ” &&
  “ (CountPrefix values n counts) ” &&
  “ (MaximumFrequencyPrefix counts i mx c) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= n))) ”
  &&  (((cnt + (i * sizeof(INT)))) # Int |-> ((Znth i counts (0 : Int))))
  ** (intArray.missing_i cnt i (0 : Int) (n + 1) counts)
  ** (intArray.full a n values)

noncomputable def solver_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (counts : (List Int)) (cnt : Int) (i : Int) (mx : Int) (c : Int) ,
forall (PreH1 : ((Znth i counts (0 : Int)) <= mx)) (PreH2 : (i <= n)) (PreH3 : (cnt ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH8 : (Pre values)) (PreH9 : (1 <= i)) (PreH10 : (i <= (n + 1))) (PreH11 : ((0 : Int) <= mx)) (PreH12 : (mx <= n)) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c <= (i - 1))) (PreH15 : (CountPrefix values n counts)) (PreH16 : (MaximumFrequencyPrefix counts i mx c)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= n)))) ,
  (intArray.full cnt (n + 1) counts)
  ** (intArray.full a n values)
|--
  “ ((Znth i counts (0 : Int)) <= mx) ” &&
  “ (i <= n) ” &&
  “ (cnt ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values))))) ” &&
  “ (Pre values) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ ((0 : Int) <= mx) ” &&
  “ (mx <= n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= (i - 1)) ” &&
  “ (CountPrefix values n counts) ” &&
  “ (MaximumFrequencyPrefix counts i mx c) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k counts (0 : Int))) ∧ ((Znth k counts (0 : Int)) <= n))) ”
  &&  (((cnt + (i * sizeof(INT)))) # Int |-> ((Znth i counts (0 : Int))))
  ** (intArray.missing_i cnt i (0 : Int) (n + 1) counts)
  ** (intArray.full a n values)

noncomputable def solver_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (counts : (List Int)) (cnt : Int) (mx : Int) (c : Int) (ans : Int) ,
forall (PreH1 : (cnt ≠ (0 : Int))) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= ((@Zlength Int) (values)))) (PreH4 : (((@Zlength Int) (values)) <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values)))))) (PreH6 : (Pre values)) (PreH7 : (2 <= mx)) (PreH8 : (mx <= n)) (PreH9 : (1 <= c)) (PreH10 : (c <= n)) (PreH11 : (ans = ((Z.quot (n - c) (mx - 1)) - 1))) (PreH12 : (CountPrefix values n counts)) (PreH13 : (MaximumFrequencyPrefix counts (n + 1) mx c)) (PreH14 : (Spec values ans)) ,
  (intArray.full a n values)
  ** (intArray.full cnt (n + 1) counts)
|--
  “ (cnt ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= ((@Zlength Int) (values))))) ” &&
  “ (Pre values) ” &&
  “ (2 <= mx) ” &&
  “ (mx <= n) ” &&
  “ (1 <= c) ” &&
  “ (c <= n) ” &&
  “ (ans = ((Z.quot (n - c) (mx - 1)) - 1)) ” &&
  “ (CountPrefix values n counts) ” &&
  “ (MaximumFrequencyPrefix counts (n + 1) mx c) ” &&
  “ (Spec values ans) ”
  &&  (intArray.full cnt (((@Zlength Int) (values)) + 1) counts)
  ** (intArray.full a n values)


structure VC_Correct [programVariables : CEnv] : Type where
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
  proof_of_solver_safety_wit_21 : solver_safety_wit_21 (programVariables := programVariables)
  proof_of_solver_safety_wit_22 : solver_safety_wit_22 (programVariables := programVariables)
  proof_of_solver_safety_wit_23 : solver_safety_wit_23 (programVariables := programVariables)
  proof_of_solver_safety_wit_24 : solver_safety_wit_24 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_8 : solver_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_solver_safety_wit_19 : solver_safety_wit_19 (programVariables := programVariables)
  proof_of_solver_safety_wit_20 : solver_safety_wit_20 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3 : solver_entail_wit_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_1 : solver_entail_wit_4_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_2 : solver_entail_wit_4_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_3 : solver_entail_wit_4_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_5 : solver_entail_wit_5 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_goal
